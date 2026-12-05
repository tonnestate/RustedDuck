//! Statement-local CTEs, including bounded delta recursion. The scope restores shadowed
//! catalog entries on every Result path; SELECTs cannot mutate them.
//! Simple identity CTEs reuse immutable codecs and disk directories.
use super::{cache_limit,error,insert_input_from_value,Database,DatabaseError,Entry,
    LogicalType,ResultSet,Statement};
use crate::sql::{self,Cte,Item,Select};
use crate::wide;
use std::collections::{BTreeMap,BTreeSet,HashSet,HashMap};
use crate::predicate::PredicateBlock;
use crate::query::{BLOCK_ROWS,QueryError};
use super::Value;
use super::set_ops::SetRowKey;
use crate::sql::{Agg,SetKind};
use std::cmp::Ordering;

// Immutable parameter binding owned by the enclosing invocation.
type DependentBinding<'a>=(&'a sql::Relation,&'a [String],&'a [LogicalType],Option<&'a [Value]>);

const MAX_CTE_CELLS:usize=8_388_608;
const MAX_ROUNDS:usize=1024;
const MAX_RECURSIVE_CANDIDATE_CELLS:usize=8_388_608;
const MAX_RECURRING_RECODE_CELLS:usize=64*1024*1024;
// Inspect nested derived SELECTs in the same lexical scope. A local
// CTE can shadow a recursive name; do not mistake its consumer for
// a frontier reference. Bound traversal independently of row limits.
pub(super) fn references(db:&Database,s:&Select,name:&str,depth:usize)->Result<usize,DatabaseError>{
    references_with_types(&db.type_aliases,s,name,depth)
}
fn parse_reference_query(aliases:&BTreeMap<String,LogicalType>,source:&str)->Result<Select,DatabaseError>{
    match sql::parse_with_types(source,aliases).map_err(DatabaseError::Sql)?{
        sql::Statement::Select(q)=>Ok(q),_=>Err(error("subquery requires SELECT")),
    }
}
pub(super) fn references_with_types(aliases:&BTreeMap<String,LogicalType>,s:&Select,name:&str,depth:usize)->Result<usize,DatabaseError>{
    if depth>16{return Err(error("recursive reference nesting limit"));}
    fn query(aliases:&BTreeMap<String,LogicalType>,source:&str,name:&str,depth:usize)->Result<usize,DatabaseError>{
        references_with_types(aliases,&parse_reference_query(aliases,source)?,name,depth+1)
    }
    fn scalar(aliases:&BTreeMap<String,LogicalType>,e:&sql::Scalar,name:&str,depth:usize)->Result<usize,DatabaseError>{
        use sql::Scalar::*;
        use crate::blob::Function as F;
        Ok(match e{
            BinaryCall(f,args) if matches!(f,F::SubqueryScalar|F::SubqueryExists|F::SubqueryQuantified(..))=>{
                let Some(TextLiteral(source))=args.last()else{return Err(error("invalid recursive subquery source"));};
                let mut count=query(aliases,source,name,depth)?;
                for arg in &args[..args.len()-1]{
                    count=count.saturating_add(scalar(aliases,arg,name,depth)?);
                }
                count
            }
            BinaryCall(_,args)|ListCall(_,args)|TemporalCall(_,args)=>{
                let mut count=0usize;
                for arg in args{count=count.saturating_add(scalar(aliases,arg,name,depth)?);}
                count
            }
            Cast(a,..)|Not(a)|TemporalPart(_,a,_)=>scalar(aliases,a,name,depth)?,
            Binary(_,a,b)|Logic(_,a,b)|TemporalDiff(_,a,b,_)=>scalar(aliases,a,name,depth)?
                .saturating_add(scalar(aliases,b,name,depth)?),
            _=>0,
        })
    }
    fn condition(aliases:&BTreeMap<String,LogicalType>,c:&sql::Condition,name:&str,depth:usize)->Result<usize,DatabaseError>{
        use sql::Condition::*;
        Ok(match c{
            SubqueryExists(source)|SubqueryCompare(_,_,_,source)=>query(aliases,source,name,depth)?,
            And(a,b)|Or(a,b)=>condition(aliases,a,name,depth)?.saturating_add(condition(aliases,b,name,depth)?),
            Not(a)=>condition(aliases,a,name,depth)?,
            _=>0,
        })
    }
    fn item(aliases:&BTreeMap<String,LogicalType>,i:&Item,name:&str,depth:usize)->Result<usize,DatabaseError>{
        match i{
            Item::Expression(e)|Item::AggregateExpression(_,e)=>scalar(aliases,e,name,depth),
            _=>Ok(0),
        }
    }
    let mut count=0usize;
    let mut shadowed=false;
    for c in &s.ctes{
        if !shadowed&&!(c.recursive&&c.name==name){
            count=count.saturating_add(references_with_types(aliases,&c.source,name,depth+1)?);
        }
        if c.name==name{shadowed=true;}
    }
    if shadowed{return Ok(count);}
    for r in &s.relations{
        count=count.saturating_add(usize::from(r.table==name));
        count=count.saturating_add(r.ppr_source.as_ref().map_or(0,|p|[&p.nodes,&p.edges,&p.seeds].iter().filter(|n|n.as_str()==name).count()));
        if let Some(unnest)=&r.unnest_source{count=count.saturating_add(scalar(aliases,&unnest.input,name,depth)?);}
        if let Some(derived)=&r.derived{
            let q=parse_reference_query(aliases,&derived.query)?;
            count=count.saturating_add(references_with_types(aliases,&q,name,depth+1)?);
        }
    }
    for i in &s.items{count=count.saturating_add(item(aliases,i,name,depth)?);}
    for (_,e) in &s.join_predicates{count=count.saturating_add(scalar(aliases,e,name,depth)?);}
    for (_,a,_,b) in &s.join_expressions{
        count=count.saturating_add(scalar(aliases,a,name,depth)?).saturating_add(scalar(aliases,b,name,depth)?);
    }
    for c in [s.filter.as_ref(),s.qualify.as_ref()].into_iter().flatten(){
        count=count.saturating_add(condition(aliases,c,name,depth)?);
    }
    if let Some(h)=&s.having{
        count=count.saturating_add(condition(aliases,&h.predicate,name,depth)?);
        for (_,i,_) in &h.aggregates{count=count.saturating_add(item(aliases,i,name,depth)?);}
    }
    for (_,rhs) in &s.set_ops{
        count=count.saturating_add(references_with_types(aliases,rhs,name,depth+1)?);
    }
    Ok(count)
}

type Row=Vec<Value>;
// The anchor fixes the public type. An admitted recursive input must
// have a lossless embedding into that domain. Do not silently round
// exact coordinates or narrow the declared candidate domain.
pub(super) fn check_recursive_domains(anchor:&[LogicalType],candidate:&[LogicalType])->Result<(),DatabaseError>{
    if anchor.len()!=candidate.len(){return Err(error("recursive term width mismatch"));}
    for (&a,&b) in anchor.iter().zip(candidate){
        if a==b{continue;}
        let common=if super::relational::numeric_key_family(a,b).is_some(){
            super::typed_arithmetic::math_common_domain(&[a,b])?
        }else{
            super::set_ops::common_schema(&[a],&[b])?[0]
        };
        if common!=a{return Err(error("recursive term requires lossless conversion to anchor types; use CAST"));}
    }
    Ok(())
}
fn normalize_recursive_candidates(rows:Vec<Row>,anchor:&[LogicalType],candidate:&[LogicalType])
    ->Result<Vec<Row>,DatabaseError>{
    check_recursive_domains(anchor,candidate)?;
    if anchor==candidate{return Ok(rows);}
    rows.into_iter().map(|row|{
        if row.len()!=anchor.len(){return Err(error("recursive candidate width mismatch"));}
        row.into_iter().zip(anchor.iter().zip(candidate)).map(|(value,(&a,&b))|{
            if a==b{Ok(value)}else{Database::normalize_using_value(value,a)}
        }).collect()
    }).collect()
}
/// Shared recursive anchor/key/payload validation. No row evaluation.
pub(super) fn recursive_payload_schema(names:&[String],types:&[LogicalType],key:Option<Vec<String>>,payload:Vec<(String,Agg)>)
    ->Result<(Option<Vec<usize>>,Vec<LogicalType>,Vec<(usize,Agg)>),DatabaseError>{
    if names.len()!=types.len(){return Err(error("recursive anchor width mismatch"));}
        let key=key.map(|keys|{
            let mut indices=Vec::new();
            for k in keys{
                let i=names.iter().position(|n|n==&k).ok_or_else(||error("unknown recursive key column"))?;
                if indices.contains(&i){return Err(error("duplicate recursive key column"));}
                indices.push(i);
            }
            Ok::<_,DatabaseError>(indices)
        }).transpose()?;
        // Candidate columns have the anchor input domains; finalized
        // state columns have aggregate result domains. UNION ALL reads
        // raw candidates, UNION reads finalized changed state rows.
        let mut result_types=types.to_vec();
        let mut aggregates=Vec::new();
        let mut bound=BTreeSet::new();
        for (name,kind) in payload{
            let i=names.iter().position(|n|n==&name).ok_or_else(||error("unknown recursive payload column"))?;
            let keys=key.as_ref().ok_or_else(||error("recursive aggregate requires USING KEY"))?;
            if keys.contains(&i)||!bound.insert(i){
                return Err(error("recursive aggregate cannot target a key or duplicate payload"));
            }
            result_types[i]=match kind{
                Agg::Avg=>return Err(error("recursive AVG payload not yet supported")),
                Agg::Count=>LogicalType::BigInt,
                Agg::Sum=>{
                    let t=types[i];
                    if !(t.signed()||t.unsigned()||t==LogicalType::HugeInt||t==LogicalType::Boolean||t.is_float()||t.is_decimal())||t==LogicalType::UHugeInt{
                        return Err(error("recursive SUM requires a supported numeric or BOOLEAN input"));
                    }
                    super::typed_arithmetic::aggregate_type(Agg::Sum,t)?
                }
                _=>types[i],
            };
            aggregates.push((i,kind));
        }
        let width=wide::width(&result_types);
        if width>256{return Err(error("recursive aggregate result width limit"));}
    Ok((key,result_types,aggregates))
}
struct Keyed{
    columns:Vec<usize>,
    index:HashMap<SetRowKey,usize>,
    // Each admitted aggregate's finalized value is also a sufficient
    // accumulator. SUM and COUNT have separate result domains.
    payload:Vec<(usize,Agg)>,
}
// Prior is a finalized accumulator, never an input candidate.
// In particular COUNT must not count its own previous count as a row.
fn merge_payload(prior:Option<&Row>,mut candidate:Row,aggregates:&[(usize,Agg)])->Result<Row,DatabaseError>{
    for &(i,kind) in aggregates{
        let old=prior.map(|p|&p[i]).unwrap_or(&Value::Null);
        let new=&candidate[i];
        let value=match kind{
            Agg::Avg=>return Err(error("recursive AVG payload not yet supported")),
            Agg::Min|Agg::Max=>{
                if *old!=Value::Null&&(*new==Value::Null||
                    super::compare_values(old,new,kind==Agg::Max,false)==Ordering::Less){
                    old.clone()
                }else{new.clone()}
            }
            Agg::Count=>{
                let n=match old{Value::Null=>0,Value::Integer(n)=>*n,_=>return Err(QueryError::InvalidBindings.into())};
                let n=n.checked_add(if *new==Value::Null{0}else{1}).ok_or(QueryError::Overflow)?;
                if n>i64::MAX as i128{return Err(QueryError::Overflow.into());}
                Value::Integer(n)
            }
            Agg::Sum=>{
                // Share the ordinary checked typed SUM kernel. Its
                // finalized value remains a sufficient accumulator:
                // DECIMAL(38,s), HUGEINT or DOUBLE respectively.
                let mut value=old.clone();
                super::wide_select::accumulate_value(&mut value,Agg::Sum,new.clone())?;
                value
            }
        };
        candidate[i]=value;
    }
    Ok(candidate)
}
impl Keyed{
    fn key(&self,row:&Row)->SetRowKey{SetRowKey(self.columns.iter().map(|&i|row[i].clone()).collect())}
}
struct RecursionState{
    rows:Vec<Row>,
    // Stable slots whose final logical payload changed in this epoch.
    dirty:Vec<usize>,
    seen:HashSet<SetRowKey>,
    keyed:Option<Keyed>,
    all:bool,
    max_rows:usize,
    width:usize,
    work:usize,
}
impl RecursionState{
    fn new(key:Option<Vec<usize>>,all:bool,max_rows:usize,width:usize)->Self{
        Self{rows:Vec::new(),dirty:Vec::new(),seen:HashSet::new(),keyed:key.map(|columns|Keyed{columns,index:HashMap::new(),payload:Vec::new()}),
            all,max_rows:max_rows.min(MAX_CTE_CELLS/width.max(1)),width,work:0}
    }
    fn admit(&mut self,rows:Vec<Row>,types:&[LogicalType])->Result<Vec<Row>,DatabaseError>{
        self.work=self.work.checked_add(rows.len().checked_mul(self.width.max(wide::width(types))).ok_or_else(||error("recursive work overflow"))?)
            .ok_or_else(||error("recursive work overflow"))?;
        if self.work>MAX_RECURSIVE_CANDIDATE_CELLS{return Err(error("recursive candidate cell limit"));}
        self.dirty.clear();
        let mut delta=Vec::new();
        if let Some(keyed)=&mut self.keyed{
            // Finalize each key's last payload for this epoch before
            // comparing with its old state. A transient update followed
            // by restoration is NOT a changed key under UNION.
            let mut slots=HashMap::<SetRowKey,usize>::new();
            let mut final_rows=Vec::<(SetRowKey,Row)>::new();
            for row in rows{
                let row=super::set_ops::normalize_row(row,types)?;
                if self.all{delta.push(row.clone());}
                let key=keyed.key(&row);
                if let Some(&slot)=slots.get(&key){
                    let merged=merge_payload(Some(&final_rows[slot].1),row,&keyed.payload)?;
                    final_rows[slot].1=merged;
                }else{
                    // Fold the previous epoch state exactly once,
                    // then every candidate including duplicates.
                    let prior=keyed.index.get(&key).map(|&slot|&self.rows[slot]);
                    let row=merge_payload(prior,row,&keyed.payload)?;
                    slots.insert(key.clone(),final_rows.len());final_rows.push((key,row));
                }
            }
            for (key,row) in final_rows{
                if let Some(&slot)=keyed.index.get(&key){
                    if self.rows[slot]!=row{
                        if !self.all{delta.push(row.clone());}
                        self.rows[slot]=row;
                        self.dirty.push(slot);
                    }
                }else{
                    if self.rows.len()>=self.max_rows{return Err(error("recursive CTE result limit"));}
                    keyed.index.insert(key,self.rows.len());
                    if !self.all{delta.push(row.clone());}
                    self.dirty.push(self.rows.len());
                    self.rows.push(row);
                }
            }
        }else{
            for row in rows{
                let row=super::set_ops::normalize_row(row,types)?;
                if !self.all&&!self.seen.insert(SetRowKey(row.clone())){continue;}
                if self.rows.len()>=self.max_rows{return Err(error("recursive CTE result limit"));}
                self.dirty.push(self.rows.len());
                self.rows.push(row.clone());delta.push(row);
            }
        }
        Ok(delta)
    }
}

// Apply only the final dirty slots to a private, memory-only relation.
// Full blocks have stable coordinates; new slots extend the last
// block or start the next. No SQL scan or key lookup is needed here.
// Dictionary codes are append-only for the lifetime of the relation.
fn sync_recurring(entry:&mut Entry,state:&RecursionState,work:&mut usize)->Result<(),DatabaseError>{
    if entry.table.disk_count()!=0||entry.rows>state.rows.len()||entry.table.column_count()!=state.width{
        return Err(error("invalid recurring block layout"));
    }
    let width=state.width;
    let mut patches=BTreeMap::<usize,BTreeMap<usize,Vec<Option<i64>>>>::new();
    for &slot in &state.dirty{
        let row=state.rows.get(slot).ok_or_else(||error("invalid recurring slot"))?;
        if row.len()!=entry.types.len(){return Err(error("recurring row width mismatch"));}
        let mut physical=Vec::with_capacity(width);
        for (&ty,value) in entry.types.iter().zip(row){
            let sql::InsertCell::Value(input)=insert_input_from_value(value.clone())?else{
                return Err(error("invalid recurring cell"));
            };
            physical.extend(entry.dictionary.encode(ty,input).map_err(DatabaseError::Sql)?);
        }
        if physical.len()!=width{return Err(error("recurring physical width mismatch"));}
        patches.entry(slot/BLOCK_ROWS).or_default().insert(slot%BLOCK_ROWS,physical);
    }
    for (id,patch) in patches{
        let start=id.checked_mul(BLOCK_ROWS).ok_or(QueryError::Overflow)?;
        let n=state.rows.len().saturating_sub(start).min(BLOCK_ROWS);
        let old=entry.table.blocks.get(id);
        let old_n=old.map_or(0,|b|b.row_count());
        if n==0||old_n>n||id>entry.table.blocks.len()||
            patch.keys().any(|&i|i>=n)||(old_n..n).any(|i|!patch.contains_key(&i)){
            return Err(error("invalid recurring slot patch"));
        }
        let mut columns=Vec::with_capacity(width);
        let mut changed=n!=old_n;
        for lane in 0..width{
            let previous=old.and_then(|b|b.column(lane));
            if let Some(c)=previous{
                if n==old_n&&patch.iter().all(|(&i,v)|c.get(i)==v[lane]){
                    columns.push(c.clone());continue;
                }
            }
            changed=true;
            *work=work.checked_add(n).ok_or(QueryError::Overflow)?;
            if *work>MAX_RECURRING_RECODE_CELLS{return Err(error("recurring column recode cell limit"));}
            let values=(0..n).map(|i|{
                if let Some(v)=patch.get(&i){v[lane]}
                else{previous.expect("existing recurring column").get(i)}
            }).collect();
            columns.push(crate::representation::choose(values));
        }
        if !changed{continue;}
        let block=PredicateBlock::from_columns(n,columns,cache_limit()).map_err(QueryError::from)?;
        if id==entry.table.blocks.len(){entry.table.blocks.push(block);}
        else{entry.table.blocks[id]=block;}
    }
    entry.rows=state.rows.len();
    Ok(())
}

fn identity(s:&Select)->bool{
    !has_derived_sources(s)&&!has_json_sources(s)&&!has_unnest_sources(s)&&!has_series_sources(s)&&!has_ppr_sources(s)&&s.ctes.is_empty()&&s.set_ops.is_empty()&&s.relations.len()==1
        &&s.joins.is_empty()&&s.equalities.is_empty()
        &&s.items.len()==1&&matches!(&s.items[0],Item::Star)
        &&s.aliases.iter().all(Option::is_none)
        &&s.distinct.is_none()&&s.filter.is_none()&&s.groups.is_empty()&&s.grouping_sets.is_none()&&s.having.is_none()&&s.qualify.is_none()
        &&s.order.is_empty()&&s.limit.is_none()&&s.offset==0
}
fn names(columns:Vec<String>,aliases:Option<Vec<String>>)->Result<Vec<String>,DatabaseError>{
    let out=if let Some(a)=aliases{
        if a.len()!=columns.len(){return Err(error("CTE alias width mismatch"));}
        a
    }else{columns};
    if out.is_empty()||out.len()>256||out.iter().collect::<BTreeSet<_>>().len()!=out.len(){
        return Err(error("invalid or duplicate CTE column name; use explicit aliases"));
    }
    for n in &out{
        if !crate::sql::catalog_identifier(n){
            return Err(error("CTE output requires supported identifiers; use aliases"));
        }
    }
    Ok(out)
}
fn charge(cells:&mut usize,n:usize,width:usize)->Result<(),DatabaseError>{
    *cells=cells.checked_add(n.checked_mul(width).ok_or_else(||error("CTE size overflow"))?)
        .ok_or_else(||error("CTE size overflow"))?;
    if *cells>MAX_CTE_CELLS{return Err(error("CTE temporary cell limit"));}
    Ok(())
}
impl Database{
    // Type inference and evaluation must see exactly the same scope,
    // including empty relations with declared types (e.g. CTAS).
    pub(super) fn select_typed(&mut self,s:Select)->Result<(Vec<LogicalType>,ResultSet),DatabaseError>{
        self.with_main_scope(s,|db,source|db.with_ctes(source,|db,source|{
            let types=db.ctas_types(&source)?;
            let result=db.select(source)?;
            Ok((types,result))
        }))
    }
    pub(super) fn with_ctes<T>(&mut self,mut s:Select,
        run:impl FnOnce(&mut Self,Select)->Result<T,DatabaseError>)->Result<T,DatabaseError>
    {
        let ctes=std::mem::take(&mut s.ctes);
        let mut backups=Vec::new();
        let result=(||{
            let mut cells=0;
            for cte in ctes{
                let name=cte.name.clone();
                let entry=self.cte_entry(cte,&mut cells)?;
                let old=self.catalog.insert(name.clone(),entry);
                backups.push((name,old));
            }
            let mut graph_work=200_000_000usize;
            self.materialize_derived_sources(&mut s,&mut cells,&mut backups)?;
            self.materialize_ppr_sources(&mut s,&mut cells,&mut backups,&mut graph_work)?;
            self.materialize_series_sources(&mut s,&mut cells,&mut backups)?;
            self.materialize_from_unnest(&mut s,&mut cells,&mut backups)?;
            self.materialize_json_sources(&mut s,&mut cells,&mut backups)?;
            self.materialize_unnest_sources(&mut s,&mut cells,&mut backups)?;
            self.bind_using_joins(&mut s,&mut cells,&mut backups)?;
            self.materialize_outer_chains(&mut s,&mut cells,&mut backups)?;
            self.materialize_join_expressions(&mut s,&mut cells,&mut backups)?;
            self.materialize_filter_marks(&mut s,&mut cells,&mut backups)?;
            self.materialize_scalar_correlations(&mut s,&mut cells,&mut backups)?;
            self.resolve_subqueries(&mut s)?;
            // Decorrelation can introduce a private filtered key source.
            // Keep the original CTE scope alive until the nested scope
            // and its typed consumer have both completed.
            if !s.ctes.is_empty(){self.with_ctes(s,run)}else{
                self.materialize_group_all(&mut s,&mut cells,&mut backups)?;
                run(self,s)
            }
        })();
        // Includes definition errors, invalid body bindings, output
        // limits and all other ordinary failure paths.
        for (name,old) in backups.into_iter().rev(){
            self.catalog.remove(&name);
            if let Some(entry)=old{self.catalog.insert(name,entry);}
        }
        result
    }
    fn materialize_json_sources(&mut self,s:&mut Select,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        if s.relations.len()==2&&s.relations[0].json_source.is_none()&&s.relations[1].json_source.is_some()&&s.equalities.is_empty()&&s.joins.len()==1{
            self.materialize_json_lateral(s,cells,backups)?;
        }
        for relation in &mut s.relations{
            let Some(source)=relation.json_source.take()else{continue;};
            let entry=self.json_relation(source,cells)?;
            // The dot is not an admitted table identifier. Reserve a
            // fresh name, so no user table or nested scope is shadowed.
            let mut i=backups.len();
            let name=loop{
                let name=format!("\0.json_source_{i}");
                if !self.catalog.contains_key(&name){break name;}
                i=i.checked_add(1).ok_or_else(||error("JSON relation name overflow"))?;
            };
            self.catalog.insert(name.clone(),entry);
            relation.table=name.clone();
            backups.push((name,None));
        }
        for (_,rhs) in &mut s.set_ops{self.materialize_json_sources(rhs,cells,backups)?;}
        Ok(())
    }
    /// Correlation is a finite quotient over the pair of physical input
    /// coordinates. The left scan adds one synthetic lane; the right
    /// relation expands each distinct non-null pair once.
    fn materialize_json_lateral(&mut self,s:&mut Select,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        use crate::nested::{NestedType as T,NestedValue as V};
        let source=s.relations[1].json_source.take().ok_or_else(||error("missing JSON lateral source"))?;
        let left_alias=s.relations[0].alias.clone();
        let right_alias=s.relations[1].alias.clone();
        if left_alias==right_alias{return Err(error("duplicate relation alias"));}
        let left=self.catalog.get(&s.relations[0].table).ok_or_else(||error("unknown lateral source table"))?;
        let json=crate::nested::catalog_type(&T::Json).map_err(|_|error("invalid JSON type"))?;
        let LogicalType::Nested(schema)=json else{return Err(error("invalid JSON schema"));};
        // Resolve only against the preceding relation. A forward or
        // unrelated qualifier is an error, even for an empty table.
        let bind_arg=|arg:&sql::JsonArgument,document:bool|->Result<Option<(usize,LogicalType)>,DatabaseError>{
            match arg{
                sql::JsonArgument::Literal(_)=>Ok(None),
                sql::JsonArgument::Column(name)=>{
                    if name.qualifier.as_ref().is_some_and(|q|q!=&left_alias){return Err(error("invalid lateral input qualifier"));}
                    let col=left.names.iter().position(|n|n==&name.column).ok_or_else(||error("unknown lateral input column"))?;
                    let ty=left.types[col];
                    if ty!=LogicalType::Varchar&&!(document&&ty==json){return Err(error("JSON lateral requires JSON or VARCHAR document and VARCHAR path"));}
                    Ok(Some((wide::start(&left.types,col),ty)))
                }
            }
        };
        let document=bind_arg(&source.document,true)?;
        let path=bind_arg(&source.path,false)?;
        let left_width=left.table.column_count();
        if left_width>=256{return Err(error("lateral physical schema width limit"));}
        let mut keys=BTreeMap::<(Option<i64>,Option<i64>),i64>::new();
        let mut blocks=Vec::new();
        let mut right_rows=Vec::new();
        let mut fragment_bytes=0usize;
        let right_names=["key","value","type","atom","id","parent","fullkey","path","rowid"].into_iter().map(str::to_owned).collect::<Vec<_>>();
        let mut right_types=vec![LogicalType::Varchar,json,LogicalType::Varchar,json,LogicalType::UBigInt,LogicalType::UBigInt,LogicalType::Varchar,LogicalType::Varchar,LogicalType::BigInt];
        right_types.push(LogicalType::BigInt);
        charge(cells,left.rows.max(1),left_width+1)?;
        for b in 0..left.table.block_count(){
            let block=left.table.block_at(b)?;
            let mut correlation=Vec::with_capacity(block.row_count());
            for row in 0..block.row_count(){
                let physical=|arg:Option<(usize,LogicalType)>|arg.and_then(|(lane,_)|block.column(lane).and_then(|c|c.get(row)));
                let key=(physical(document),physical(path));
                let null=|arg:&sql::JsonArgument,bound:Option<(usize,LogicalType)>,id:Option<i64>|match arg{
                    sql::JsonArgument::Literal(v)=>v.is_none(),
                    sql::JsonArgument::Column(_)=>bound.is_none()||id.is_none(),
                };
                if null(&source.document,document,key.0)||null(&source.path,path,key.1){correlation.push(None);continue;}
                if let Some(&id)=keys.get(&key){correlation.push(Some(id));continue;}
                if keys.len()>=crate::text::MAX_ENTRIES{return Err(error("lateral distinct input limit"));}
                let read=|arg:&sql::JsonArgument,bound:Option<(usize,LogicalType)>,id:Option<i64>|->Result<String,DatabaseError>{
                    if let sql::JsonArgument::Literal(Some(v))=arg{return Ok(v.clone());}
                    let (_,ty)=bound.ok_or_else(||error("missing lateral binding"))?;
                    let id=id.ok_or_else(||error("missing lateral input"))?;
                    if ty==LogicalType::Varchar{return left.dictionary.get(id).map(|s|s.to_string()).ok_or_else(||error("invalid lateral text coordinate"));}
                    let bytes=left.dictionary.get_blob(id).ok_or_else(||error("invalid lateral JSON coordinate"))?;
                    match T::Json.decode_value(bytes).map_err(|_|error("invalid lateral JSON value"))?{V::Json(v)=>Ok(v),_=>Err(error("invalid lateral JSON value"))}
                };
                let doc=read(&source.document,document,key.0)?;
                let p=read(&source.path,path,key.1)?;
                fragment_bytes=fragment_bytes.checked_add(doc.len()).and_then(|n|n.checked_add(p.len())).ok_or_else(||error("lateral input byte overflow"))?;
                if fragment_bytes>crate::text::MAX_BYTES{return Err(error("lateral input byte limit"));}
                let remaining=self.limits.max_table_rows.min(MAX_CTE_CELLS/10).saturating_sub(right_rows.len());
                let expanded=crate::json::expand(&doc,&p,source.tree,remaining).map_err(|e|error(format!("JSON lateral expansion: {e:?}")))?;
                for r in &expanded{
                    fragment_bytes=fragment_bytes.checked_add(r.value.len()).and_then(|n|n.checked_add(r.atom.as_ref().map_or(0,String::len))).and_then(|n|n.checked_add(r.fullkey.len())).and_then(|n|n.checked_add(r.path.len())).and_then(|n|n.checked_add(r.key.as_ref().map_or(0,String::len))).ok_or_else(||error("lateral fragment byte overflow"))?;
                    if fragment_bytes>crate::text::MAX_BYTES{return Err(error("lateral fragment byte limit"));}
                }
                charge(cells,expanded.len(),10)?;
                let id=i64::try_from(keys.len()).map_err(|_|error("lateral coordinate overflow"))?;
                for mut r in json_rows(schema,expanded)?{r.push(Value::Integer(i128::from(id)));right_rows.push(r);}
                keys.insert(key,id);correlation.push(Some(id));
            }
            let mut columns=(0..left_width).map(|i|block.column(i).expect("bound column").clone()).collect::<Vec<_>>();
            columns.push(crate::representation::choose(correlation));
            blocks.push(PredicateBlock::from_columns(block.row_count(),columns,cache_limit()).map_err(QueryError::from)?);
        }
        let visible_left=left.names.clone();
        let mut names=visible_left.clone();names.push("\0.json_correlation".into());
        let mut types=left.types.clone();types.push(LogicalType::BigInt);
        let left_entry=Entry{names,types,table:crate::query::Table::new(left_width+1,blocks)?,rows:left.rows,dictionary:left.dictionary.clone(),
            defaults:vec![None;left_width+1],not_null:vec![false;left.types.len()+1],checks:Vec::new(),keys:Vec::new(),foreign:Vec::new()};
        let mut names=right_names.clone();names.push("_rd_json_correlation".into());
        let mut right_entry=self.build_cte(names,right_types,right_rows)?;
        *right_entry.names.last_mut().ok_or_else(||error("missing correlation lane"))?="\0.json_correlation".into();
        self.install_correlated_sources(s,left_entry,right_entry,visible_left,right_names,cells,backups)
    }
    fn install_correlated_sources(&mut self,s:&mut Select,left_entry:Entry,right_entry:Entry,visible_left:Vec<String>,right_names:Vec<String>,_cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        let left_alias=s.relations[0].alias.clone();
        let right_alias=s.relations[1].alias.clone();
        // Rewrite star before adding hidden keys to the visible binder.
        let mut items=Vec::new();let mut aliases=Vec::new();let mut distinct=Vec::new();
        for ((item,alias),arg) in std::mem::take(&mut s.items).into_iter().zip(std::mem::take(&mut s.aliases)).zip(std::mem::take(&mut s.distinct_args)){
            if matches!(item,Item::Star){
                for (qualifier,columns) in [(&left_alias,&visible_left),(&right_alias,&right_names)]{
                    for column in columns{items.push(Item::Column(sql::Name{qualifier:Some(qualifier.clone()),column:column.clone()}));aliases.push(None);distinct.push(false);}
                }
            }else{items.push(item);aliases.push(alias);distinct.push(arg);}
        }
        s.items=items;s.aliases=aliases;s.distinct_args=distinct;
        for (i,entry) in [left_entry,right_entry].into_iter().enumerate(){
            let mut ordinal=backups.len();
            let name=loop{let name=format!("\0.correlated_source_{ordinal}");if !self.catalog.contains_key(&name){break name;}ordinal=ordinal.checked_add(1).ok_or_else(||error("lateral scope overflow"))?;};
            self.catalog.insert(name.clone(),entry);s.relations[i].table=name.clone();backups.push((name,None));
        }
        s.equalities.push((sql::Name{qualifier:Some(left_alias),column:"\0.json_correlation".into()},sql::Name{qualifier:Some(right_alias),column:"\0.json_correlation".into()}));
        Ok(())
    }
    fn json_relation(&self,source:sql::JsonSource,cells:&mut usize)->Result<Entry,DatabaseError>{
        use crate::nested::{NestedType as T,NestedValue as V};
        let json=crate::nested::catalog_type(&T::Json).map_err(|_|error("invalid JSON result type"))?;
        let LogicalType::Nested(schema)=json else{return Err(error("invalid JSON result type"));};
        let names=["key","value","type","atom","id","parent","fullkey","path","rowid"].into_iter().map(str::to_owned).collect::<Vec<_>>();
        let types=vec![LogicalType::Varchar,json,LogicalType::Varchar,json,LogicalType::UBigInt,LogicalType::UBigInt,LogicalType::Varchar,LogicalType::Varchar,LogicalType::BigInt];
        let (sql::JsonArgument::Literal(doc),sql::JsonArgument::Literal(path))=(source.document,source.path)else{return Err(error("correlated JSON source requires CROSS JOIN or LATERAL ON TRUE"));};
        let rows=match (&doc,&path){
            (Some(doc),Some(path))=>crate::json::expand(doc,path,source.tree,self.limits.max_table_rows.min(MAX_CTE_CELLS/9)).map_err(|e|error(format!("JSON expansion: {e:?}")))?,
            _=>Vec::new(),
        };
        charge(cells,rows.len().max(1),wide::width(&types))?;
        let rows=json_rows(schema,rows)?;
        self.build_cte(names,types,rows)
    }
    fn cte_entry(&mut self,cte:Cte,cells:&mut usize)->Result<Entry,DatabaseError>{
        if cte.recursive&&(cte.key.is_some()||references(self,&cte.source,&cte.name,0)?!=0||references(self,&cte.source,&sql::recurring_name(&cte.name),0)?!=0){return self.recursive_entry(cte,cells);}
        let Cte{name:_,columns,source,recursive:_,key:_,payload:_}=cte;
        if identity(&source){
            let table=&source.relations[0].table;
            let old=self.catalog.get(table).ok_or_else(||error(format!("unknown table {table}")))?;
            let names=names(old.names.clone(),columns)?;
            // Charge metadata coordinates, not shared row payloads.
            charge(cells,old.table.block_count().max(1),wide::width(&old.types))?;
            return Ok(Entry{
                names,types:old.types.clone(),table:old.table.query_view(cache_limit())?,
                rows:old.rows,dictionary:old.dictionary.clone(),
                defaults:vec![None;wide::width(&old.types)],not_null:old.not_null.clone(),
                checks:Vec::new(),keys:old.keys.clone(),foreign:Vec::new(),
            });
        }
        let (types,result)=self.select_typed(source)?;
        let ResultSet::Rows{columns:headings,rows}=result else{return Err(error("CTE requires rows"));};
        let names=names(headings,columns)?;
        if names.len()!=types.len()||rows.iter().any(|r|r.len()!=types.len()){
            return Err(error("CTE schema mismatch"));
        }
        charge(cells,rows.len().max(1),wide::width(&types))?;
        self.build_cte(names,types,rows)
    }

    fn build_cte(&self,names:Vec<String>,types:Vec<LogicalType>,rows:Vec<Vec<Value>>)->Result<Entry,DatabaseError>{
        let rows=rows.into_iter().map(|r|r.into_iter().map(insert_input_from_value)
            .collect::<Result<Vec<_>,_>>()).collect::<Result<Vec<_>,_>>()?;
        // Build through the existing typed compressed insertion path,
        // in an isolated catalog with no FK/transaction/WAL side effects.
        let mut stage=Database::new(self.limits);
        let temp="_cte_value".to_owned();
        stage.execute_statement(Statement::Create(temp.clone(),
            names.into_iter().zip(types).map(|(n,t)|(n,t,None,false)).collect(),
            Vec::new(),Vec::new(),Vec::new()))?;
        stage.execute_statement(Statement::Insert(temp.clone(),None,rows,sql::ConflictAction::Error))?;
        stage.catalog.remove(&temp).ok_or_else(||error("missing CTE result"))
    }

    // The anchor fixes the logical domains. The recursive relation is
    // the current frontier only; recurring.<name> is the accumulated
    // snapshot at the start of the round, never a partial update.
    fn recursive_entry(&mut self,cte:Cte,cells:&mut usize)->Result<Entry,DatabaseError>{
        self.recursive_entry_scoped(cte,cells,None)
    }
    fn recursive_entry_scoped(&mut self,cte:Cte,cells:&mut usize,capture:Option<DependentBinding<'_>>)->Result<Entry,DatabaseError>{
        let Cte{name,columns,mut source,key,payload,..}=cte;
        let recurring=sql::recurring_name(&name);
        if source.set_ops.is_empty()||!source.order.is_empty()||source.limit.is_some()||source.offset!=0{
            return Err(error("recursive CTE requires anchor UNION [ALL] recursive term"));
        }
        // The last UNION separates the complete nonrecursive anchor
        // compound from the recursive term. Do not reinterpret earlier
        // recursive branches as independent seeds.
        let (op,term)=source.set_ops.pop().expect("checked recursive shape");
        let use_recurring=references(self,&term,&recurring,0)?;
        let frontier_refs=references(self,&term,&name,0)?;
        if has_ppr_sources(&term){return Err(error("PPR in a recursive CTE term is not supported"));}
        if op.kind!=SetKind::Union||op.by_name||references(self,&source,&name,0)?!=0||
            references(self,&source,&recurring,0)?!=0||frontier_refs==0||
            frontier_refs.saturating_add(use_recurring)>8||
            !term.set_ops.is_empty()||!term.ctes.is_empty(){
            return Err(error("recursive CTE requires a nonrecursive anchor and one to eight direct recursive input occurrences including a frontier reference"));
        }
        // Every occurrence binds the same immutable round relation.
        // Query views own their caches; no occurrence observes a
        // partially admitted candidate from the current round.
        let (types,result)=self.with_dependent_query(source,capture,cells,|db,q,_|db.select_typed(q))?;
        let ResultSet::Rows{columns:headings,rows}=result else{return Err(error("recursive anchor requires rows"));};
        let names=names(headings,columns)?;
        if names.len()!=types.len(){return Err(error("recursive anchor width mismatch"));}
        let (key,result_types,aggregates)=recursive_payload_schema(&names,&types,key,payload)?;
        let width=wide::width(&result_types);
        let frontier_types=if op.all{&types}else{&result_types};
        let mut state=RecursionState::new(key,op.all,self.limits.max_table_rows,width);
        if let Some(keyed)=state.keyed.as_mut(){keyed.payload=aggregates;}
        let mut delta=state.admit(rows,&types)?;
        let backup=self.catalog.remove(&name);
        let recurring_backup=self.catalog.remove(&recurring);
        let mut recode_work=0;
        let result=(||{
            for round in 0..=MAX_ROUNDS{
                let empty=delta.is_empty();
                let frontier=self.build_cte(names.clone(),frontier_types.to_vec(),std::mem::take(&mut delta))?;
                self.catalog.insert(name.clone(),frontier);
                // Allocate the recurring relation once. Each next
                // epoch patches only the slots admitted after the
                // preceding SELECT; the SELECT sees a complete snapshot.
                if use_recurring!=0{
                    if round==0{
                        let snapshot=self.build_cte(names.clone(),result_types.clone(),Vec::new())?;
                        self.catalog.insert(recurring.clone(),snapshot);
                    }
                    let snapshot=self.catalog.get_mut(&recurring).ok_or_else(||error("missing recurring state"))?;
                    sync_recurring(snapshot,&state,&mut recode_work)?;
                }
                if empty{
                    if round==0{
                        // Even an empty anchor must bind the recursive
                        // output schema. Use the same scoped lowering
                        // as a nonempty round, including USING/ASOF.
                        let recursive_types=self.with_dependent_query(term.clone(),capture,cells,
                            |db,q,_|db.with_ctes(q,|db,q|db.ctas_types(&q)))?;
                        check_recursive_domains(&types,&recursive_types)?;
                    }
                    break;
                }
                if round==MAX_ROUNDS{return Err(error("recursive CTE iteration limit"));}
                // Bind against the freshly installed immutable frontier,
                // never materialize the recursive term before its round.
                let (recursive_types,result)=self.with_dependent_query(term.clone(),capture,cells,|db,q,_|db.select_typed(q))?;
                let ResultSet::Rows{rows,..}=result else{return Err(error("recursive term requires rows"));};
                let rows=normalize_recursive_candidates(rows,&types,&recursive_types)?;
                delta=state.admit(rows,&types)?;
            }
            charge(cells,state.rows.len().max(1),width)?;
            if use_recurring!=0{
                // The last synchronized recurring entry already holds
                // the final state; transfer it without another recode.
                self.catalog.remove(&recurring).ok_or_else(||error("missing final recurring state"))
            }else{
                self.build_cte(names,result_types.clone(),state.rows)
            }
        })();
        self.catalog.remove(&name);self.catalog.remove(&recurring);
        if let Some(old)=backup{self.catalog.insert(name,old);}
        if let Some(old)=recurring_backup{self.catalog.insert(recurring,old);}
        result
    }
}

#[cfg(test)]
mod keyed_state_tests{
    use super::*;
    fn row(k:i128,v:i128)->Row{vec![Value::Integer(k),Value::Integer(v)]}
    #[test]
    fn sum_count_use_prior_accumulators_not_previous_candidate(){
        let types=[LogicalType::BigInt,LogicalType::BigInt,LogicalType::Varchar];
        let r=|n,t|vec![Value::Integer(1),n,t];
        let mut s=RecursionState::new(Some(vec![0]),false,10,4);
        s.keyed.as_mut().unwrap().payload=vec![(1,Agg::Sum),(2,Agg::Count)];
        let input=vec![r(Value::Null,Value::Null),r(Value::Integer(4),Value::Text("x".into())),r(Value::Integer(4),Value::Text("x".into()))];
        assert_eq!(s.admit(input,&types).unwrap(),vec![r(Value::Integer(8),Value::Integer(2))]);
        assert_eq!(s.admit(vec![r(Value::Integer(-8),Value::Null)],&types).unwrap(),vec![r(Value::Integer(0),Value::Integer(2))]);
        assert!(s.admit(vec![r(Value::Null,Value::Null)],&types).unwrap().is_empty());
        assert!(s.dirty.is_empty());
        let mut s=RecursionState::new(Some(vec![0]),true,10,4);
        s.keyed.as_mut().unwrap().payload=vec![(1,Agg::Sum),(2,Agg::Count)];
        let raw=r(Value::Null,Value::Null);
        assert_eq!(s.admit(vec![raw.clone()],&types).unwrap(),vec![raw]);
        assert_eq!(s.rows,vec![r(Value::Null,Value::Integer(0))]);
    }
    #[test]
    fn sum_overflow_is_rejected(){
        let types=[LogicalType::BigInt,LogicalType::HugeInt];
        let mut s=RecursionState::new(Some(vec![0]),true,10,3);
        s.keyed.as_mut().unwrap().payload=vec![(1,Agg::Sum)];
        s.admit(vec![row(1,i128::MAX)],&types).unwrap();
        assert!(s.admit(vec![row(1,1)],&types).is_err());
    }
    #[test]
    fn aggregate_payloads_fold_prior_and_all_candidates(){
        let types=[LogicalType::BigInt;4];
        let r=|a,b,c,d|vec![Value::Integer(a),b,c,d];
        let v=Value::Integer;
        let mut s=RecursionState::new(Some(vec![0]),false,10,4);
        s.keyed.as_mut().unwrap().payload=vec![(1,Agg::Min),(2,Agg::Max)];
        let initial=r(1,v(8),Value::Null,v(1));
        assert_eq!(s.admit(vec![initial],&types).unwrap().len(),1);
        let expected=r(1,v(3),v(9),Value::Null);
        assert_eq!(s.admit(vec![r(1,v(3),v(9),v(2)),r(1,v(7),Value::Null,Value::Null)],&types).unwrap(),vec![expected.clone()]);
        assert_eq!(s.rows,vec![expected.clone()]);
        assert!(s.admit(vec![r(1,Value::Null,v(4),Value::Null)],&types).unwrap().is_empty());
        assert!(s.dirty.is_empty());
        assert_eq!(s.rows,vec![expected]);
    }
    #[test]
    fn aggregate_union_all_forwards_raw_inputs_and_syncs_final_values(){
        let db=Database::default();
        let types=vec![LogicalType::BigInt,LogicalType::UHugeInt];
        let mut s=RecursionState::new(Some(vec![0]),true,10,3);
        s.keyed.as_mut().unwrap().payload=vec![(1,Agg::Max)];
        let mut e=db.build_cte(vec!["k".into(),"v".into()],types.clone(),Vec::new()).unwrap();
        let mut work=0;
        let high=vec![Value::Integer(1),Value::Unsigned(u128::MAX)];
        let low=vec![Value::Integer(1),Value::Unsigned(0)];
        let candidates=vec![high.clone(),low.clone()];
        assert_eq!(s.admit(candidates.clone(),&types).unwrap(),candidates);
        sync_recurring(&mut e,&s,&mut work).unwrap();
        let before=work;
        assert_eq!(s.admit(vec![low.clone()],&types).unwrap(),vec![low]);
        sync_recurring(&mut e,&s,&mut work).unwrap();
        assert_eq!(work,before);
        assert_eq!(s.rows,vec![high.clone()]);
        assert_eq!(super::super::wide_select::read_value_at(&e.table.blocks[0],types[1],&e.dictionary,1,0),high[1]);
    }
    #[test]
    fn keyed_union_compares_final_epoch_not_transient_payload(){
        let types=[LogicalType::BigInt;2];
        let mut s=RecursionState::new(Some(vec![0]),false,10,2);
        assert_eq!(s.admit(vec![row(1,2),row(1,3)],&types).unwrap(),vec![row(1,3)]);
        assert!(s.admit(vec![row(1,4),row(1,3)],&types).unwrap().is_empty());
        assert_eq!(s.admit(vec![row(1,2),row(2,7)],&types).unwrap(),vec![row(1,2),row(2,7)]);
        assert_eq!(s.rows,vec![row(1,2),row(2,7)]);
    }
    #[test]
    fn recurring_patches_preserve_slots_and_only_recode_changed_lanes(){
        let db=Database::default();
        let types=vec![LogicalType::BigInt;2];
        let mut s=RecursionState::new(Some(vec![0]),false,10_000,2);
        let mut e=db.build_cte(vec!["k".into(),"v".into()],types.clone(),Vec::new()).unwrap();
        let mut work=0;
        s.admit((0..BLOCK_ROWS+1).map(|i|row(i as i128,7)).collect(),&types).unwrap();
        sync_recurring(&mut e,&s,&mut work).unwrap();
        assert_eq!(e.table.block_count(),2);
        let before=work;
        s.admit(vec![row(0,9),row(BLOCK_ROWS as i128,7)],&types).unwrap();
        sync_recurring(&mut e,&s,&mut work).unwrap();
        assert_eq!(work-before,BLOCK_ROWS);
        assert_eq!(e.table.blocks[0].column(0).unwrap().get(0),Some(0));
        assert_eq!(e.table.blocks[0].column(1).unwrap().get(0),Some(9));
        assert_eq!(e.table.blocks[1].column(1).unwrap().get(0),Some(7));
        let before=work;
        s.admit(vec![row((BLOCK_ROWS+1) as i128,8)],&types).unwrap();
        sync_recurring(&mut e,&s,&mut work).unwrap();
        assert_eq!(work-before,4);
        assert_eq!(e.table.blocks[1].row_count(),2);
        assert_eq!(e.table.blocks[1].column(1).unwrap().get(1),Some(8));
        let before=work;
        assert!(s.admit(vec![row(0,10),row(0,9)],&types).unwrap().is_empty());
        sync_recurring(&mut e,&s,&mut work).unwrap();
        assert_eq!(work,before);
        assert_eq!(e.rows,BLOCK_ROWS+2);
    }
    #[test]
    fn recurring_all_updates_last_payload_but_preserves_frontier_multiplicity(){
        let db=Database::default();
        let types=vec![LogicalType::BigInt;2];
        let mut s=RecursionState::new(Some(vec![0]),true,100,2);
        let mut e=db.build_cte(vec!["k".into(),"v".into()],types.clone(),Vec::new()).unwrap();
        let mut work=0;
        assert_eq!(s.admit(vec![row(1,2),row(1,3)],&types).unwrap().len(),2);
        sync_recurring(&mut e,&s,&mut work).unwrap();
        assert_eq!(e.rows,1);
        assert_eq!(e.table.blocks[0].column(1).unwrap().get(0),Some(3));
        let before=work;
        assert_eq!(s.admit(vec![row(1,4),row(1,3)],&types).unwrap().len(),2);
        sync_recurring(&mut e,&s,&mut work).unwrap();
        assert_eq!(work,before);
    }
    #[test]
    fn recurring_append_only_text_and_wide_coordinates(){
        let db=Database::default();
        let types=vec![LogicalType::Varchar,LogicalType::UHugeInt];
        let mut s=RecursionState::new(None,true,100,3);
        let mut e=db.build_cte(vec!["s".into(),"v".into()],types.clone(),Vec::new()).unwrap();
        let mut work=0;
        let a=vec![Value::Text("z".into()),Value::Unsigned(u128::MAX)];
        let b=vec![Value::Text("a".into()),Value::Unsigned(0)];
        s.admit(vec![a.clone()],&types).unwrap();sync_recurring(&mut e,&s,&mut work).unwrap();
        s.admit(vec![b.clone(),vec![Value::Null,Value::Null]],&types).unwrap();
        sync_recurring(&mut e,&s,&mut work).unwrap();
        let block=&e.table.blocks[0];
        let read=|i|vec![super::super::wide_select::read_value_at(block,types[0],&e.dictionary,0,i),
            super::super::wide_select::read_value_at(block,types[1],&e.dictionary,1,i)];
        assert_eq!(read(0),a);assert_eq!(read(1),b);assert_eq!(read(2),vec![Value::Null,Value::Null]);
    }
    #[test]
    fn keyed_union_all_forwards_every_candidate_even_unchanged(){
        let types=[LogicalType::BigInt;2];
        let mut s=RecursionState::new(Some(vec![0]),true,10,2);
        let candidates=vec![row(1,2),row(1,3),row(1,3)];
        assert_eq!(s.admit(candidates.clone(),&types).unwrap(),candidates);
        assert_eq!(s.rows,vec![row(1,3)]);
        assert_eq!(s.admit(vec![row(1,3)],&types).unwrap(),vec![row(1,3)]);
    }
}


pub(super) fn has_json_sources(s:&Select)->bool{
    s.relations.iter().any(|r|r.json_source.is_some())||s.set_ops.iter().any(|(_,rhs)|has_json_sources(rhs))
}
#[cfg(test)]
mod json_relation_sql_tests{
    use super::*;
    #[test]
    fn table_functions_ctas_scope_and_empty_schema(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute(r#"SELECT key,id,parent,CAST(value AS VARCHAR),fullkey FROM json_tree('{"a":[1,2]}') ORDER BY id"#).unwrap()else{panic!("rows")};
        assert_eq!(rows[0],vec![Value::Null,Value::Integer(0),Value::Null,Value::Text(r#"{"a":[1,2]}"#.into()),Value::Text("$".into())]);
        assert_eq!(rows[2],vec![Value::Text("0".into()),Value::Integer(3),Value::Integer(2),Value::Text("1".into()),Value::Text("$.a[0]".into())]);
        db.execute(r#"CREATE TABLE out AS SELECT * FROM json_each('{"a":1,"b":2}')"#).unwrap();
        assert_eq!(db.column_types("out").unwrap().len(),9);
        let ResultSet::Rows{rows,..}=db.execute("SELECT id FROM out ORDER BY id").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(2)],vec![Value::Integer(4)]]);
        db.execute("CREATE TABLE empty_result AS SELECT * FROM json_tree(NULL)").unwrap();
        assert_eq!(db.column_types("empty_result").unwrap().len(),9);
        assert_eq!(db.catalog.len(),2);
        assert!(db.execute("SELECT * FROM json_each('invalid')").is_err());
        assert_eq!(db.catalog.len(),2);
    }
}

fn json_rows(schema:&'static [u8],rows:Vec<crate::json::TreeRow>)->Result<Vec<Vec<Value>>,DatabaseError>{
        let json_value=|s:String|->Result<Value,DatabaseError>{
            let encoded=crate::nested::NestedType::Json.encode_value(&crate::nested::NestedValue::Json(s)).map_err(|_|error("invalid expanded JSON value"))?;
            Ok(Value::Nested(schema,encoded.into()))
        };
        let text=|s:Option<String>|s.map(|s|Value::Text(s.into())).unwrap_or(Value::Null);
        rows.into_iter().map(|r|Ok(vec![
            text(r.key),json_value(r.value)?,Value::Text(r.type_name.into()),
            r.atom.map(json_value).transpose()?.unwrap_or(Value::Null),
            Value::Unsigned(r.id.into()),r.parent.map(|p|Value::Unsigned(p.into())).unwrap_or(Value::Null),
            Value::Text(r.fullkey.into()),Value::Text(r.path.into()),Value::Integer(r.rowid.into()),
        ])).collect::<Result<Vec<_>,DatabaseError>>()

}


#[cfg(test)]
mod json_lateral_tests{
    use super::*;
    #[test]
    fn correlated_duplicate_documents_and_null_extension(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,j JSON,p VARCHAR)").unwrap();
        db.execute(r#"INSERT INTO t VALUES (1,'{"a":[10,20]}','$.a'),(2,'{"a":[10,20]}','$.a'),(3,NULL,'$'),(4,'{"a":[]}','$.a'),(5,'{"a":[10,20]}','$.absent')"#).unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT t.id,e.key,e.id FROM t, json_each(t.j,t.p) AS e ORDER BY t.id,e.id").unwrap()else{panic!("rows")};
        let row=|i,k,n|vec![Value::Integer(i),Value::Text(k),Value::Integer(n)];
        assert_eq!(rows,vec![row(1,"0".into(),3),row(1,"1".into(),4),row(2,"0".into(),3),row(2,"1".into(),4)]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT t.id,e.key FROM t LEFT JOIN LATERAL json_each(t.j,t.p) AS e ON TRUE ORDER BY t.id,e.key").unwrap()else{panic!("rows")};
        assert_eq!(rows.len(),7);
        assert_eq!(&rows[4..],&[vec![Value::Integer(3),Value::Null],vec![Value::Integer(4),Value::Null],vec![Value::Integer(5),Value::Null]]);
        let ResultSet::Rows{columns,..}=db.execute("SELECT * FROM t CROSS JOIN LATERAL json_each(t.j,t.p) AS e").unwrap()else{panic!("rows")};
        assert_eq!(columns.len(),12);assert!(!columns.iter().any(|c|c.contains("correlation")));
        assert!(db.execute("SELECT * FROM t, json_each(other.j) AS e").is_err());
        assert_eq!(db.catalog.len(),1);
    }
}


pub(super) fn has_unnest_sources(s:&Select)->bool{
    s.relations.iter().any(|r|r.unnest_source.is_some())||s.items.iter().any(|i|matches!(i,Item::Expression(sql::Scalar::ListCall(crate::list::Function::Unnest,_))))||
        s.set_ops.iter().any(|(_,rhs)|has_unnest_sources(rhs))
}
struct UnnestProjection{
    plan:Option<crate::nested::UnnestPlan>,
    schema:Option<crate::nested::NestedType>,
    input_type:LogicalType,types:Vec<LogicalType>,
    cache:HashMap<Value,std::sync::Arc<Vec<Vec<Value>>>>,
}
impl Database{
    fn materialize_unnest_sources(&mut self,s:&mut Select,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        if s.items.iter().any(|i|matches!(i,Item::Expression(sql::Scalar::ListCall(crate::list::Function::Unnest,_)))){
            self.materialize_unnest(s,cells,backups)?;
        }
        for (_,rhs) in &mut s.set_ops{self.materialize_unnest_sources(rhs,cells,backups)?;}
        Ok(())
    }
    fn materialize_unnest(&mut self,s:&mut Select,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        use crate::nested::{self as ns,NestedType as T,UnnestPlan};
        use crate::list::Function;
        use sql::{Scalar,Name,OrderKey};
        if s.relations.len()!=1||!s.groups.is_empty()||!s.joins.is_empty()||
            s.items.iter().any(|i|matches!(i,Item::Aggregate(..)|Item::AggregateExpression(..)))||
            s.distinct.as_ref().is_some_and(|v|!v.is_empty()){
            return Err(error("UNNEST currently requires a single input and nonaggregate projection"));
        }
        if s.relations[0].table=="\0.unnest_unit"{
            let entry=self.build_cte(vec!["_unit".into()],vec![LogicalType::BigInt],vec![vec![Value::Integer(1)]])?;
            let name=temporary_relation_name(&self.catalog,backups.len(),"unnest_unit")?;
            self.catalog.insert(name.clone(),entry);s.relations[0].table=name.clone();backups.push((name,None));
        }
        let input=self.catalog.get(&s.relations[0].table).ok_or_else(||error("unknown UNNEST source"))?;
        let alias=s.relations[0].alias.clone();
        let mut items=Vec::new();let mut headings=Vec::new();let mut depths=Vec::new();let mut nulls=Vec::new();
        for (item,heading) in s.items.iter().zip(&s.aliases){
            if matches!(item,Item::Star){
                for n in &input.names{
                    items.push(Item::Column(Name{qualifier:Some(alias.clone()),column:n.clone()}));
                    headings.push(n.clone());depths.push(0);nulls.push(false);
                }
            }else if let Item::Expression(Scalar::ListCall(Function::Unnest,args))=item{
                let expr=args.first().ok_or_else(||error("UNNEST argument required"))?;
                let depth=match args.get(1){None=>1,Some(Scalar::Literal(Some(n))) if *n>0=>*n as usize,_=>return Err(error("invalid UNNEST depth"))};
                items.push(Item::Expression(expr.clone()));
                headings.push(heading.clone().unwrap_or_else(||item_label(item)));
                depths.push(depth);nulls.push(matches!(expr,Scalar::Literal(None)));
            }else{
                items.push(item.clone());headings.push(heading.clone().unwrap_or_else(||item_label(item)));
                depths.push(0);nulls.push(false);
            }
        }
        let mut source=s.clone();
        source.items=items;source.aliases=(0..depths.len()).map(|i|Some(format!("_un_input_{i}"))).collect();
        source.distinct_args=vec![false;depths.len()];
        source.set_ops.clear();source.ctes.clear();source.order.clear();source.limit=None;source.offset=0;source.distinct=None;
        let (input_types,result)=self.select_typed(source)?;
        let ResultSet::Rows{rows,..}=result else{return Err(error("UNNEST source requires rows"));};
        let mut projections=Vec::new();let mut output_names=Vec::new();let mut output_types=Vec::new();
        for (i,&ty) in input_types.iter().enumerate(){
            let (schema,plan,types)=if depths[i]==0{(None,None,vec![ty])}
            else{
                let schema=if nulls[i]{T::List(Box::new(T::Scalar(LogicalType::BigInt)))}
                else{ns::catalog_schema(ty).map_err(|_|error("unsupported UNNEST input type"))?};
                let plan=UnnestPlan::new(&schema,depths[i]).map_err(|_|error("invalid UNNEST schema or depth"))?;
                let types=plan.fields.iter().map(|(_,t)|ns::catalog_type(t).map_err(|_|error("unsupported UNNEST output type"))).collect::<Result<Vec<_>,_>>()?;
                (Some(schema),Some(plan),types)
            };
            if let Some(plan)=&plan{
                for (field,_) in &plan.fields{
                    output_names.push(field.clone().unwrap_or_else(||headings[i].clone()));
                }
            }else{output_names.push(headings[i].clone());}
            output_types.extend(types.iter().copied());
            projections.push(UnnestProjection{plan,schema,input_type:ty,types,cache:HashMap::new()});
        }
        let width=wide::width(&output_types);
        if width==0||width>256{return Err(error("UNNEST output width limit"));}
        let mut output=Vec::new();let mut dictionary=super::Dictionary::default();let mut work=0usize;
        let mut cache_cells=0usize;let mut output_bytes=0usize;
        for row in rows{
            if row.len()!=projections.len(){return Err(error("UNNEST input width mismatch"));}
            let mut chunks=Vec::new();let mut row_count=0;let mut any_list=false;
            for (p,value) in projections.iter_mut().zip(row){
                if let (Some(plan),Some(schema))=(&p.plan,&p.schema){
                    let chunk=if let Some(v)=p.cache.get(&value){v.clone()}else{
                        let nested=super::typed_arithmetic::unnest_input_value(p.input_type,&value)?;
                        let rows=plan.expand(schema,nested).map_err(|_|error("UNNEST expansion limit or value mismatch"))?;
                        charge(&mut cache_cells,rows.len().max(1),p.types.len())?;
                        let rows=rows.into_iter().map(|row|{
                            if row.len()!=p.types.len(){return Err(error("UNNEST plan width mismatch"));}
                            row.into_iter().zip(&p.types).map(|(v,t)|super::typed_arithmetic::unnest_output_value(*t,v,&mut dictionary,&mut work)).collect::<Result<Vec<_>,_>>()
                        }).collect::<Result<Vec<_>,DatabaseError>>()?;
                        let rows=std::sync::Arc::new(rows);
                        if p.cache.len()>=crate::text::MAX_ENTRIES{return Err(error("UNNEST distinct input limit"));}
                        p.cache.insert(value,rows.clone());rows
                    };
                    if plan.expands_rows{any_list=true;row_count=row_count.max(chunk.len());}
                    chunks.push((plan.expands_rows,p.types.len(),chunk));
                }else{chunks.push((false,1,std::sync::Arc::new(vec![vec![value]])));}
            }
            if !any_list{row_count=1;}
            if row_count>self.limits.max_table_rows.saturating_sub(output.len()){return Err(error("UNNEST output row limit"));}
            charge(cells,row_count,width)?;
            for i in 0..row_count{
                let mut values=Vec::with_capacity(output_types.len());
                for (expand,w,chunk) in &chunks{
                    let index=if *expand{i}else{0};
                    if let Some(v)=chunk.get(index){values.extend(v.iter().cloned());}
                    else{values.extend(std::iter::repeat(Value::Null).take(*w));}
                }
                for v in &values{
                    let bytes=unnest_value_bytes(v);
                    output_bytes=output_bytes.checked_add(bytes).ok_or_else(||error("UNNEST payload overflow"))?;
                    if output_bytes>crate::text::MAX_BYTES{return Err(error("UNNEST payload limit"));}
                }
                output.push(values);
            }
        }
        let keys=super::bind_order(&s.order,&output_names,|n|{
            if n.qualifier.as_ref().is_some_and(|q|q!=&alias){return Err(error("unknown UNNEST ORDER BY qualifier"));}
            let mut found=output_names.iter().enumerate().filter(|(_,name)|*name==&n.column).map(|(i,_)|i);
            let i=found.next().ok_or_else(||error("UNNEST ORDER BY requires projected column"))?;
            if found.next().is_some(){return Err(error("ambiguous UNNEST ORDER BY column"));}Ok(i)
        })?;
        s.order=keys.into_iter().map(|(i,descending,nulls_first)|sql::Order{key:OrderKey::Position(i),descending,nulls_first}).collect();
        let names=(0..output_names.len()).map(|i|format!("_un_output_{i}")).collect::<Vec<_>>();
        let entry=self.build_cte(names.clone(),output_types,output)?;
        let name=temporary_relation_name(&self.catalog,backups.len(),"unnest")?;
        self.catalog.insert(name.clone(),entry);backups.push((name.clone(),None));
        s.relations=vec![sql::Relation{table:name,alias:"\0.unnest".into(),json_source:None,series_source:None,unnest_source:None,ppr_source:None,derived:None}];
        s.items=names.into_iter().map(|column|Item::Column(Name{qualifier:None,column})).collect();
        s.aliases=output_names.into_iter().map(Some).collect();s.distinct_args=vec![false;s.items.len()];s.filter=None;
        Ok(())
    }
}
fn deferred_group_all_key(n:&sql::Name)->bool{
    n.qualifier.is_none()&&n.column==sql::GROUP_ALL_EXPANSION
}
fn has_local_group_all_expansion(s:&Select)->bool{
    s.groups.iter().any(deferred_group_all_key)
}
pub(super) fn has_group_all_expansion(s:&Select)->bool{
    has_local_group_all_expansion(s)||s.set_ops.iter().any(|(_,rhs)|has_group_all_expansion(rhs))
}
pub(super) fn has_using_joins(s:&Select)->bool{
    s.using_join.is_some()||s.set_ops.iter().any(|(_,rhs)|has_using_joins(rhs))
}
// Keep the optimized eight-axis aggregate kernel unchanged. Wider
// ordinary INNER joins use the bounded projected SQL engine instead.
fn needs_bounded_join_aggregate(s:&Select)->bool{
    let n=s.relations.len();
    if n<2||s.asof||s.positional||s.using_join.is_some()||!s.using_columns.is_empty()||
        s.joins.iter().any(|j|*j!=sql::JoinType::Inner)||!s.join_predicates.is_empty()||!s.join_expressions.is_empty(){
        return false;
    }
    let statistics=super::statistical_aggregate::has_statistics(s);
    if statistics&&(s.distinct.is_some()||s.distinct_args.iter().any(|&v|v)){return false;}
    if statistics&&(n>8||s.equalities.is_empty()||!s.range_comparisons.is_empty()){
        return true;
    }
    if n<=8{return false;}
    if s.groups.is_empty()&&s.items.len()==1&&matches!(s.items.first(),Some(Item::Aggregate(Agg::Count,None))){
        return false;
    }
    !s.groups.is_empty()||s.items.iter().any(|i|matches!(i,Item::Aggregate(..)|Item::AggregateExpression(..)))
}
pub(super) fn has_outer_chains(s:&Select)->bool{
    needs_bounded_join_aggregate(s)||
        (s.relations.len()>2&&(s.joins.iter().any(|j|*j!=sql::JoinType::Inner)||!s.join_predicates.is_empty()))||
        s.set_ops.iter().any(|(_,rhs)|has_outer_chains(rhs))
}
fn temporary_relation_name(catalog:&BTreeMap<String,Entry>,mut i:usize,kind:&str)->Result<String,DatabaseError>{
    loop{
        let name=format!("\0.{kind}_{i}");
        if !catalog.contains_key(&name){return Ok(name);}
        i=i.checked_add(1).ok_or_else(||error("temporary relation name overflow"))?;
    }
}
fn item_label(item:&Item)->String{
    match item{Item::Column(n)=>n.column.clone(),Item::Expression(e)=>e.label(),_=>"_expression".into()}
}
fn unnest_value_bytes(v:&Value)->usize{
    match v{
        Value::Text(s)=>s.len(),Value::Nested(_,s)|Value::Blob(s)|Value::BitString(s)|Value::Map(_,_,s)=>s.len(),
        Value::TextList(v)=>v.iter().map(|s|s.as_ref().map_or(1,|s|s.len().saturating_add(1))).fold(0usize,usize::saturating_add),
        Value::BigIntList(v)=>v.len().saturating_mul(9),Value::UBigIntList(v)=>v.len().saturating_mul(9),
        Value::BoolList(v)=>v.len(),Value::FloatList(v)=>v.len().saturating_mul(9),Value::DecimalList(v)=>v.len().saturating_mul(17),
        _=>0,
    }
}
#[cfg(test)]
mod unnest_sql_tests{
    use super::*;
    #[test]
    fn zip_padding_recursion_structs_and_scope(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT unnest([1,2,3]) AS a,unnest([10,20]) AS b").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(10)],vec![Value::Integer(2),Value::Integer(20)],vec![Value::Integer(3),Value::Null]]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT unnest([[1,2],[3]],recursive := true) AS x").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1)],vec![Value::Integer(2)],vec![Value::Integer(3)]]);
        let ResultSet::Rows{columns,rows}=db.execute("SELECT unnest(struct_pack(a:=1,b:=struct_pack(c:=2)),max_depth := 2)").unwrap()else{panic!("rows")};
        assert_eq!(columns,vec!["a","c"]);assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2)]]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT unnest(NULL)").unwrap()else{panic!("rows")};assert!(rows.is_empty());
        db.execute("CREATE TABLE t(id BIGINT, a BIGINT[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[5,6]),(2,[5,6]),(3,[]),(4,NULL)").unwrap();
        db.execute("CREATE TABLE out AS SELECT id,unnest(a) AS x FROM t WHERE id > 1").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,x FROM out ORDER BY id,x").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(2),Value::Integer(5)],vec![Value::Integer(2),Value::Integer(6)]]);
        assert_eq!(db.catalog.len(),2);
    }
}


pub(super) fn has_series_sources(s:&Select)->bool{
    s.relations.iter().any(|r|r.series_source.is_some())||s.set_ops.iter().any(|(_,rhs)|has_series_sources(rhs))
}
/// Exact cardinality in a widened domain, independent of the scalar LIST
/// element cap. Every emitted point is admitted by the two endpoints.
fn series_count(start:i64,stop:i64,step:i64,inclusive:bool)->Result<u128,DatabaseError>{
    if step==0{return Err(error("series step cannot be zero"));}
    let delta=i128::from(stop)-i128::from(start);
    if (step>0&&delta<0)||(step<0&&delta>0){return Ok(0);}
    let distance=delta.unsigned_abs();
    let stride=i128::from(step).unsigned_abs();
    Ok(if inclusive{distance/stride+1}else{distance/stride+u128::from(distance%stride!=0)})
}
fn series_parameters(source:&sql::SeriesSource)->Result<Option<(i64,i64,i64)>,DatabaseError>{
    if source.input_columns.iter().any(Option::is_some){return Err(error("series column argument requires a preceding relation"));}
    if source.args.iter().any(Option::is_none){return Ok(None);}
    Ok(Some(match source.args.as_slice(){
        [Some(stop)] => (0,*stop,1),
        [Some(start),Some(stop)] => (*start,*stop,1),
        [Some(start),Some(stop),Some(step)] => (*start,*stop,*step),
        _=>return Err(error("invalid series arity")),
    }))
}
impl Database{
    fn materialize_series_sources(&mut self,s:&mut Select,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        let mut unit=None;
        self.materialize_series_scoped(s,cells,backups,&mut unit)
    }
    fn materialize_series_scoped(&mut self,s:&mut Select,cells:&mut usize,
        backups:&mut Vec<(String,Option<Entry>)>,unit:&mut Option<String>)->Result<(),DatabaseError>{
        // First resolve a standalone preceding series, if present.
        // The second relation may then reference its generated columns.
        if s.relations.len()==2&&s.relations[1].series_source.is_some()&&s.equalities.is_empty()&&s.joins.len()==1{
            if let Some(source)=s.relations[0].series_source.take(){
                let entry=self.series_relation(source,cells)?;
                let name=temporary_relation_name(&self.catalog,backups.len(),"series")?;
                self.catalog.insert(name.clone(),entry);s.relations[0].table=name.clone();backups.push((name,None));
            }
            self.correlated_series(s,cells,backups)?;
        }
        for relation in &mut s.relations{
            let Some(source)=relation.series_source.take()else{continue;};
            // Only the parser's private zero-column SELECT/VALUES
            // singleton is shared. User-created range sources retain
            // independent bindings and their declared names.
            let scalar_unit=relation.alias=="\0.scalar_unit"&&source.args.as_slice()==[Some(1)]&&
                source.input_columns.as_slice()==[None]&&source.temporal.is_none()&&!source.inclusive&&
                !source.ordinality&&source.columns.as_deref().is_some_and(|c|c.len()==1&&c[0]=="_scalar_unit");
            if scalar_unit{
                if let Some(name)=unit.as_ref(){
                    relation.table=name.clone();
                    continue;
                }
            }
            let entry=self.series_relation(source,cells)?;
            let name=temporary_relation_name(&self.catalog,backups.len(),"series")?;
            self.catalog.insert(name.clone(),entry);relation.table=name.clone();backups.push((name.clone(),None));
            if scalar_unit{*unit=Some(name);}
        }
        for (_,rhs) in &mut s.set_ops{self.materialize_series_scoped(rhs,cells,backups,unit)?;}
        Ok(())
    }
    fn series_relation(&self,source:sql::SeriesSource,cells:&mut usize)->Result<Entry,DatabaseError>{
        let mut names=vec![if source.inclusive{"generate_series".into()}else{"range".into()}];
        if source.ordinality{names.push("ordinality".into());}
        let width=names.len();
        if let Some(aliases)=source.columns.as_ref(){
            if aliases.len()>width{return Err(error("series column alias width"));}
            for (dst,src) in names.iter_mut().zip(aliases){*dst=src.clone();}
        }
        if names.iter().collect::<BTreeSet<_>>().len()!=width{return Err(error("duplicate series column name"));}
        if let Some(temporal)=source.temporal{
            return self.temporal_series_relation(names,source.ordinality,source.inclusive,temporal,cells);
        }
        let parameters=series_parameters(&source)?;
        let rows=if let Some((a,b,step))=parameters{
            let count=series_count(a,b,step,source.inclusive)?;
            if count>self.limits.max_table_rows as u128{return Err(error("series row limit"));}
            usize::try_from(count).map_err(|_|error("series cardinality overflow"))?
        }else{0};
        let block_count=rows/BLOCK_ROWS+usize::from(rows%BLOCK_ROWS!=0);
        // Charge physical descriptors rather than nonexistent dense
        // scalar payloads. Normal query/result limits still apply.
        charge(cells,block_count.max(1),width)?;
        let mut blocks=Vec::with_capacity(block_count);
        if let Some((start,_,step))=parameters{
            let mut offset=0usize;
            while offset<rows{
                let len=(rows-offset).min(BLOCK_ROWS);
                let base=i64::try_from(i128::from(start)+i128::from(step)*(offset as i128)).map_err(|_|error("series endpoint overflow"))?;
                let mut cols=vec![crate::predicate::Column::affine(base,step,len).map_err(QueryError::from)?];
                if source.ordinality{
                    let ordinal=i64::try_from(offset.checked_add(1).ok_or_else(||error("ordinality overflow"))?).map_err(|_|error("ordinality overflow"))?;
                    cols.push(crate::predicate::Column::affine(ordinal,1,len).map_err(QueryError::from)?);
                }
                blocks.push(PredicateBlock::from_columns(len,cols,cache_limit()).map_err(QueryError::from)?);
                offset+=len;
            }
        }
        Ok(Entry{names,types:vec![LogicalType::BigInt;width],
            table:crate::query::Table::new(width,blocks)?,rows,dictionary:super::Dictionary::default(),
            defaults:vec![None;width],not_null:vec![true;width],checks:Vec::new(),keys:Vec::new(),foreign:Vec::new()})
    }
}
#[cfg(test)]
mod native_series_relation_tests{
    use super::*;
    #[test]
    fn exact_cardinality_and_endpoint_edges(){
        assert_eq!(series_count(0,10,3,false).unwrap(),4);
        assert_eq!(series_count(0,9,3,false).unwrap(),3);
        assert_eq!(series_count(0,9,3,true).unwrap(),4);
        assert_eq!(series_count(9,0,-3,true).unwrap(),4);
        assert_eq!(series_count(9,0,-3,false).unwrap(),3);
        assert_eq!(series_count(5,5,1,false).unwrap(),0);
        assert_eq!(series_count(5,5,-1,true).unwrap(),1);
        assert_eq!(series_count(i64::MIN,i64::MAX,1,true).unwrap(),1u128<<64);
        assert_eq!(series_count(i64::MAX,i64::MIN,i64::MIN,true).unwrap(),2);
        assert!(series_count(1,2,0,false).is_err());
    }
    #[test]
    fn physical_affine_series_blocks(){
        let db=Database::default();
        let entry=db.series_relation(sql::SeriesSource{args:vec![Some(-2),Some(100_000),Some(2)],input_columns:vec![None;3],temporal:None,inclusive:false,ordinality:true,columns:None},&mut 0).unwrap();
        assert_eq!(entry.rows,50_001);
        for b in 0..entry.table.block_count(){
            let block=entry.table.block_at(b).unwrap();
            let offset=b*BLOCK_ROWS;
            assert_eq!(block.column(0).unwrap().get(0),Some(-2+2*offset as i64));
            assert_eq!(block.column(1).unwrap().get(0),Some(1+offset as i64));
            if block.row_count()>1{
                assert_eq!(block.column(0).unwrap().affine_parameters(),Some((-2+2*offset as i64,2)));
            }
        }
    }
    #[test]
    fn series_sql_count_filter_ordinal_and_scope(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM range(1000000)").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Count(1000000)]]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT x,n FROM generate_series(9,0,-3) WITH ORDINALITY AS r(x,n) ORDER BY n").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(9),Value::Integer(1)],vec![Value::Integer(6),Value::Integer(2)],vec![Value::Integer(3),Value::Integer(3)],vec![Value::Integer(0),Value::Integer(4)]]);
        db.execute("CREATE TABLE out AS SELECT range AS x FROM range(0,10,2) WHERE range >= 4").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM out ORDER BY x").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(4)],vec![Value::Integer(6)],vec![Value::Integer(8)]]);
        assert!(db.execute("SELECT * FROM range(0,10,0)").is_err());
        assert_eq!(db.catalog.len(),1);
    }
}


/// A same-sign calendar interval is monotone. Reject ambiguous mixed
/// signs rather than infer a direction from a nominal month duration.
fn calendar_direction(step:crate::temporal::Interval)->Result<bool,DatabaseError>{
    let positive=step.months>0||step.days>0||step.micros>0;
    let negative=step.months<0||step.days<0||step.micros<0;
    if positive&&negative{return Err(error("mixed-sign calendar interval is not supported"));}
    if !positive&&!negative{return Err(error("series step cannot be zero"));}
    Ok(positive)
}
fn temporal_within(value:i64,stop:i64,ascending:bool,inclusive:bool)->bool{
    if ascending{value<stop||(inclusive&&value==stop)}else{value>stop||(inclusive&&value==stop)}
}
impl Database{
    fn temporal_series_relation(&self,names:Vec<String>,ordinality:bool,inclusive:bool,source:sql::TemporalSeries,cells:&mut usize)->Result<Entry,DatabaseError>{
        use crate::predicate::Column;
        use crate::temporal::{self, MICROS_PER_DAY};
        let width=names.len();
        let mut types=vec![LogicalType::Timestamp];if ordinality{types.push(LogicalType::BigInt);}
        let mut blocks=Vec::new();let mut rows=0usize;
        if let (Some(start),Some(stop),Some(step))=(source.start,source.stop,source.step){
            if [start,stop].iter().any(|&v|v==i64::MIN||v==i64::MAX){return Err(error("series bounds must be finite"));}
            let delta=i128::from(step.days)*i128::from(MICROS_PER_DAY)+i128::from(step.micros);
            if step.months==0{
                // In the timezone-free TIMESTAMP domain, day and
                // microsecond intervals are exactly additive.
                if delta==0{return Err(error("series step cannot be zero"));}
                let distance=i128::from(stop)-i128::from(start);
                let count=if (delta>0&&distance<0)||(delta<0&&distance>0){0}else{
                    let n=distance.unsigned_abs();let d=delta.unsigned_abs();
                    if inclusive{n/d+1}else{n/d+u128::from(n%d!=0)}
                };
                if count>self.limits.max_table_rows as u128{return Err(error("temporal series row limit"));}
                rows=usize::try_from(count).map_err(|_|error("temporal series count overflow"))?;
                let count=rows/BLOCK_ROWS+usize::from(rows%BLOCK_ROWS!=0);
                charge(cells,count.max(1),width)?;
                blocks.reserve(count);
                let mut offset=0usize;
                while offset<rows{
                    let len=(rows-offset).min(BLOCK_ROWS);
                    let base=i64::try_from(i128::from(start)+delta*(offset as i128)).map_err(|_|error("timestamp series overflow"))?;
                    let first=if len==1{Column::constant(Some(base),1)}
                    else if let Ok(stride)=i64::try_from(delta){
                        Column::affine(base,stride,len).map_err(QueryError::from)?
                    }else{
                        // A stride wider than i64 can span at most two
                        // representable points; retain exact coordinates.
                        let values=(0..len).map(|i|i64::try_from(i128::from(base)+delta*(i as i128)).map(Some).map_err(|_|error("timestamp series overflow"))).collect::<Result<Vec<_>,_>>()?;
                        crate::representation::choose(values)
                    };
                    let mut cols=vec![first];
                    if ordinality{
                        let ordinal=i64::try_from(offset+1).map_err(|_|error("ordinality overflow"))?;
                        cols.push(Column::affine(ordinal,1,len).map_err(QueryError::from)?);
                    }
                    blocks.push(PredicateBlock::from_columns(len,cols,cache_limit()).map_err(QueryError::from)?);
                    offset+=len;
                }
            }else{
                let ascending=calendar_direction(step)?;
                let mut current=start;
                let mut values=Vec::with_capacity(BLOCK_ROWS);
                while temporal_within(current,stop,ascending,inclusive){
                    if rows>=self.limits.max_table_rows{return Err(error("temporal series row limit"));}
                    charge(cells,1,width)?;
                    values.push(Some(current));rows+=1;
                    if values.len()==BLOCK_ROWS{
                        push_calendar_block(&mut blocks,&mut values,rows,ordinality)?;
                    }
                    if current==stop{break;}
                    // Repeated calendar addition is intentional: e.g.
                    // Jan 31 -> Feb 28 -> Mar 28, not Mar 31.
                    let next=temporal::apply_interval(LogicalType::Timestamp,current,step,false).map_err(DatabaseError::Sql)?;
                    if (ascending&&next<=current)||(!ascending&&next>=current){return Err(error("calendar series did not advance"));}
                    current=next;
                }
                if !values.is_empty(){push_calendar_block(&mut blocks,&mut values,rows,ordinality)?;}
            }
        }
        Ok(Entry{names,types,table:crate::query::Table::new(width,blocks)?,rows,dictionary:super::Dictionary::default(),
            defaults:vec![None;width],not_null:vec![true;width],checks:Vec::new(),keys:Vec::new(),foreign:Vec::new()})
    }
}
fn push_calendar_block(blocks:&mut Vec<PredicateBlock>,values:&mut Vec<Option<i64>>,rows:usize,ordinality:bool)->Result<(),DatabaseError>{
    let len=values.len();
    let mut cols=vec![crate::representation::choose(std::mem::take(values))];
    if ordinality{
        let first=i64::try_from(rows-len+1).map_err(|_|error("ordinality overflow"))?;
        cols.push(crate::predicate::Column::affine(first,1,len).map_err(QueryError::from)?);
    }
    blocks.push(PredicateBlock::from_columns(len,cols,cache_limit()).map_err(QueryError::from)?);
    Ok(())
}
#[cfg(test)]
mod temporal_series_tests{
    use super::*;
    #[test]
    fn affine_and_calendar_series(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT CAST(x AS VARCHAR),n FROM generate_series(DATE '2024-01-31',DATE '2024-04-30',INTERVAL '1 month') WITH ORDINALITY AS s(x,n) ORDER BY n").unwrap()else{panic!("rows")};
        let dates=["2024-01-31","2024-02-29","2024-03-29","2024-04-29"];
        assert_eq!(rows,dates.iter().enumerate().map(|(i,date)|vec![Value::Text(crate::temporal::format_timestamp(crate::temporal::parse_timestamp(date).unwrap()).into()),Value::Integer(i as i128+1)]).collect::<Vec<_>>());
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM range(TIMESTAMP '2024-01-01 00:00:00',TIMESTAMP '2024-01-02 00:00:00',INTERVAL '1 hour')").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Count(24)]]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM generate_series(DATE '2024-01-03',DATE '2024-01-01',INTERVAL '-1 day')").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Count(3)]]);
        db.execute("CREATE TABLE out AS SELECT range AS ts FROM range(DATE '2024-01-01',DATE '2024-01-03',INTERVAL '1 day')").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Timestamp][..]));
        assert!(db.execute("SELECT * FROM range(DATE '2024-01-01',DATE '2024-01-03',INTERVAL '0 days')").is_err());
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn temporal_fixed_stride_remains_affine(){
        let db=Database::default();
        let entry=db.temporal_series_relation(vec!["range".into(),"ordinality".into()],true,false,sql::TemporalSeries{
            start:Some(0),stop:Some(100_000),step:Some(crate::temporal::Interval{months:0,days:0,micros:1})
        },&mut 0).unwrap();
        assert_eq!(entry.rows,100_000);
        let b=entry.table.block_at(0).unwrap();
        assert_eq!(b.column(0).unwrap().affine_parameters(),Some((0,1)));
        assert_eq!(b.column(1).unwrap().affine_parameters(),Some((1,1)));
    }
}


/// FROM UNNEST is a row-producing sequence function. Unlike SELECT
/// UNNEST, a STRUCT-valued element is one logical output column.
fn from_unnest_schema(ty:LogicalType,untyped_null:bool,source:&sql::UnnestSource)->Result<(crate::nested::NestedType,LogicalType,Vec<String>,Vec<LogicalType>),DatabaseError>{
    use crate::nested::{self as ns,NestedType as T};
    let schema=if untyped_null{T::List(Box::new(T::Scalar(LogicalType::BigInt)))}
        else{ns::catalog_schema(ty).map_err(|_|error("unsupported FROM UNNEST input"))?};
    let child=ns::sequence_child(&schema).ok_or_else(||error("FROM UNNEST requires LIST or ARRAY"))?;
    let child_ty=ns::catalog_type(child).map_err(|_|error("unsupported UNNEST element type"))?;
    let child=child.clone();
    let mut names=vec!["unnest".to_owned()];let mut types=vec![child_ty];
    if source.ordinality{names.push("ordinality".into());types.push(LogicalType::BigInt);}
    if let Some(aliases)=&source.columns{
        if aliases.len()>names.len(){return Err(error("UNNEST alias width mismatch"));}
        for (n,a) in names.iter_mut().zip(aliases){*n=a.clone();}
    }
    if names.iter().collect::<BTreeSet<_>>().len()!=names.len(){return Err(error("duplicate UNNEST output name"));}
    Ok((child,child_ty,names,types))
}
fn from_unnest_rows(value:crate::nested::NestedValue,child:&crate::nested::NestedType,child_ty:LogicalType,ordinality:bool,dictionary:&mut super::Dictionary,work:&mut usize,bytes:&mut usize,remaining:usize)->Result<Vec<Vec<Value>>,DatabaseError>{
    use crate::nested::NestedValue as V;
    let values=match value{V::Null=>return Ok(Vec::new()),V::Sequence(v)=>v,_=>return Err(error("invalid FROM UNNEST input"))};
    if values.len()>remaining{return Err(error("FROM UNNEST row limit"));}
    let mut rows=Vec::with_capacity(values.len());
    for (i,v) in values.into_iter().enumerate(){
        let encoded=child.encode_value(&v).map_err(|_|error("invalid UNNEST element"))?;
        *bytes=bytes.checked_add(encoded.len()).ok_or_else(||error("UNNEST byte overflow"))?;
        if *bytes>crate::text::MAX_BYTES{return Err(error("UNNEST byte limit"));}
        let v=super::typed_arithmetic::unnest_output_value(child_ty,v,dictionary,work)?;
        let mut row=vec![v];
        if ordinality{row.push(Value::Integer(i as i128+1));}
        rows.push(row);
    }
    Ok(rows)
}
impl Database{
    fn materialize_from_unnest(&mut self,s:&mut Select,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        if s.relations.len()==2&&s.relations[0].unnest_source.is_none()&&s.relations[1].unnest_source.is_some()&&s.equalities.is_empty()&&s.joins.len()==1{
            if !matches!(s.joins[0],sql::JoinType::Inner|sql::JoinType::Left){return Err(error("unsupported UNNEST lateral join"));}
            self.correlated_from_unnest(s,cells,backups)?;
        }
        for relation in &mut s.relations{
            let Some(source)=relation.unnest_source.take()else{continue;};
            let entry=self.constant_from_unnest(source,cells,backups)?;
            let name=temporary_relation_name(&self.catalog,backups.len(),"from_unnest")?;
            self.catalog.insert(name.clone(),entry);relation.table=name.clone();backups.push((name,None));
        }
        for (_,rhs) in &mut s.set_ops{self.materialize_from_unnest(rhs,cells,backups)?;}
        Ok(())
    }
    fn constant_from_unnest(&mut self,source:sql::UnnestSource,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)->Result<Entry,DatabaseError>{
        let unit=self.build_cte(vec!["_unit".into()],vec![LogicalType::BigInt],vec![vec![Value::Integer(1)]])?;
        let name=temporary_relation_name(&self.catalog,backups.len(),"from_unnest_unit")?;
        self.catalog.insert(name.clone(),unit);backups.push((name.clone(),None));
        let relation=sql::Relation{table:name,alias:"\0.from_unnest_unit".into(),json_source:None,series_source:None,unnest_source:None,ppr_source:None,derived:None};
        self.unnest_input_relation(source,relation,false,cells)
    }
    // A dependent schema-only invocation has no row, but still exposes
    // the argument's declared result type.
    fn unnest_input_relation(&mut self,source:sql::UnnestSource,relation:sql::Relation,allow_empty:bool,cells:&mut usize)->Result<Entry,DatabaseError>{
        let query=Select{main_tables:Vec::new(),ctes:Vec::new(),set_ops:Vec::new(),distinct:None,distinct_args:vec![false],
            items:vec![Item::Expression(source.input.clone())],relations:vec![relation],
            equalities:Vec::new(),range_comparisons:Vec::new(),join_expressions:Vec::new(),join_predicates:Vec::new(),asof:false,positional:false,using_join:None,using_columns:Vec::new(),joins:Vec::new(),filter:None,groups:Vec::new(),grouping_sets:None,having:None,qualify:None,aliases:vec![Some("_input".into())],order:Vec::new(),limit:None,offset:0};
        let (types,result)=self.select_typed(query)?;
        let ResultSet::Rows{mut rows,..}=result else{return Err(error("UNNEST input must return rows"));};
        if rows.len()>1||types.len()!=1{return Err(error("UNNEST argument must be a scalar coordinate"));}
        let ty=types[0];
        let (child,child_ty,names,types)=from_unnest_schema(ty,matches!(&source.input,sql::Scalar::Literal(None)),&source)?;
        let Some(mut row)=rows.pop()else{
            if !allow_empty{return Err(error("missing UNNEST argument"));}
            charge(cells,1,wide::width(&types))?;
            return self.build_cte(names,types,Vec::new());
        };
        if row.len()!=1{return Err(error("UNNEST argument width mismatch"));}
        let value=row.pop().ok_or_else(||error("missing UNNEST argument"))?;
        let nested=super::typed_arithmetic::unnest_input_value(ty,&value)?;
        let mut dictionary=super::Dictionary::default();
        let rows=from_unnest_rows(nested,&child,child_ty,source.ordinality,&mut dictionary,&mut 0,&mut 0,self.limits.max_table_rows)?;
        charge(cells,rows.len().max(1),wide::width(&types))?;
        self.build_cte(names,types,rows)
    }
    fn correlated_from_unnest(&mut self,s:&mut Select,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        let source=s.relations[1].unnest_source.take().ok_or_else(||error("missing UNNEST source"))?;
        let left_alias=s.relations[0].alias.clone();
        if left_alias==s.relations[1].alias{return Err(error("duplicate relation alias"));}
        let sql::Scalar::Column(column)=&source.input else{return Err(error("correlated FROM UNNEST currently requires a preceding column"));};
        if column.qualifier.as_ref().is_some_and(|q|q!=&left_alias){return Err(error("invalid UNNEST correlation qualifier"));}
        let left=self.catalog.get(&s.relations[0].table).ok_or_else(||error("unknown UNNEST preceding table"))?;
        let col=left.names.iter().position(|n|n==&column.column).ok_or_else(||error("unknown UNNEST input column"))?;
        let ty=left.types[col];let lane=wide::start(&left.types,col);
        let (child,child_ty,right_names,mut right_types)=from_unnest_schema(ty,false,&source)?;
        let left_width=left.table.column_count();
        if left_width>=256||wide::width(&right_types)>=256{return Err(error("UNNEST lateral width limit"));}
        right_types.push(LogicalType::BigInt);
        let mut keys=BTreeMap::<i64,i64>::new();let mut blocks=Vec::new();let mut right_rows=Vec::new();
        let mut dictionary=super::Dictionary::default();let mut work=0usize;let mut bytes=0usize;
        charge(cells,left.rows.max(1),left_width+1)?;
        for b in 0..left.table.block_count(){
            let block=left.table.block_at(b)?;
            let mut correlation=Vec::with_capacity(block.row_count());
            for row in 0..block.row_count(){
                let Some(key)=block.column(lane).and_then(|c|c.get(row))else{correlation.push(None);continue;};
                if let Some(&id)=keys.get(&key){correlation.push(Some(id));continue;}
                if keys.len()>=crate::text::MAX_ENTRIES{return Err(error("UNNEST distinct input limit"));}
                let bytes_in=left.dictionary.get_blob(key).ok_or_else(||error("invalid UNNEST dictionary coordinate"))?;
                bytes=bytes.checked_add(bytes_in.len()).ok_or_else(||error("UNNEST input byte overflow"))?;
                if bytes>crate::text::MAX_BYTES{return Err(error("UNNEST input byte limit"));}
                let value=if ty.is_nested(){crate::nested::catalog_schema(ty).and_then(|t|t.decode_value(bytes_in)).map_err(|_|error("invalid UNNEST payload"))?}
                    else{crate::list::nested_sequence_value(ty,bytes_in).map_err(DatabaseError::Sql)?};
                let remaining=self.limits.max_table_rows.saturating_sub(right_rows.len());
                let expanded=from_unnest_rows(value,&child,child_ty,source.ordinality,&mut dictionary,&mut work,&mut bytes,remaining)?;
                charge(cells,expanded.len(),wide::width(&right_types))?;
                let id=i64::try_from(keys.len()).map_err(|_|error("UNNEST correlation overflow"))?;
                for mut row in expanded{row.push(Value::Integer(i128::from(id)));right_rows.push(row);}
                keys.insert(key,id);correlation.push(Some(id));
            }
            let mut columns=(0..left_width).map(|i|block.column(i).expect("bound column").clone()).collect::<Vec<_>>();
            columns.push(crate::representation::choose(correlation));
            blocks.push(PredicateBlock::from_columns(block.row_count(),columns,cache_limit()).map_err(QueryError::from)?);
        }
        let visible_left=left.names.clone();
        let mut names=visible_left.clone();names.push("\0.json_correlation".into());
        let mut types=left.types.clone();types.push(LogicalType::BigInt);
        let left_entry=Entry{names,types,table:crate::query::Table::new(left_width+1,blocks)?,rows:left.rows,dictionary:left.dictionary.clone(),
            defaults:vec![None;left_width+1],not_null:vec![false;left.types.len()+1],checks:Vec::new(),keys:Vec::new(),foreign:Vec::new()};
        let mut names=right_names.clone();
        let mut suffix=0usize;
        let hidden=loop{let name=format!("_rd_correlation_{suffix}");if !names.contains(&name){break name;}suffix+=1;};
        names.push(hidden);
        let mut right_entry=self.build_cte(names,right_types,right_rows)?;
        *right_entry.names.last_mut().ok_or_else(||error("missing correlation lane"))?="\0.json_correlation".into();
        self.install_correlated_sources(s,left_entry,right_entry,visible_left,right_names,cells,backups)
    }
}
#[cfg(test)]
mod from_unnest_tests{
    use super::*;
    #[test]
    fn standalone_ordinality_and_ctas(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x,n FROM unnest([7,NULL,9]) WITH ORDINALITY AS u(x,n) ORDER BY n").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(7),Value::Integer(1)],vec![Value::Null,Value::Integer(2)],vec![Value::Integer(9),Value::Integer(3)]]);
        db.execute("CREATE TABLE out AS SELECT * FROM unnest(CAST(NULL AS BIGINT[])) WITH ORDINALITY").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt,LogicalType::BigInt][..]));
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn correlated_duplicates_empty_and_null(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,a BIGINT[])").unwrap();
        db.execute("INSERT INTO t VALUES (1,[5,NULL]),(2,[5,NULL]),(3,[]),(4,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT t.id,u.x,u.n FROM t LEFT JOIN LATERAL unnest(t.a) WITH ORDINALITY AS u(x,n) ON TRUE ORDER BY t.id,u.n").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(5),Value::Integer(1)],vec![Value::Integer(1),Value::Null,Value::Integer(2)],vec![Value::Integer(2),Value::Integer(5),Value::Integer(1)],vec![Value::Integer(2),Value::Null,Value::Integer(2)],vec![Value::Integer(3),Value::Null,Value::Null],vec![Value::Integer(4),Value::Null,Value::Null]]);
        let ResultSet::Rows{columns,..}=db.execute("SELECT * FROM t,unnest(t.a) AS u(x)").unwrap()else{panic!("rows")};
        assert_eq!(columns,vec!["id","a","x"]);
        assert_eq!(db.catalog.len(),1);
    }
}


/// Build a quotient relation of numeric sequences. Each distinct
/// (start, stop, step) is represented by affine blocks with a constant
/// correlation lane. No dense right-hand sequence vector is allocated.
impl Database{
    fn correlated_series(&mut self,s:&mut Select,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        use crate::predicate::Column;
        if !matches!(s.joins[0],sql::JoinType::Inner|sql::JoinType::Left){return Err(error("unsupported correlated series join"));}
        let source=s.relations[1].series_source.take().ok_or_else(||error("missing correlated series"))?;
        if source.temporal.is_some(){return Err(error("correlated temporal series is not supported"));}
        let alias=s.relations[0].alias.clone();
        if alias==s.relations[1].alias{return Err(error("duplicate relation alias"));}
        let left=self.catalog.get(&s.relations[0].table).ok_or_else(||error("unknown preceding series relation"))?;
        let left_width=left.table.column_count();
        if left_width>=256{return Err(error("series correlation width limit"));}
        if source.args.len()!=source.input_columns.len()||!(1..=3).contains(&source.args.len()){return Err(error("invalid series arguments"));}
        let bindings=source.input_columns.iter().map(|name|{
            let Some(name)=name else{return Ok(None);};
            if name.qualifier.as_ref().is_some_and(|q|q!=&alias){return Err(error("invalid series correlation qualifier"));}
            let col=left.names.iter().position(|n|n==&name.column).ok_or_else(||error("unknown series argument column"))?;
            let ty=left.types[col];
            if !matches!(ty,LogicalType::TinyInt|LogicalType::SmallInt|LogicalType::Integer|LogicalType::BigInt|LogicalType::UTinyInt|LogicalType::USmallInt|LogicalType::UInteger|LogicalType::UBigInt){return Err(error("series argument requires integer type"));}
            Ok(Some((wide::start(&left.types,col),ty)))
        }).collect::<Result<Vec<_>,DatabaseError>>()?;
        let mut right_names=vec![if source.inclusive{"generate_series".to_owned()}else{"range".to_owned()}];
        if source.ordinality{right_names.push("ordinality".into());}
        if let Some(names)=&source.columns{
            if names.len()>right_names.len(){return Err(error("series alias width mismatch"));}
            for (dst,name) in right_names.iter_mut().zip(names){*dst=name.clone();}
        }
        if right_names.iter().collect::<BTreeSet<_>>().len()!=right_names.len(){return Err(error("duplicate series column name"));}
        let right_width=right_names.len()+1;
        let mut keys=BTreeMap::<(i64,i64,i64),i64>::new();
        let mut left_blocks=Vec::new();let mut right_blocks=Vec::new();let mut right_rows=0usize;
        charge(cells,left.rows.max(1),left_width+1)?;
        for b in 0..left.table.block_count(){
            let block=left.table.block_at(b)?;
            let mut correlation=Vec::with_capacity(block.row_count());
            for row in 0..block.row_count(){
                let mut values=[Some(0),None,Some(1)];
                let offset=if source.args.len()==1{1}else{0};
                for (i,(constant,binding)) in source.args.iter().zip(&bindings).enumerate(){
                    values[i+offset]=if let Some((lane,ty))=binding{
                        block.column(*lane).and_then(|c|c.get(row)).map(|v|i64::try_from(ty.decode(v)).map_err(|_|error("series argument BIGINT overflow"))).transpose()?
                    }else{*constant};
                }
                let [Some(a),Some(z),Some(step)]=values else{correlation.push(None);continue;};
                let key=(a,z,step);
                if let Some(&id)=keys.get(&key){correlation.push(Some(id));continue;}
                if keys.len()>=crate::text::MAX_ENTRIES{return Err(error("series distinct argument limit"));}
                let count=series_count(a,z,step,source.inclusive)?;
                if count>self.limits.max_table_rows.saturating_sub(right_rows) as u128{return Err(error("correlated series row limit"));}
                let count=usize::try_from(count).map_err(|_|error("series cardinality overflow"))?;
                let id=i64::try_from(keys.len()).map_err(|_|error("series correlation overflow"))?;
                let mut pos=0usize;
                while pos<count{
                    let len=(count-pos).min(BLOCK_ROWS);
                    let base=i64::try_from(i128::from(a)+i128::from(step)*(pos as i128)).map_err(|_|error("series endpoint overflow"))?;
                    let mut columns=vec![Column::affine(base,step,len).map_err(QueryError::from)?];
                    if source.ordinality{
                        let ordinal=i64::try_from(pos+1).map_err(|_|error("series ordinality overflow"))?;
                        columns.push(Column::affine(ordinal,1,len).map_err(QueryError::from)?);
                    }
                    columns.push(Column::constant(Some(id),len));
                    charge(cells,1,right_width)?;
                    right_blocks.push(PredicateBlock::from_columns(len,columns,cache_limit()).map_err(QueryError::from)?);
                    pos+=len;
                }
                right_rows+=count;keys.insert(key,id);correlation.push(Some(id));
            }
            let mut columns=(0..left_width).map(|i|block.column(i).expect("bound column").clone()).collect::<Vec<_>>();
            columns.push(crate::representation::choose(correlation));
            left_blocks.push(PredicateBlock::from_columns(block.row_count(),columns,cache_limit()).map_err(QueryError::from)?);
        }
        let visible_left=left.names.clone();
        let mut names=visible_left.clone();names.push("\0.json_correlation".into());
        let mut types=left.types.clone();types.push(LogicalType::BigInt);
        let left_entry=Entry{names,types,table:crate::query::Table::new(left_width+1,left_blocks)?,rows:left.rows,dictionary:left.dictionary.clone(),
            defaults:vec![None;left_width+1],not_null:vec![false;left.types.len()+1],checks:Vec::new(),keys:Vec::new(),foreign:Vec::new()};
        let mut names=right_names.clone();names.push("\0.json_correlation".into());
        let right_entry=Entry{names,types:vec![LogicalType::BigInt;right_width],table:crate::query::Table::new(right_width,right_blocks)?,rows:right_rows,
            dictionary:super::Dictionary::default(),defaults:vec![None;right_width],not_null:vec![true;right_width],checks:Vec::new(),keys:Vec::new(),foreign:Vec::new()};
        self.install_correlated_sources(s,left_entry,right_entry,visible_left,right_names,cells,backups)
    }
}
#[cfg(test)]
mod correlated_series_tests{
    use super::*;
    #[test]
    fn correlated_series_duplicates_direction_and_null_extension(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,a BIGINT,z BIGINT,d BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,0,5,2),(2,0,5,2),(3,5,0,-2),(4,5,0,1),(5,NULL,5,1)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT t.id,r.x,r.n FROM t LEFT JOIN LATERAL range(t.a,t.z,t.d) WITH ORDINALITY AS r(x,n) ON TRUE ORDER BY t.id,r.n").unwrap()else{panic!("rows")};
        let row=|id,x,n|vec![Value::Integer(id),Value::Integer(x),Value::Integer(n)];
        assert_eq!(rows,vec![row(1,0,1),row(1,2,2),row(1,4,3),row(2,0,1),row(2,2,2),row(2,4,3),row(3,5,1),row(3,3,2),row(3,1,3),vec![Value::Integer(4),Value::Null,Value::Null],vec![Value::Integer(5),Value::Null,Value::Null]]);
        assert!(db.execute("SELECT * FROM t,range(0,t.z,0) AS r").is_err());
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn series_quotient_keeps_native_affine_blocks(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(n BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (100000),(100000),(100000),(0),(NULL)").unwrap();
        let s=match crate::sql::parse("SELECT COUNT(*) FROM t,range(t.n) AS r").unwrap(){Statement::Select(s)=>s,_=>panic!("SELECT")};
        db.with_ctes(s,|db,s|{
            let right=&db.catalog[&s.relations[1].table];
            assert_eq!(right.rows,100000);
            let block=right.table.block_at(0).unwrap();
            assert_eq!(block.column(0).unwrap().affine_parameters(),Some((0,1)));
            assert_eq!(block.column(1).unwrap().get(0),Some(0));
            Ok(())
        }).unwrap();
        assert_eq!(db.catalog.len(),1);
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM t,range(t.n) AS r").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Count(300000)]]);
    }
}


/// Sufficient statistics for one exact arithmetic progression. The
/// division precedes multiplication, including negative endpoint sums.
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
struct ClosedSeriesStats{count:u128,sum:i128,min:i128,max:i128}
impl ClosedSeriesStats{
    fn new(start:i64,step:i64,count:u128)->Option<Self>{
        if count==0{return None;}
        let n=i128::try_from(count).ok()?;
        let first=i128::from(start);
        let last=first.checked_add(i128::from(step).checked_mul(n-1)?)?;
        i64::try_from(last).ok()?;
        let pair=first.checked_add(last)?;
        let sum=if n%2==0{(n/2).checked_mul(pair)?}else{
            if pair%2!=0{return None;}(pair/2).checked_mul(n)?
        };
        Some(Self{count,sum,min:first.min(last),max:first.max(last)})
    }
}
#[derive(Clone,Copy)]
enum SeriesOutput{Basic(Agg,Option<usize>),Stat(crate::statistics::Statistic,usize,usize)}
#[derive(Default)]
struct ClosedSeriesTotal{count:u128,sum:i128,min:Option<i128>,max:Option<i128>,absolute_bound:u128}
impl ClosedSeriesTotal{
    /// Conservative certificate: even a differently ordered dense
    /// accumulation cannot overflow i128. Decline the shortcut on
    /// certificate failure instead of changing overflow semantics.
    fn add(&mut self,s:ClosedSeriesStats,multiplicity:u128)->Option<()>{
        let n=s.count.checked_mul(multiplicity)?;
        let bound=s.min.unsigned_abs().max(s.max.unsigned_abs()).checked_mul(n)?;
        self.absolute_bound=self.absolute_bound.checked_add(bound)?;
        if self.absolute_bound>i128::MAX as u128{return None;}
        self.count=self.count.checked_add(n)?;
        self.sum=self.sum.checked_add(s.sum.checked_mul(i128::try_from(multiplicity).ok()?)?)?;
        self.min=Some(self.min.map_or(s.min,|v|v.min(s.min)));
        self.max=Some(self.max.map_or(s.max,|v|v.max(s.max)));
        Some(())
    }
    fn value(&self,kind:Agg)->Option<Value>{
        Some(match kind{
            Agg::Count=>Value::Count(self.count),
            Agg::Sum=>if self.count==0{Value::Null}else{Value::Integer(self.sum)},
            Agg::Min=>self.min.map_or(Value::Null,Value::Integer),
            Agg::Max=>self.max.map_or(Value::Null,Value::Integer),
            Agg::Avg=>if self.count==0{Value::Null}else{Value::float(crate::numeric::wide_count_mean(self.sum,self.count)?)},
        })
    }
}
impl Database{
    /// Narrow, optional source-level contraction. Ineligible queries
    /// fall through to the existing typed/factorized executor. In
    /// particular, do not move WHERE, DISTINCT or GROUP BY across
    /// expansion. No right-hand table or sequence block is constructed.
    pub(super) fn try_closed_series_aggregate(&self,s:&Select)->Result<Option<ResultSet>,DatabaseError>{
        if !s.ctes.is_empty()||!s.set_ops.is_empty()||s.distinct.is_some()||
            s.distinct_args.iter().any(|&v|v)||!s.groups.is_empty()||s.filter.is_some()||
            !s.order.is_empty()||!s.equalities.is_empty()||s.items.is_empty()||
            s.items.len()!=s.aliases.len()||self.limits.max_groups==0||self.limits.max_factor_rows==0{
            return Ok(None);
        }
        let correlated=match s.relations.len(){1 if s.joins.is_empty()=>false,2 if s.joins.len()==1&&matches!(s.joins[0],sql::JoinType::Inner|sql::JoinType::Left)=>true,_=>return Ok(None)};
        let right=&s.relations[usize::from(correlated)];
        let Some(source)=right.series_source.as_ref()else{return Ok(None);};
        if source.temporal.is_some(){return Ok(None);}
        let left=if correlated{
            let relation=&s.relations[0];
            if relation.series_source.is_some()||relation.json_source.is_some()||relation.unnest_source.is_some()||relation.ppr_source.is_some()||relation.alias==right.alias{return Ok(None);}
            let Some(entry)=self.catalog.get(&relation.table)else{return Ok(None);};
            // Existing join executor rejects various wide/nested domains.
            // Admit only ordinary signed BIGINT-family columns here.
            if entry.types.iter().any(|t|!matches!(t,LogicalType::TinyInt|LogicalType::SmallInt|LogicalType::Integer|LogicalType::BigInt)){return Ok(None);}
            if entry.table.column_count()>=256{return Ok(None);}
            Some((relation,entry))
        }else{None};
        let mut names=vec![if source.inclusive{"generate_series".to_owned()}else{"range".to_owned()}];
        if source.ordinality{names.push("ordinality".into());}
        if let Some(aliases)=&source.columns{
            if aliases.len()>names.len(){return Ok(None);}
            for (dst,name) in names.iter_mut().zip(aliases){*dst=name.clone();}
        }
        if names.iter().collect::<BTreeSet<_>>().len()!=names.len(){return Ok(None);}
        let mut outputs=Vec::new();let mut headings=Vec::new();
        let bind_column=|name:&sql::Name|->Option<usize>{
            if name.qualifier.as_ref().is_some_and(|q|q!=&right.alias){return None;}
            if name.qualifier.is_none()&&left.is_some_and(|(_,e)|e.names.contains(&name.column)){return None;}
            names.iter().position(|v|v==&name.column)
        };
        for (item,alias) in s.items.iter().zip(&s.aliases){
            if let Item::Expression(sql::Scalar::ListCall(crate::list::Function::Statistical(stat),args))=item{
                if args.len()!=stat.arity(){return Ok(None);}
                let sql::Scalar::Column(y)=&args[0]else{return Ok(None);};
                let Some(y)=bind_column(y)else{return Ok(None);};
                let x=if stat.arity()==2{
                    let sql::Scalar::Column(x)=&args[1]else{return Ok(None);};
                    let Some(x)=bind_column(x)else{return Ok(None);};x
                }else{y};
                outputs.push(SeriesOutput::Stat(*stat,y,x));
                headings.push(alias.clone().unwrap_or_else(||format!("{}({})",stat.name(),args.iter().map(sql::Scalar::label).collect::<Vec<_>>().join(","))));
                continue;
            }
            let Item::Aggregate(kind,name)=item else{return Ok(None);};
            let index=if let Some(name)=name{
                let Some(i)=bind_column(name)else{return Ok(None);};Some(i)
            }else if *kind==Agg::Count{None}else{return Ok(None);};
            outputs.push(SeriesOutput::Basic(*kind,index));
            let label=match kind{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Avg=>"avg",Agg::Min=>"min",Agg::Max=>"max"};
            headings.push(alias.clone().unwrap_or_else(||format!("{label}({})",name.as_ref().map_or("*",|n|n.column.as_str()))));
        }
        // Count input multiplicities by normalized numeric argument
        // triples. Uniform blocks contribute in one step.
        let mut multiplicities=BTreeMap::<Option<(i64,i64,i64)>,u128>::new();
        if let Some((relation,entry))=left{
            if source.args.len()!=source.input_columns.len()||!(1..=3).contains(&source.args.len()){return Ok(None);}
            let mut bindings=Vec::new();
            for name in &source.input_columns{
                let Some(name)=name else{bindings.push(None);continue;};
                if name.qualifier.as_ref().is_some_and(|q|q!=&relation.alias){return Ok(None);}
                let Some(col)=entry.names.iter().position(|n|n==&name.column)else{return Ok(None);};
                bindings.push(Some(wide::start(&entry.types,col)));
            }
            for b in 0..entry.table.block_count(){
                let block=entry.table.block_at(b)?;
                let len=block.row_count();
                if len==0{continue;}
                let uniform=bindings.iter().flatten().all(|&lane|{
                    let c=block.column(lane).expect("bound series lane");
                    match c.range(){None=>true,Some((a,b))=>a==b&&c.validity_words().is_none()}
                });
                for row in 0..if uniform{1}else{len}{
                    let mut values=[Some(0),None,Some(1)];
                    let offset=if source.args.len()==1{1}else{0};
                    for (i,(constant,lane)) in source.args.iter().zip(&bindings).enumerate(){
                        values[i+offset]=if let Some(lane)=lane{block.column(*lane).and_then(|c|c.get(row))}else{*constant};
                    }
                    let key=match values{[Some(a),Some(z),Some(d)]=>Some((a,z,d)),_=>None};
                    if !multiplicities.contains_key(&key)&&multiplicities.len()>=self.limits.max_factor_rows.min(crate::text::MAX_ENTRIES){return Ok(None);}
                    let m=multiplicities.entry(key).or_default();
                    *m=m.checked_add(if uniform{len as u128}else{1}).ok_or(QueryError::Overflow)?;
                }
            }
        }else{
            let parameters=series_parameters(source)?;
            multiplicities.insert(parameters,1);
        }
        let preserve_left=correlated&&s.joins[0]==sql::JoinType::Left;
        let mut star=0u128;let mut distinct_rows=0u128;
        let mut values=ClosedSeriesTotal::default();let mut ordinals=ClosedSeriesTotal::default();
        let mut pairs=[[crate::statistics::PairMoments::default();2];2];
        let mut needed=[[false;2];2];
        for output in &outputs{if let SeriesOutput::Stat(_,y,x)=*output{needed[y][x]=true;}}
        for (key,m) in multiplicities{
            let n=if let Some((a,z,d))=key{series_count(a,z,d,source.inclusive)?}else{0};
            distinct_rows=distinct_rows.checked_add(n).ok_or(QueryError::Overflow)?;
            // Retain the existing logical right-relation cap.
            if distinct_rows>self.limits.max_table_rows as u128{return Ok(None);}
            if n==0{
                if preserve_left{star=star.checked_add(m).ok_or(QueryError::Overflow)?;}
                continue;
            }
            star=star.checked_add(n.checked_mul(m).ok_or(QueryError::Overflow)?).ok_or(QueryError::Overflow)?;
            let Some((a,_,d))=key else{return Ok(None);};
            let Some(stats)=ClosedSeriesStats::new(a,d,n)else{return Ok(None);};
            if values.add(stats,m).is_none(){return Ok(None);}
            let starts=[a,1];let steps=[d,1];
            for y in 0..2{for x in 0..2{if needed[y][x]&&pairs[y][x].add_affine(starts[x],steps[x],starts[y],steps[y],n,m).is_none(){return Ok(None);}}}
            if source.ordinality{
                let Some(stats)=ClosedSeriesStats::new(1,1,n)else{return Ok(None);};
                if ordinals.add(stats,m).is_none(){return Ok(None);}
            }
        }
        let mut row=Vec::with_capacity(outputs.len());
        for output in outputs{
            let v=match output{
                SeriesOutput::Basic(kind,index)=>match index{
                    None=>Some(Value::Count(star)),Some(0)=>values.value(kind),Some(1)=>ordinals.value(kind),_=>return Ok(None),
                },
                SeriesOutput::Stat(kind,y,x)=>{
                    let p=&pairs[y][x];
                    Some(if kind==crate::statistics::Statistic::Count{Value::Count(p.count)}else{p.value(kind).map_or(Value::Null,Value::float)})
                }
            };
            let Some(v)=v else{return Ok(None);};row.push(v);
        }
        super::finish_rows(vec![row],headings,&[],s.offset,s.limit,self.limits.max_result_rows).map(Some)
    }
}
#[cfg(test)]
mod closed_series_aggregate_tests{
    use super::*;
    #[test]
    fn exact_progression_statistics(){
        for a in -12i64..=12{
            for d in -5i64..=5{
                if d==0{continue;}
                for n in 1u128..=20{
                    let stats=ClosedSeriesStats::new(a,d,n).unwrap();
                    let v=(0..n).map(|i|i128::from(a)+i128::from(d)*i as i128).collect::<Vec<_>>();
                    assert_eq!(stats.sum,v.iter().sum::<i128>());
                    assert_eq!(stats.min,*v.iter().min().unwrap());
                    assert_eq!(stats.max,*v.iter().max().unwrap());
                }
            }
        }
        assert_eq!(ClosedSeriesStats::new(i64::MIN,1,1u128<<64).unwrap().sum,i128::from(i64::MIN));
        assert!(ClosedSeriesStats::new(i64::MAX,1,2).is_none());
    }
    #[test]
    fn source_contraction_matches_existing_execution(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT,a BIGINT,z BIGINT,d BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,0,5,2),(2,0,5,2),(3,5,0,-2),(4,5,0,1),(5,NULL,5,1)").unwrap();
        for sql in [
            "SELECT count(*),count(r.x),sum(r.x),avg(r.x),min(r.x),max(r.x),sum(r.n) FROM t LEFT JOIN LATERAL range(t.a,t.z,t.d) WITH ORDINALITY AS r(x,n) ON TRUE",
            "SELECT count(*),count(r.x),sum(r.x),avg(r.x),min(r.x),max(r.x) FROM t,generate_series(t.a,t.z,t.d) AS r(x)",
            "SELECT count(*),sum(x),avg(x),min(x),max(x),sum(n) FROM range(-7,8,2) WITH ORDINALITY AS r(x,n)",
            "SELECT count(*),count(x),sum(x),avg(x),min(x),max(x) FROM range(0) AS r(x)",
        ]{
            let Statement::Select(s)=crate::sql::parse(sql).unwrap()else{panic!("select")};
            let ResultSet::Rows{columns:a,rows:x}=db.try_closed_series_aggregate(&s).unwrap().expect("closed route")else{panic!("rows")};
            let ResultSet::Rows{columns:b,rows:y}=db.with_ctes(s,|db,q|db.select(q)).unwrap()else{panic!("rows")};
            assert_eq!(a,b,"{sql}");assert_eq!(x,y,"{sql}");
        }
        let Statement::Select(s)=crate::sql::parse("SELECT sum(x) FROM range(10) AS r(x) WHERE x>2").unwrap()else{panic!("select")};
        assert!(db.try_closed_series_aggregate(&s).unwrap().is_none());
        assert_eq!(db.catalog.len(),1);
    }
}

#[cfg(test)]
mod closed_series_statistical_tests{
    use super::*;
    #[test]
    fn sql_statistics_and_null_extension(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT var_pop(x),var_samp(x),covar_pop(x,n),corr(x,n),regr_slope(x,n),regr_intercept(x,n),regr_count(x,n) FROM range(10,18,2) WITH ORDINALITY AS r(x,n)").unwrap()else{panic!("rows")};
        let row=&rows[0];
        for (i,want) in [(0,5.0),(1,20.0/3.0),(2,2.5),(3,1.0),(4,2.0),(5,8.0)]{
            assert!((row[i].as_float().unwrap()-want).abs()<1e-12);
        }
        assert_eq!(row[6],Value::Count(4));
        db.execute("CREATE TABLE t(n BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (4),(4),(0),(NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT count(*),regr_count(r.x,r.n),var_pop(r.x) FROM t LEFT JOIN LATERAL range(t.n) WITH ORDINALITY AS r(x,n) ON TRUE").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Count(10),Value::Count(8),Value::float(1.25)]]);
    }
}


pub(super) fn has_ppr_sources(s:&Select)->bool{
    s.relations.iter().any(|r|r.ppr_source.is_some())||s.set_ops.iter().any(|(_,rhs)|has_ppr_sources(rhs))
}
impl Database{
    fn materialize_ppr_sources(&mut self,s:&mut Select,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>,work:&mut usize)->Result<(),DatabaseError>{
        for relation in &mut s.relations{
            let Some(source)=relation.ppr_source.take()else{continue;};
            let entry=self.ppr_relation(source,cells,work)?;
            let name=temporary_relation_name(&self.catalog,backups.len(),"ppr")?;
            self.catalog.insert(name.clone(),entry);relation.table=name.clone();backups.push((name,None));
        }
        for (_,rhs) in &mut s.set_ops{self.materialize_ppr_sources(rhs,cells,backups,work)?;}
        Ok(())
    }
    fn ppr_relation(&self,source:sql::PprSource,cells:&mut usize,work:&mut usize)->Result<Entry,DatabaseError>{
        let g=self.load_weighted_graph(&source.nodes,&source.node_id,&source.edges,&source.source,&source.target,source.edge_weight.as_deref())?;
        let seeds=self.load_pagerank_seeds(&source.seeds,&source.seed_id,source.seed_weight.as_deref())?;
        // Reserve the graph setup and seed visits in the statement-local
        // work allowance before running the native iteration.
        let setup=g.node_count().checked_add(g.edge_count()).and_then(|n|n.checked_add(seeds.len())).ok_or(QueryError::Overflow)?;
        *work=work.checked_sub(setup).ok_or(QueryError::InputFactorLimit)?;
        let mut options=source.options;
        options.max_work=options.max_work.min(*work);
        if options.max_work==0{return Err(QueryError::InputFactorLimit.into());}
        let result=g.personalized_pagerank(&seeds,options).map_err(|e|error(format!("PPR: {e:?}")))?;
        let used=result.work_units;
        *work=work.checked_sub(used).ok_or(QueryError::InputFactorLimit)?;
        let n=source.top_k.min(g.node_count());
        if n>self.limits.max_table_rows{return Err(QueryError::JoinOutputLimit.into());}
        charge(cells,n.max(1),8)?;
        let rows=result.ranked(n).into_iter().enumerate().map(|(i,r)|vec![
            Value::Integer(r.node as i128),Value::float(r.score),Value::Integer(i as i128+1),
            Value::Boolean(result.converged),Value::Integer(result.iterations as i128),
            Value::float(result.l1_step),Value::float(result.estimated_l1_error),Value::float(result.probability_mass),
        ]).collect();
        let names=["node_id","score","rank","converged","iterations","l1_step","estimated_l1_error","probability_mass"].into_iter().map(str::to_owned).collect();
        let types=vec![LogicalType::BigInt,LogicalType::Double,LogicalType::BigInt,LogicalType::Boolean,
            LogicalType::BigInt,LogicalType::Double,LogicalType::Double,LogicalType::Double];
        self.build_cte(names,types,rows)
    }
}
#[cfg(test)]
mod ppr_sql_tests{
    use super::*;
    const SOURCE:&str="personalized_pagerank('nodes','id','edges','src','dst',NULL,'seeds','id','w',2)";
    fn setup()->Database{
        let mut db=Database::default();
        for sql in [
            "CREATE TABLE nodes(id BIGINT)",
            "CREATE TABLE edges(src BIGINT,dst BIGINT)",
            "CREATE TABLE seeds(id BIGINT,w DOUBLE)",
            "INSERT INTO nodes VALUES (1),(2),(3)",
            "INSERT INTO edges VALUES (1,2),(2,1)",
            "INSERT INTO seeds VALUES (1,1.0)",
        ]{db.execute(sql).unwrap();}
        db
    }
    #[test]
    fn ranking_filter_and_ctas(){
        let mut db=setup();
        let ResultSet::Rows{rows,..}=db.execute(&format!("SELECT node_id,score,rank,converged FROM {SOURCE} ORDER BY rank")).unwrap()else{panic!("rows")};
        assert_eq!(rows.len(),2);assert_eq!(rows[0][0],Value::Integer(1));
        assert_eq!(rows[0][2],Value::Integer(1));assert_eq!(rows[0][3],Value::Boolean(true));
        assert!((rows[0][1].as_float().unwrap()-1.0/1.85).abs()<1e-9);
        db.execute(&format!("CREATE TABLE ranks AS SELECT node_id,score FROM {SOURCE} WHERE rank=1")).unwrap();
        assert_eq!(db.column_types("ranks"),Some(&[LogicalType::BigInt,LogicalType::Double][..]));
        assert_eq!(db.catalog.len(),4);
    }
    #[test]
    fn iteration_status_and_error_cleanup(){
        let mut db=setup();
        let ResultSet::Rows{rows,..}=db.execute("SELECT converged,iterations FROM personalized_pagerank('nodes','id','edges','src','dst',NULL,'seeds','id','w',1,0.85,1e-10,1)").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Boolean(false),Value::Integer(1)]]);
        assert!(db.execute("SELECT * FROM personalized_pagerank('nodes','id','edges','src','dst',NULL,'seeds','id','w',1,1.0)").is_err());
        assert!(db.execute(&format!("SELECT missing_column FROM {SOURCE}")).is_err());
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn rank_document_join_preserves_score(){
        let mut db=setup();
        db.execute("CREATE TABLE documents(id BIGINT,body VARCHAR)").unwrap();
        db.execute("INSERT INTO documents VALUES (1,'first'),(2,'second'),(3,'isolated')").unwrap();
        let ResultSet::Rows{rows,..}=db.execute(&format!("SELECT d.body,p.score,p.rank FROM {SOURCE} AS p JOIN documents AS d ON p.node_id=d.id ORDER BY p.rank")).unwrap()else{panic!("rows")};
        assert_eq!(rows.len(),2);
        assert_eq!(rows[0][0],Value::Text("first".into()));assert_eq!(rows[0][2],Value::Integer(1));
        assert_eq!(rows[1][0],Value::Text("second".into()));
        assert!((rows[0][1].as_float().unwrap()-1.0/1.85).abs()<1e-9);
        assert_eq!(db.catalog.len(),4);
        assert!(db.execute(&format!("SELECT p.node_id FROM {SOURCE} AS p JOIN seeds AS s ON p.score=s.w")).is_err());
    }
    #[test]
    fn statement_cte_seed_scope(){
        let mut db=setup();
        let ResultSet::Rows{rows,..}=db.execute("WITH local_seeds AS (SELECT id FROM nodes WHERE id=3) SELECT node_id,score FROM personalized_pagerank('nodes','id','edges','src','dst',NULL,'local_seeds','id',NULL,1)").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(3),Value::float(1.0)]]);
        assert_eq!(db.catalog.len(),3);
    }
}


// Subquery resolution is statement-local and never writes catalog
// values. Each admitted syntactic occurrence is evaluated once, before
// binding the outer expression. Correlation is deliberately rejected
// by the independent inner query binder, not approximated.
const MAX_SUBQUERY_DEPTH:usize=8;
const MAX_SUBQUERIES:usize=32;
const MAX_QUANTIFIED_DISTINCT:usize=256;
thread_local!{
    static SUBQUERY_DEPTH:std::cell::Cell<usize>=const{std::cell::Cell::new(0)};
}
struct SubqueryDepth;
impl SubqueryDepth{
    fn enter()->Result<Self,DatabaseError>{
        SUBQUERY_DEPTH.with(|depth|{
            if depth.get()>=MAX_SUBQUERY_DEPTH{return Err(error("subquery nesting limit"));}
            depth.set(depth.get()+1);Ok(Self)
        })
    }
}
impl Drop for SubqueryDepth{
    fn drop(&mut self){SUBQUERY_DEPTH.with(|depth|depth.set(depth.get()-1));}
}
enum CorrelationProjection{
    Scalar,
    Exists{negated:bool},
    Membership{op:crate::predicate::Compare,all:bool,lhs:sql::Name},
}
fn direct_correlation_projection(e:&sql::Scalar)->Option<(&str,CorrelationProjection)>{
    use sql::Scalar as S;
    use crate::blob::Function as F;
    use crate::predicate::Compare;
    match e{
        S::BinaryCall(F::SubqueryScalar,args)=>{
            let [S::TextLiteral(src)]=args.as_slice()else{return None;};
            Some((src,CorrelationProjection::Scalar))
        }
        S::BinaryCall(F::SubqueryExists,args)=>{
            let [S::TextLiteral(src)]=args.as_slice()else{return None;};
            Some((src,CorrelationProjection::Exists{negated:false}))
        }
        S::Not(inner)=>{
            let S::BinaryCall(F::SubqueryExists,args)=inner.as_ref()else{return None;};
            let [S::TextLiteral(src)]=args.as_slice()else{return None;};
            Some((src,CorrelationProjection::Exists{negated:true}))
        }
        S::BinaryCall(F::SubqueryQuantified(op,all),args)=>{
            let [S::Column(lhs),S::TextLiteral(src)]=args.as_slice()else{return None;};
            Some((src,CorrelationProjection::Membership{op:*op,all:*all,lhs:lhs.clone()}))
        }
        _=>None,
    }
}
pub(super) fn has_scalar_projection_subqueries(s:&Select)->bool{
    s.items.iter().any(|i|matches!(i,Item::Expression(e) if direct_correlation_projection(e).is_some()))
}
// Preserve the existing direct SEMI/ANTI route for one conjunctive
// EXISTS. Composite Boolean trees and quantified equality need marks.
pub(super) fn has_mark_filter(s:&Select)->bool{
    use sql::Condition as C;
    use crate::predicate::Compare;
    fn scan(c:&C,complex:bool,count:&mut usize)->bool{
        match c{
            C::SubqueryCompare(..)=>true,
            C::SubqueryExists(_)=>{*count+=1;complex},
            C::And(a,b)=>{
                let x=scan(a,complex,count);let y=scan(b,complex,count);x||y
            }
            C::Or(a,b)=>{
                let x=scan(a,true,count);let y=scan(b,true,count);x||y
            }
            C::Not(a)=>scan(a,complex||!matches!(a.as_ref(),C::SubqueryExists(_)),count),
            _=>false,
        }
    }
    let mut count=0;
    s.filter.as_ref().is_some_and(|p|scan(p,false,&mut count))||count>1
}
fn collect_filter_marks(c:&sql::Condition,items:&mut Vec<Item>){
    use sql::{Condition as C,Scalar as S};
    use crate::blob::Function as F;
    use crate::predicate::Compare;
    match c{
        C::SubqueryExists(src)=>items.push(Item::Expression(S::BinaryCall(F::SubqueryExists,vec![S::TextLiteral(src.clone())]))),
        C::SubqueryCompare(n,op,all,src)=>{
            items.push(Item::Expression(S::BinaryCall(F::SubqueryQuantified(*op,*all),
                vec![S::Column(n.clone()),S::TextLiteral(src.clone())])));
        }
        C::And(a,b)|C::Or(a,b)=>{collect_filter_marks(a,items);collect_filter_marks(b,items);}
        C::Not(a)=>collect_filter_marks(a,items),
        _=>{},
    }
}
fn replace_filter_marks(c:&mut sql::Condition,slots:&mut impl Iterator<Item=Option<sql::Name>>)->Result<(),DatabaseError>{
    use sql::Condition as C;
    use crate::predicate::Compare;
    match c{
        C::SubqueryExists(_)=>{
            if let Some(n)=slots.next().ok_or_else(||error("missing EXISTS mark slot"))?{*c=C::Truth(n);}
        }
        C::SubqueryCompare(..)=>{
            if let Some(n)=slots.next().ok_or_else(||error("missing membership mark slot"))?{*c=C::Truth(n);}
        }
        C::And(a,b)|C::Or(a,b)=>{replace_filter_marks(a,slots)?;replace_filter_marks(b,slots)?;}
        C::Not(a)=>replace_filter_marks(a,slots)?,
        _=>{},
    }
    Ok(())
}
impl Database{
    // Lower supported correlated filter leaves to private Boolean
    // columns, then evaluate the original Boolean tree unchanged.
    // UNKNOWN stays NULL in the typed three-valued predicate engine.
    fn materialize_filter_marks(&mut self,s:&mut Select,cells:&mut usize,
        backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        if !has_mark_filter(s)||s.relations.len()!=1||!s.joins.is_empty()||
            !s.equalities.is_empty()||!s.range_comparisons.is_empty(){return Ok(());}
        let Some(mut predicate)=s.filter.clone()else{return Ok(());};
        let mut items=Vec::new();collect_filter_marks(&predicate,&mut items);
        if items.len()>MAX_SUBQUERIES{return Err(error("filter mark count limit"));}
        if items.is_empty(){return Ok(());}
        let relation=&s.relations[0];
        let original_names=self.catalog.get(&relation.table).ok_or_else(||error("unknown mark source"))?.names.clone();
        let mut probe=s.clone();
        probe.items=items;probe.aliases=vec![None;probe.items.len()];probe.distinct_args=vec![false;probe.items.len()];
        probe.filter=None;probe.groups.clear();probe.having=None;probe.grouping_sets=None;probe.qualify=None;
        probe.distinct=None;probe.order.clear();probe.limit=None;probe.offset=0;probe.set_ops.clear();probe.ctes.clear();
        self.materialize_scalar_correlations(&mut probe,cells,backups)?;
        let mut slots=probe.items.into_iter().map(|item|match item{Item::Column(n)=>Some(n),_=>None});
        replace_filter_marks(&mut predicate,&mut slots)?;
        if slots.next().is_some(){return Err(error("unused filter mark slot"));}
        if probe.relations[0].table==s.relations[0].table{return Ok(());}
        s.relations[0].table=probe.relations[0].table.clone();s.filter=Some(predicate);
        // Keep the original visible schema, including when a later
        // scalar projection builds additional private coordinates.
        let mut items=Vec::new();let mut aliases=Vec::new();let mut distinct=Vec::new();
        for ((item,alias),d) in std::mem::take(&mut s.items).into_iter()
            .zip(std::mem::take(&mut s.aliases)).zip(std::mem::take(&mut s.distinct_args)){
            if matches!(item,Item::Star){
                for column in &original_names{
                    items.push(Item::Column(sql::Name{qualifier:Some(s.relations[0].alias.clone()),column:column.clone()}));
                    aliases.push(None);distinct.push(false);
                }
            }else{items.push(item);aliases.push(alias);distinct.push(d);}
        }
        s.items=items;s.aliases=aliases;s.distinct_args=distinct;
        Ok(())
    }
}
fn membership_mark<T:Eq+std::hash::Hash>(support:Option<&HashSet<T>>,lhs:&T,null:&T,negated:bool)->Value{
    let Some(s)=support.filter(|s|!s.is_empty())else{return Value::Boolean(negated);};
    if lhs==null{return Value::Null;}
    if s.contains(lhs){return Value::Boolean(!negated);}
    if s.contains(null){return Value::Null;}
    Value::Boolean(negated)
}

// Extremal reduction is exact for ordered quantifiers. Equality ALL
// and inequality ANY use at most two distinct non-NULL representatives.
#[derive(Default)]
struct QuantifiedMark{
    has_null:bool,
    low:Option<Value>,
    high:Option<Value>,
}
impl QuantifiedMark{
    fn observe(&mut self,v:Value){
        if v==Value::Null{self.has_null=true;return;}
        if self.low.as_ref().is_none_or(|old|super::relational::compare_join_values(&v,old)==Ordering::Less){self.low=Some(v.clone());}
        if self.high.as_ref().is_none_or(|old|super::relational::compare_join_values(&v,old)==Ordering::Greater){self.high=Some(v);}
    }
    fn evaluate(&self,lhs:&Value,op:crate::predicate::Compare,all:bool)->Value{
        use crate::predicate::Compare::*;
        let Some(lo)=&self.low else{
            return if self.has_null{Value::Null}else{Value::Boolean(all)};
        };
        if *lhs==Value::Null{return Value::Null;}
        let hi=self.high.as_ref().expect("paired extrema");
        let a=super::relational::compare_join_values(lhs,lo);
        let b=super::relational::compare_join_values(lhs,hi);
        let result=match (op,all){
            (Eq,true)=>a==Ordering::Equal&&b==Ordering::Equal,
            (Ne,false)=>a!=Ordering::Equal||b!=Ordering::Equal,
            (Lt,true)=>a==Ordering::Less,
            (Lt,false)=>b==Ordering::Less,
            (Le,true)=>a!=Ordering::Greater,
            (Le,false)=>b!=Ordering::Greater,
            (Gt,true)=>b==Ordering::Greater,
            (Gt,false)=>a==Ordering::Greater,
            (Ge,true)=>b!=Ordering::Less,
            (Ge,false)=>a!=Ordering::Less,
            _=>unreachable!("membership requires exact support"),
        };
        if result!=all||!self.has_null{Value::Boolean(result)}else{Value::Null}
    }
}

// The direct scalar projection is lowered to a hidden value column.
// Only referenced non-NULL equality keys get accumulator state. Outer
// duplicates reuse that state; an empty scalar group is NULL except COUNT.
impl Database{
    fn materialize_scalar_correlations(&mut self,s:&mut Select,cells:&mut usize,
        backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        use sql::{Condition as C,Scalar as S};
        use crate::predicate::Compare;
        use super::typed_arithmetic::{AggregateBound,AggregateState};
        use super::relational::OrderedEqualityKey as Key;
        // The delimiter and membership quotient use the same exact
        // logical equivalence as ordered JOIN partitions. No physical
        // timestamp narrowing or calendar payload rewrite is needed.
        let compatible=|lt:LogicalType,rt:LogicalType|->bool{
            if super::relational::naive_temporal_pair(lt,rt){return true;}
            let family=super::relational::numeric_key_family(lt,rt);
            if lt==rt{
                family.is_some()||matches!(lt,LogicalType::Boolean|LogicalType::Varchar|LogicalType::Interval)||
                    super::relational::fixed_logical_join_type(lt)
            }else{
                family.is_some()&&super::typed_arithmetic::math_common_domain(&[lt,rt]).is_ok()
            }
        };
        if !has_scalar_projection_subqueries(s)||s.relations.len()!=1||!s.joins.is_empty()||
            !s.groups.is_empty()||s.having.is_some()||s.grouping_sets.is_some()||
            s.qualify.is_some()||super::window::has_window(s)||!s.set_ops.is_empty()||
            s.distinct_args.iter().any(|&v|v)||
            !s.items.iter().all(|i|match i{
                Item::Star|Item::Column(_)=>true,
                Item::Expression(e)=>direct_correlation_projection(e).is_some()||!contains_subquery(e),
                _=>false,
            }){
            return Ok(());
        }
        let outer_alias=s.relations[0].alias.clone();
        let original_names=self.catalog.get(&s.relations[0].table).ok_or_else(||error("unknown scalar correlation source"))?.names.clone();
        let mut changed=false;
        fn split(c:C,out:&mut Vec<C>){
            match c{C::And(a,b)=>{split(*a,out);split(*b,out);},c=>out.push(c)}
        }
        fn local(c:&C,bind:&impl Fn(&sql::Name)->bool)->bool{
            match c{
                C::Compare(n,..)|C::RealCompare(n,..)|C::TextCompare(n,..)|C::IsNull(n)|C::Truth(n)=>bind(n),
                C::Regex(r)=>bind(&r.column),C::Pattern(p)=>bind(&p.column),C::Constant(_)=>true,
                C::And(a,b)|C::Or(a,b)=>local(a,bind)&&local(b,bind),C::Not(a)=>local(a,bind),
                _=>false,
            }
        }
        // Only local, already bindable predicates are admitted here.
        // Leave subquery predicates and other unsupported shapes to the
        // existing resolver rather than moving them across a correlation.
        if s.filter.as_ref().is_some_and(|p|!local(p,&|n|self.subquery_filter_type(n,&s.relations).is_ok())){
            return Ok(());
        }
        for i in 0..s.items.len(){
            let (source,label,projection)=match &s.items[i]{
                Item::Expression(e)=>{
                    let Some((source,kind))=direct_correlation_projection(e)else{continue;};
                    (source.to_owned(),e.label(),kind)
                }
                _=>continue,
            };
            let exists=match &projection{CorrelationProjection::Exists{negated}=>Some(*negated),_=>None};
            let membership=match &projection{CorrelationProjection::Membership{op,all,lhs}=>Some((*op,*all,lhs)),_=>None};
            let exact_support=membership.is_some_and(|(op,all,_)|(op==Compare::Eq&&!all)||(op==Compare::Ne&&all));
            let _depth=SubqueryDepth::enter()?;
            let mut q=parse_subquery(self,&source)?;
            if q.relations.len()!=1||(exists.is_none()&&q.items.len()!=1)||!q.ctes.is_empty()||!q.joins.is_empty()||
                !q.equalities.is_empty()||!q.range_comparisons.is_empty()||!q.set_ops.is_empty()||!q.groups.is_empty()||
                q.grouping_sets.is_some()||q.having.is_some()||q.qualify.is_some()||
                q.distinct.as_ref().is_some_and(|on|!on.is_empty())||
                (q.limit.is_some()&&(membership.is_some()||q.limit==Some(0))){continue;}
            // ORDER BY LIMIT 1 retains the needed prefix per delimiter
            // class; no globally sorted intermediate is needed.
            let single_first=matches!(&projection,CorrelationProjection::Scalar)&&q.limit==Some(1);
            let ordered_single=single_first&&!q.order.is_empty();
            let single_offset=q.offset;
            if (!q.order.is_empty()||single_offset!=0)&&!single_first{continue;}
            let single_cap=single_offset.checked_add(1).ok_or(QueryError::Overflow)?;
            let distinct_projection=matches!(&projection,CorrelationProjection::Scalar)&&q.distinct.is_some();
            let distinct_argument=matches!(&projection,CorrelationProjection::Scalar)&&q.distinct_args.first().copied().unwrap_or(false);
            let inner=&q.relations[0];
            if inner.alias==outer_alias||inner.derived.is_some()||inner.json_source.is_some()||
                inner.unnest_source.is_some()||inner.series_source.is_some()||inner.ppr_source.is_some(){continue;}
            let Some(filter)=q.filter.take()else{continue;};
            let mut predicates=Vec::new();split(filter,&mut predicates);
            let mut outer_keys=Vec::new();let mut inner_keys=Vec::new();let mut local_filters=Vec::new();
            let mut range_exists:Option<(usize,Compare,sql::Name)>=None;
            let outer=&self.catalog[&s.relations[0].table];
            let mut valid=true;
            for p in predicates{
                if let C::ColumnCompare(a,cmp,b)=&p{
                    let (l,r,cmp)=if a.qualifier.as_ref()==Some(&outer_alias)&&b.qualifier.as_ref()==Some(&inner.alias){(a,b,*cmp)}
                        else if b.qualifier.as_ref()==Some(&outer_alias)&&a.qualifier.as_ref()==Some(&inner.alias){
                            (b,a,match cmp{Compare::Lt=>Compare::Gt,Compare::Le=>Compare::Ge,
                                Compare::Gt=>Compare::Lt,Compare::Ge=>Compare::Le,x=>*x})
                        }else{valid=false;break;};
                    let lt=self.subquery_filter_type(l,&s.relations)?;
                    let rt=self.subquery_filter_type(r,&q.relations)?;
                    if cmp!=Compare::Eq{
                        // A single ordered edge is an existential
                        // comparison against an extremal observation.
                        // Multiple inequalities require a joint index.
                        if exists.is_none()||range_exists.is_some()||!compatible(lt,rt){
                            valid=false;break;
                        }
                        let col=outer.names.iter().position(|n|n==&l.column).ok_or_else(||error("unknown range correlation column"))?;
                        if !original_names.contains(&l.column){return Err(error("invalid hidden range correlation column"));}
                        range_exists=Some((col,cmp,r.clone()));
                        continue;
                    }
                    if !compatible(lt,rt){valid=false;break;}
                    let col=outer.names.iter().position(|n|n==&l.column).ok_or_else(||error("unknown outer correlation column"))?;
                    if !original_names.contains(&l.column){return Err(error("invalid hidden correlation column"));}
                    outer_keys.push(col);inner_keys.push(r.clone());
                }else if local(&p,&|n|self.subquery_filter_type(n,&q.relations).is_ok()){local_filters.push(p);}
                else{valid=false;break;}
            }
            if !valid||(outer_keys.is_empty()&&range_exists.is_none()){continue;}
            let member_column=if let Some((_,_,lhs))=membership{
                if lhs.qualifier.as_ref().is_some_and(|a|a!=&outer_alias)||!original_names.contains(&lhs.column){continue;}
                let col=outer.names.iter().position(|n|n==&lhs.column).ok_or_else(||error("unknown membership input"))?;
                let Item::Column(rhs)=&q.items[0]else{continue;};
                let rt=self.subquery_filter_type(rhs,&q.relations)?;
                let lt=outer.types[col];
                if !compatible(lt,rt){continue;}
                Some(col)
            }else{None};
            let (aggregate,measure,ty)=if exists.is_some(){
                // EXISTS ignores payloads, but still binds admitted
                // named projections; aggregate subqueries are different.
                if q.distinct_args.iter().any(|&v|v){continue;}
                let mut valid_projection=true;
                for item in &q.items{
                    match item{
                        Item::Star|Item::Expression(S::Literal(_)|S::Boolean(_)|S::TextLiteral(_))=>{},
                        Item::Column(n)=>{self.subquery_filter_type(n,&q.relations)?;},
                        _=>{valid_projection=false;break;},
                    }
                }
                if !valid_projection{continue;}
                (None,range_exists.as_ref().map(|(_,_,r)|Item::Column(r.clone())),LogicalType::Boolean)
            }else if membership.is_some(){
                if q.distinct_args.iter().any(|&v|v){continue;}
                (None,Some(q.items[0].clone()),LogicalType::Boolean)
            }else{match &q.items[0]{
                Item::Column(n)=>(None,Some(Item::Column(n.clone())),self.subquery_filter_type(n,&q.relations)?),
                Item::Aggregate(a,n)=>{
                    let ty=if let Some(n)=n{super::typed_arithmetic::aggregate_type(*a,self.subquery_filter_type(n,&q.relations)?)?}
                        else if *a==Agg::Count{LogicalType::BigInt}else{return Err(error("missing scalar aggregate argument"));};
                    (Some(*a),n.clone().map(Item::Column),ty)
                }
                Item::AggregateExpression(a,e) if !contains_subquery(e)=>{
                    // Bind the projected measure with the ordinary
                    // single-table type inference, before aggregating.
                    let mut measure_query=q.clone();
                    measure_query.items=vec![Item::Expression(e.clone())];
                    let input=self.ctas_core_types(&measure_query)?[0];
                    let ty=super::typed_arithmetic::aggregate_type(*a,input)?;
                    (Some(*a),Some(Item::Expression(e.clone())),ty)
                }
                _=>continue,
            }};
            if single_offset!=0&&(aggregate.is_some()||distinct_projection){continue;}
            // Resolve ordering against the original one-column SELECT,
            // not the rewritten projection of correlation coordinates.
            let mut sort_items=Vec::<Item>::new();
            let sort_keys=if ordered_single{
                if aggregate.is_some()||distinct_projection{continue;}
                let Some(Item::Column(payload))=&measure else{continue;};
                let headings=vec![q.aliases.first().and_then(|a|a.clone()).unwrap_or_else(||payload.column.clone())];
                sort_items.push(Item::Column(payload.clone()));
                let keys=super::bind_order(&q.order,&headings,|n|{
                    self.subquery_filter_type(n,&q.relations)?;
                    if let Some(i)=sort_items.iter().position(|v|matches!(v,Item::Column(c) if c==n)){return Ok(i);}
                    let slot=sort_items.len();sort_items.push(Item::Column(n.clone()));Ok(slot)
                })?;
                let supported=|t:LogicalType|t.signed()||t.unsigned()||t.is_float()||t.is_decimal()||
                    matches!(t,LogicalType::HugeInt|LogicalType::UHugeInt|LogicalType::Boolean|LogicalType::Varchar|
                        LogicalType::Date|LogicalType::Time|LogicalType::Timestamp|LogicalType::TimestampS|
                        LogicalType::TimestampMs|LogicalType::TimestampNs|LogicalType::TimestampTz);
                let mut valid_sort=true;
                for item in &sort_items{
                    let Item::Column(n)=item else{unreachable!()};
                    if !supported(self.subquery_filter_type(n,&q.relations)?){valid_sort=false;break;}
                }
                if !valid_sort{continue;}
                keys
            }else{Vec::new()};
            // DISTINCT is a quotient on (parameter class, measure).
            // Restrict it to named measures whose fixed-type logical
            // equality is already canonical. Nested and interval
            // equality require their own normalization contract.
            if distinct_projection||distinct_argument{
                let Some(Item::Column(n))=&measure else{continue;};
                let input=self.subquery_filter_type(n,&q.relations)?;
                if !(input.signed()||input.unsigned()||input.is_float()||input.is_decimal()||
                    matches!(input,LogicalType::HugeInt|LogicalType::UHugeInt|LogicalType::Boolean|LogicalType::Varchar)){continue;}
                if distinct_projection&&aggregate.is_some(){continue;}
                if distinct_argument&&aggregate.is_none(){continue;}
                if matches!(aggregate,Some(Agg::Sum|Agg::Avg))&&
                    !(input.signed()||input.is_decimal()||input.is_float()||input==LogicalType::HugeInt){continue;}
            }
            // Apply the outer WHERE before collecting referenced keys.
            // In particular, a duplicate scalar result for a rejected
            // outer row must not trigger a cardinality error.
            if let Some(predicate)=s.filter.clone(){
                let entry=&self.catalog[&s.relations[0].table];
                let names=entry.names.clone();let types=entry.types.clone();
                let mut filtered=s.clone();
                filtered.items=names.iter().map(|column|Item::Column(sql::Name{
                    qualifier:Some(outer_alias.clone()),column:column.clone()})).collect();
                filtered.aliases=vec![None;names.len()];
                filtered.distinct_args=vec![false;names.len()];
                filtered.distinct=None;filtered.order.clear();filtered.limit=None;filtered.offset=0;
                filtered.filter=Some(predicate);
                let ResultSet::Rows{rows,..}=self.select(filtered)?else{return Err(error("outer correlation filter requires rows"));};
                charge(cells,rows.len().max(1),wide::width(&types))?;
                let entry=self.build_cte(names,types,rows)?;
                let name=temporary_relation_name(&self.catalog,backups.len(),"scalar_outer_filter")?;
                self.catalog.insert(name.clone(),entry);backups.push((name.clone(),None));
                s.relations[0].table=name;s.filter=None;
            }
            let outer=&self.catalog[&s.relations[0].table];
            // Use the ordinary single-relation projection/filter engine.
            // Keys and measure have a fixed logical schema, independent of
            // the inner table's physical dictionaries and wide lanes.
            let key_width=inner_keys.len();
            q.items=inner_keys.into_iter().map(Item::Column).collect();
            if let Some(item)=&measure{q.items.push(item.clone());}
            q.items.extend(sort_items.iter().cloned());
            q.aliases=vec![None;q.items.len()];q.distinct_args=vec![false;q.items.len()];
            q.distinct=None;q.limit=None;q.offset=0;q.order.clear();
            q.filter=if local_filters.is_empty(){None}else{Some(balanced_filter(local_filters,true))};
            let read_key=|block:&PredicateBlock,entry:&Entry,row:usize|->Result<Vec<Key>,DatabaseError>{
                Ok(outer_keys.iter().map(|&col|Key::from_value(
                    &super::wide_select::read_value_at(block,entry.types[col],
                    &entry.dictionary,wide::start(&entry.types,col),row))).collect())
            };
            let mut keys=HashMap::<Vec<Key>,usize>::new();
            let op=aggregate.map(AggregateBound::value_only);
            let mut states=Vec::<AggregateState>::new();
            let mut singles=Vec::<Option<Value>>::new();
            let mut best_keys=Vec::<Option<Vec<Value>>>::new();
            let mut skipped=Vec::<usize>::new();
            let mut prefixes=Vec::<std::collections::BinaryHeap<super::RankedRow<'_>>>::new();
            let mut marks=Vec::<HashSet<Key>>::new();
            let mut extrema=Vec::<QuantifiedMark>::new();
            let mut distinct_values=HashSet::<(usize,super::typed_arithmetic::AggregateDistinctKey)>::new();
            let mut work=0usize;
            for b in 0..outer.table.block_count(){
                let block=outer.table.block_at(b)?;
                for row in 0..block.row_count(){
                    work=work.checked_add(1).ok_or(QueryError::Overflow)?;
                    if work>self.limits.max_factor_rows{return Err(QueryError::InputFactorLimit.into());}
                    let key=read_key(&block,outer,row)?;
                    if key.iter().any(|k|matches!(k,Key::Logical(Value::Null)))||keys.contains_key(&key){continue;}
                    if keys.len()>=self.limits.max_groups{return Err(QueryError::GroupLimit.into());}
                    charge(cells,1,key_width.saturating_add(3))?;
                    let id=keys.len();keys.insert(key,id);
                    if membership.is_some(){
                        if exact_support{marks.push(HashSet::new());}
                        else{charge(cells,1,6)?;extrema.push(QuantifiedMark::default());}
                    }else if range_exists.is_some(){
                        charge(cells,1,6)?;extrema.push(QuantifiedMark::default());
                    }else if let Some(op)=&op{states.push(op.initial());}else{
                        singles.push(None);
                        if single_offset!=0{
                            charge(cells,1,4)?;
                            if ordered_single{prefixes.push(std::collections::BinaryHeap::new());}
                            else{skipped.push(0);}
                        }else if ordered_single{
                            charge(cells,1,sort_items.len().saturating_mul(2).saturating_add(2))?;
                            best_keys.push(None);
                        }
                    }
                }
            }
            // AGG/SINGLE consume the same logical input in either
            // execution path. The parameter ID is the delimiter quotient.
            let mut consume=|id:usize,value:Value,rank:Vec<Value>,cells:&mut usize|->Result<(),DatabaseError>{
                if membership.is_some(){
                    if exact_support{
                        let value=Key::from_value(&value);
                        if !marks[id].contains(&value){
                            charge(cells,1,8)?;
                            marks[id].insert(value);
                        }
                    }else{extrema[id].observe(value);}
                }else if range_exists.is_some(){
                    extrema[id].observe(value);
                }else if let Some(negated)=exists{
                    singles[id]=Some(Value::Boolean(!negated));
                }else if let Some(op)=&op{
                    if distinct_argument{
                        if value==Value::Null{return Ok(());}
                        if !distinct_values.insert((id,super::typed_arithmetic::AggregateDistinctKey::from_value(&value))){return Ok(());}
                        charge(cells,1,2+wide::width(&[ty]))?;
                    }
                    op.fold(&mut states[id],value)?;
                }else{
                    if ordered_single&&single_offset!=0{
                        let heap=&mut prefixes[id];
                        let mut values=rank;values.push(value);
                        let candidate=super::RankedRow{values,keys:&sort_keys};
                        if heap.len()<single_cap{
                            charge(cells,1,sort_items.len().saturating_mul(2).saturating_add(6))?;
                            heap.push(candidate);
                        }else if heap.peek().is_some_and(|worst|candidate.cmp(worst)==Ordering::Less){
                            heap.pop();heap.push(candidate);
                        }
                        return Ok(());
                    }
                    if ordered_single{
                        if best_keys[id].as_ref().is_none_or(|old|super::compare_rows(&rank,old,&sort_keys)==Ordering::Less){
                            best_keys[id]=Some(rank);singles[id]=Some(value);
                        }
                        return Ok(());
                    }
                    if single_offset!=0&&skipped[id]<single_offset{
                        skipped[id]+=1;return Ok(());
                    }
                    if single_first&&singles[id].is_some(){return Ok(());}
                    if distinct_projection&&singles[id].as_ref().is_some_and(|v|
                        super::typed_arithmetic::AggregateDistinctKey::from_value(v)==super::typed_arithmetic::AggregateDistinctKey::from_value(&value)){return Ok(());}
                    if singles[id].replace(value).is_some(){return Err(error("scalar subquery returned more than one row"));}
                }
                Ok(())
            };
            if q.filter.is_none()&&matches!(&measure,None|Some(Item::Column(_))){
                // For a plain inner scan, avoid constructing any projected
                // relation. Read the logical key from existing compressed
                // blocks and decode the measure only for requested keys.
                // All columns have already been bound in the outer pass.
                let inner=&self.catalog[&q.relations[0].table];
                let coordinate=|item:&Item|->Result<(LogicalType,usize),DatabaseError>{
                    let Item::Column(n)=item else{return Err(error("invalid correlation scan column"));};
                    let col=inner.names.iter().position(|v|v==&n.column)
                        .ok_or_else(||error("unknown correlation scan column"))?;
                    Ok((inner.types[col],wide::start(&inner.types,col)))
                };
                let coords=q.items[..key_width].iter().map(&coordinate).collect::<Result<Vec<_>,_>>()?;
                let payload=measure.as_ref().map(&coordinate).transpose()?;
                let sort_coords=sort_items.iter().map(&coordinate).collect::<Result<Vec<_>,_>>()?;
                let mut probe=Vec::with_capacity(key_width);
                if !keys.is_empty(){
                    for b in 0..inner.table.block_count(){
                        let block=inner.table.block_at(b)?;
                        for row in 0..block.row_count(){
                            work=work.checked_add(1).ok_or(QueryError::Overflow)?;
                            if work>self.limits.max_factor_rows{return Err(QueryError::InputFactorLimit.into());}
                            probe.clear();
                            for &(t,lane) in &coords{
                                probe.push(Key::from_value(&super::wide_select::read_value_at(&block,t,&inner.dictionary,lane,row)));
                            }
                            if let Some(&id)=keys.get(probe.as_slice()){
                                let value=payload.map_or(Value::Integer(1),|(t,lane)|
                                    super::wide_select::read_value_at(&block,t,&inner.dictionary,lane,row));
                                let rank=sort_coords.iter().map(|&(t,lane)|super::wide_select::read_value_at(&block,t,&inner.dictionary,lane,row)).collect();
                                consume(id,value,rank,cells)?;
                            }
                        }
                    }
                }
            }else{
                // General expressions and local predicates retain the
                // existing typed projection path until they can be fused.
                let ResultSet::Rows{rows,..}=self.select(q)?else{return Err(error("scalar correlation requires rows"));};
                charge(cells,rows.len(),key_width+usize::from(measure.is_some())+sort_items.len())?;
                for mut row in rows{
                    work=work.checked_add(1).ok_or(QueryError::Overflow)?;
                    if work>self.limits.max_factor_rows{return Err(QueryError::InputFactorLimit.into());}
                    if row.len()!=key_width+usize::from(measure.is_some())+sort_items.len(){return Err(error("scalar correlation width mismatch"));}
                    let rank=row.split_off(key_width+usize::from(measure.is_some()));
                    let value=if measure.is_some(){row.pop().expect("bound measure")}else{Value::Integer(1)};
                    let key=row.iter().map(Key::from_value).collect::<Vec<_>>();
                    if let Some(&id)=keys.get(&key){consume(id,value,rank,cells)?;}
                }
            }
            if ordered_single&&single_offset!=0{
                for (dst,mut heap) in singles.iter_mut().zip(prefixes){
                    // The heap maximum is the (OFFSET+1)-th ordered
                    // observation if the complete prefix exists.
                    if heap.len()==single_cap{
                        *dst=heap.pop().and_then(|mut row|row.values.pop());
                    }
                }
            }
            let absent=if let Some(negated)=exists{Value::Boolean(negated)}
                else if aggregate==Some(Agg::Count){Value::Count(0)}else{Value::Null};
            let values=if let Some(op)=&op{
                states.into_iter().map(|state|op.finish(state)).collect::<Result<Vec<_>,_>>()?
            }else{singles.into_iter().map(|v|v.unwrap_or_else(||absent.clone())).collect()};
            let outer=&self.catalog[&s.relations[0].table];
            let width=outer.table.column_count();let extra=wide::width(&[ty]);
            if width.saturating_add(extra)>256{return Err(error("scalar correlation physical width limit"));}
            charge(cells,outer.rows.max(1),width+extra)?;
            let mut dictionary=outer.dictionary.clone();
            let mut encode=|v:Value|->Result<Vec<Option<i64>>,DatabaseError>{
                let sql::InsertCell::Value(input)=insert_input_from_value(v)?else{return Err(error("invalid scalar correlation value"));};
                dictionary.encode(ty,input).map_err(DatabaseError::Sql)
            };
            let default=encode(absent)?;
            let encoded=values.into_iter().map(&mut encode).collect::<Result<Vec<_>,_>>()?;
            charge(cells,encoded.len(),extra)?;
            let mut blocks=Vec::new();
            for b in 0..outer.table.block_count(){
                let block=outer.table.block_at(b)?;
                let mut lanes=vec![Vec::with_capacity(block.row_count());extra];
                for row in 0..block.row_count(){
                    let key=read_key(&block,outer,row)?;
                    if let (Some((cmp,all,_)),Some(col))=(membership,member_column){
                        let lhs=super::wide_select::read_value_at(&block,outer.types[col],
                            &outer.dictionary,wide::start(&outer.types,col),row);
                        let mark=if exact_support{
                            let lhs=Key::from_value(&lhs);
                            membership_mark(keys.get(&key).map(|&id|&marks[id]),&lhs,&Key::Logical(Value::Null),all)
                        }else{
                            keys.get(&key).map_or(Value::Boolean(all),|&id|extrema[id].evaluate(&lhs,cmp,all))
                        };
                        lanes[0].push(match mark{
                            Value::Boolean(v)=>Some(i64::from(u8::from(v))),
                            Value::Null=>None,_=>return Err(error("invalid membership mark")),
                        });
                    }else if let Some((col,cmp,_))=&range_exists{
                        let lhs=super::wide_select::read_value_at(&block,outer.types[*col],
                            &outer.dictionary,wide::start(&outer.types,*col),row);
                        // WHERE accepts TRUE only. UNKNOWN and FALSE
                        // are both nonmatches; NOT EXISTS is two-valued.
                        let matched=keys.get(&key).is_some_and(|&id|
                            extrema[id].evaluate(&lhs,*cmp,false)==Value::Boolean(true));
                        lanes[0].push(Some(i64::from(u8::from(matched!=exists.expect("range exists mode")))));
                    }else{
                        let value=keys.get(&key).map_or(&default,|&id|&encoded[id]);
                        for (dst,&v) in lanes.iter_mut().zip(value){dst.push(v);}
                    }
                }
                let mut columns=(0..width).map(|j|block.column(j).expect("bound column").clone()).collect::<Vec<_>>();
                columns.extend(lanes.into_iter().map(crate::representation::choose));
                blocks.push(PredicateBlock::from_columns(block.row_count(),columns,cache_limit()).map_err(QueryError::from)?);
            }
            let mut hidden=format!("\0.scalar_value_{i}");
            while outer.names.contains(&hidden){hidden.push('_');}
            let mut names=outer.names.clone();names.push(hidden.clone());
            let mut types=outer.types.clone();types.push(ty);
            let entry=Entry{names,types,table:crate::query::Table::new(width+extra,blocks)?,rows:outer.rows,dictionary,
                defaults:vec![None;width+extra],not_null:vec![false;outer.types.len()+1],checks:Vec::new(),keys:Vec::new(),foreign:Vec::new()};
            let name=temporary_relation_name(&self.catalog,backups.len(),"scalar_correlation")?;
            self.catalog.insert(name.clone(),entry);backups.push((name.clone(),None));s.relations[0].table=name;
            s.items[i]=Item::Column(sql::Name{qualifier:Some(outer_alias.clone()),column:hidden});
            if s.aliases[i].is_none(){s.aliases[i]=Some(label);}
            changed=true;
        }
        if changed{
            // Do not leak internal projection coordinates through SELECT *.
            let mut items=Vec::new();let mut aliases=Vec::new();
            for (item,alias) in std::mem::take(&mut s.items).into_iter().zip(std::mem::take(&mut s.aliases)){
                if matches!(item,Item::Star){
                    for column in &original_names{items.push(Item::Column(sql::Name{qualifier:Some(outer_alias.clone()),column:column.clone()}));aliases.push(None);}
                }else{items.push(item);aliases.push(alias);}
            }
            s.distinct_args=vec![false;items.len()];s.items=items;s.aliases=aliases;
        }
        Ok(())
    }
}

fn contains_subquery(e:&sql::Scalar)->bool{
    use sql::Scalar::*;
    use crate::blob::Function as F;
    match e{
        BinaryCall(f,args)=>matches!(f,F::SubqueryScalar|F::SubqueryExists|F::SubqueryQuantified(..))||args.iter().any(contains_subquery),
        ListCall(_,args)|TemporalCall(_,args)=>args.iter().any(contains_subquery),
        Cast(a,..)|Not(a)|TemporalPart(_,a,_)=>contains_subquery(a),
        Binary(_,a,b)|Logic(_,a,b)|TemporalDiff(_,a,b,_)=>contains_subquery(a)||contains_subquery(b),
        _=>false,
    }
}
fn prepared_subquery_value(ty:LogicalType,value:Value)->Result<sql::Scalar,DatabaseError>{
    use sql::{Scalar as S,Input,InsertCell};
    use crate::blob::Function::PreparedScalar;
    // Keep the source type even for empty/all-NULL relations.
    // Reuse the same logical-value transport as CTAS.
    if !(ty.signed()||ty.unsigned()||ty.is_wide()||ty.is_float()||ty.is_decimal()||
        matches!(ty,LogicalType::Boolean|LogicalType::Varchar|LogicalType::Blob|LogicalType::Uuid)||
        ty.is_temporal())||ty==LogicalType::Interval{
        return Err(error("subquery scalar type not yet supported"));
    }
    let payload=match value{
        Value::Boolean(v)=>S::Boolean(v),
        other=>{
            let InsertCell::Value(input)=insert_input_from_value(other)?else{return Err(error("invalid subquery value"));};
            match input{
                None=>S::Literal(None),
                Some(Input::Number(n))=>S::WideLiteral(n),
                Some(Input::Real(s))=>S::RealLiteral(s),
                Some(Input::Text(s))=>S::TextLiteral(s),
                Some(Input::Structured(p))=>return Ok(p.scalar()),
            }
        }
    };
    Ok(S::BinaryCall(PreparedScalar(ty),vec![payload]))
}
impl Database{
    pub(super) fn resolve_subqueries(&mut self,s:&mut Select)->Result<(),DatabaseError>{
        let mut count=0usize;
        self.resolve_subquery_select(s,&mut count,true)
    }
    fn resolve_subquery_select(&mut self,s:&mut Select,count:&mut usize,allow_private_source:bool)->Result<(),DatabaseError>{
        self.try_decorrelate_exists(s,allow_private_source)?;
        if let Some(filter)=s.filter.take(){s.filter=Some(self.resolve_subquery_filter(filter,&s.relations,count)?);}
        for (i,item) in s.items.iter_mut().enumerate(){
            match item{
                Item::Expression(e)|Item::AggregateExpression(_,e) if contains_subquery(e)=>{
                    // Preserve the projection label before lowering.
                    if s.aliases[i].is_none(){s.aliases[i]=Some(e.label());}
                    self.resolve_subquery_expression(e,count)?;
                }
                _=>{},
            }
        }
        for (_,rhs) in &mut s.set_ops{self.resolve_subquery_select(rhs,count,false)?;}
        Ok(())
    }
    fn resolve_subquery_expression(&mut self,e:&mut sql::Scalar,count:&mut usize)->Result<(),DatabaseError>{
        use sql::Scalar::*;
        use crate::blob::Function as F;
        match e{
            BinaryCall(f,args) if matches!(f,F::SubqueryScalar|F::SubqueryExists|F::SubqueryQuantified(..))=>{
                *count=count.checked_add(1).ok_or_else(||error("subquery count overflow"))?;
                if *count>MAX_SUBQUERIES{return Err(error("subquery count limit"));}
                let _depth=SubqueryDepth::enter()?;
                let kind=*f;
                let Some(TextLiteral(source))=args.pop()else{return Err(error("invalid subquery source"));};
                let Statement::Select(mut query)=sql::parse_with_types(&source,&self.type_aliases).map_err(DatabaseError::Sql)?
                    else{return Err(error("subquery must be SELECT"));};
                if kind==F::SubqueryExists{
                    query.limit=Some(query.limit.unwrap_or(1).min(1));
                    let ResultSet::Rows{rows,..}=self.select(query)?else{return Err(error("EXISTS requires rows"));};
                    *e=Boolean(!rows.is_empty());
                    return Ok(());
                }
                if kind==F::SubqueryScalar{
                    // Two rows suffice to distinguish scalar cardinality.
                    query.limit=Some(query.limit.unwrap_or(2).min(2));
                }
                let (types,result)=self.select_typed(query)?;
                let ResultSet::Rows{rows,..}=result else{return Err(error("subquery requires rows"));};
                if types.len()!=1||rows.iter().any(|r|r.len()!=1){return Err(error("subquery requires exactly one output column"));}
                let ty=types[0];
                if kind==F::SubqueryScalar{
                    if rows.len()>1{return Err(error("scalar subquery returned more than one row"));}
                    let value=rows.into_iter().next().and_then(|mut r|r.pop()).unwrap_or(Value::Null);
                    *e=prepared_subquery_value(ty,value)?;
                }else if let F::SubqueryQuantified(op,all)=kind{
                    let [lhs]=args.as_mut_slice()else{return Err(error("invalid quantified subquery"));};
                    self.resolve_subquery_expression(lhs,count)?;
                    let empty=rows.is_empty();
                    let mut distinct=HashSet::new();
                    for mut row in rows{
                        let value=row.pop().ok_or_else(||error("invalid subquery row"))?;
                        if distinct.insert(value.clone()){
                            if distinct.len()>MAX_QUANTIFIED_DISTINCT{return Err(error("quantified subquery distinct value limit"));}
                            args.push(prepared_subquery_value(ty,value)?);
                        }
                    }
                    if empty{args.push(prepared_subquery_value(ty,Value::Null)?);}
                    *f=F::Quantified(op,all,empty);
                }
            }
            BinaryCall(f,args)=>{
                // This initial materializer is eager. Do not silently
                // violate lazy CASE/TRY/TYPEOF semantics.
                if matches!(f,F::CaseWhen|F::CaseValue|F::If|F::Coalesce|F::IfNull|F::NullIf|F::Try|F::TypeOf)
                    &&args.iter().any(contains_subquery){
                    return Err(error("subquery in lazy expression not yet supported"));
                }
                for arg in args{self.resolve_subquery_expression(arg,count)?;}
            }
            ListCall(_,args)|TemporalCall(_,args)=>for arg in args{self.resolve_subquery_expression(arg,count)?;},
            Cast(a,..)|Not(a)|TemporalPart(_,a,_)=>self.resolve_subquery_expression(a,count)?,
            Binary(_,a,b)|Logic(_,a,b)|TemporalDiff(_,a,b,_)=>{
                self.resolve_subquery_expression(a,count)?;self.resolve_subquery_expression(b,count)?;
            }
            _=>{},
        }
        Ok(())
    }
}


pub(super) fn has_derived_sources(s:&Select)->bool{
    s.relations.iter().any(|r|r.derived.is_some())||s.set_ops.iter().any(|(_,q)|has_derived_sources(q))
}
fn parse_subquery(db:&Database,source:&str)->Result<Select,DatabaseError>{
    match sql::parse_with_types(source,&db.type_aliases).map_err(DatabaseError::Sql)?{
        Statement::Select(q)=>Ok(q),_=>Err(error("subquery requires SELECT")),
    }
}
fn subquery_charge(count:&mut usize)->Result<SubqueryDepth,DatabaseError>{
    *count=count.checked_add(1).ok_or_else(||error("subquery count overflow"))?;
    if *count>MAX_SUBQUERIES{return Err(error("subquery count limit"));}
    SubqueryDepth::enter()
}
fn filter_join(a:sql::Condition,b:sql::Condition,and:bool)->sql::Condition{
    use sql::Condition::*;
    match (a,b){
        (Constant(x),Constant(y))=>Constant(if and{x&&y}else{x||y}),
        (Constant(x),y)|(y,Constant(x))=>if x==and{y}else{Constant(x)},
        (a,b)=>if and{And(Box::new(a),Box::new(b))}else{Or(Box::new(a),Box::new(b))},
    }
}
fn balanced_filter(mut terms:Vec<sql::Condition>,all:bool)->sql::Condition{
    if terms.is_empty(){return sql::Condition::Constant(all);}
    if terms.len()==1{return terms.pop().expect("single term");}
    let rhs=terms.split_off(terms.len()/2);
    filter_join(balanced_filter(terms,all),balanced_filter(rhs,all),all)
}
fn subquery_filter_literal(n:&sql::Name,op:crate::predicate::Compare,v:Value)->Result<sql::Condition,DatabaseError>{
    use sql::{Condition as C,Input,InsertCell};
    let InsertCell::Value(input)=insert_input_from_value(v)?else{return Err(error("invalid filter value"));};
    Ok(match input{
        None=>C::Compare(n.clone(),op,None),
        Some(Input::Number(v))=>C::Compare(n.clone(),op,Some(v)),
        Some(Input::Real(v))=>C::RealCompare(n.clone(),op,v),
        Some(Input::Text(v))=>C::TextCompare(n.clone(),op,v),
        Some(Input::Structured(_))=>return Err(error("structured subquery comparison is not supported")),
    })
}
impl Database{
    // Append private computed coordinates to the original input blocks.
    // The relational engines still receive ordinary named keys, and
    // statement-local catalog restoration covers every error path.
    // USING/NATURAL is a schema operation, not a second join engine.
    // Lower equalities before key binding, and expand stars against
    // the merged visible schema while keeping qualified input columns.
    fn bind_using_joins(&mut self,s:&mut Select,cells:&mut usize,
        backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        if s.positional{
            if s.relations.len()!=2||s.joins.as_slice()!=[sql::JoinType::Full]||s.asof||
                s.using_join.is_some()||!s.equalities.is_empty()||!s.range_comparisons.is_empty()||
                !s.join_predicates.is_empty()||!s.join_expressions.is_empty(){
                return Err(error("invalid POSITIONAL shape"));
            }
            let left=self.catalog.get(&s.relations[0].table).ok_or_else(||error("unknown POSITIONAL left input"))?;
            let right=self.catalog.get(&s.relations[1].table).ok_or_else(||error("unknown POSITIONAL right input"))?;
            if s.relations[0].alias==s.relations[1].alias{return Err(error("duplicate relation alias"));}
            // The unfiltered cardinality is max(N,M), regardless of
            // NULLs or duplicate values. Reuse the native COUNT path.
            if s.filter.is_none()&&s.groups.is_empty()&&s.having.is_none()&&s.grouping_sets.is_none()&&
                s.qualify.is_none()&&matches!(s.items.as_slice(),[Item::Aggregate(Agg::Count,None)])&&
                !s.distinct_args.iter().any(|&v|v){
                let keep=usize::from(right.rows>left.rows);
                s.relations=vec![s.relations[keep].clone()];
                s.joins.clear();s.positional=false;
            }else{
                self.materialize_full_using(s,&[],cells,backups)?;
            }
        }
        if let Some(mut stages)=s.using_join.take(){
            if s.relations.len()>2{
                self.materialize_join_consumer(s,&[],Some(&stages),false,None,None,cells,backups)?;
            }else{
            let (stage,mut keys)=stages.pop().ok_or_else(||error("missing USING stage"))?;
            if stage!=1||!stages.is_empty(){return Err(error("invalid USING stage"));}
            if s.relations.len()!=2||s.joins.len()!=1||!s.equalities.is_empty()||
                !s.range_comparisons.is_empty()||!s.join_predicates.is_empty()||!s.join_expressions.is_empty(){
                return Err(error("invalid USING/NATURAL join shape"));
            }
            let kind=s.joins[0];
            if s.asof&&kind==sql::JoinType::Full{return Err(error("ASOF FULL USING merged ordering coordinate not yet supported"));}
            if s.asof&&kind==sql::JoinType::Right{return Err(error("ASOF RIGHT USING merged ordering coordinate not yet supported"));}
            let left=self.catalog.get(&s.relations[0].table).ok_or_else(||error("unknown USING left input"))?;
            let right=self.catalog.get(&s.relations[1].table).ok_or_else(||error("unknown USING right input"))?;
            if s.relations[0].alias==s.relations[1].alias{return Err(error("duplicate relation alias"));}
            if keys.is_empty(){
                keys=left.names.iter().filter(|n|right.names.contains(n)).cloned().collect();
                if keys.is_empty(){return Err(error("No columns found to join on in NATURAL JOIN; use CROSS JOIN"));}
            }
            if keys.len()>64{return Err(error("USING key limit"));}
            let name=|side:usize,column:&str|sql::Name{qualifier:Some(s.relations[side].alias.clone()),column:column.to_owned()};
            for (i,key) in keys.iter().enumerate(){
                let l=left.names.iter().position(|n|n==key).ok_or_else(||error(format!("USING column {key} missing on left")))?;
                let r=right.names.iter().position(|n|n==key).ok_or_else(||error(format!("USING column {key} missing on right")))?;
                Self::using_common_type(left.types[l],right.types[r])?;
                let (a,b)=(name(0,key),name(1,key));
                if s.asof&&i+1==keys.len(){s.range_comparisons.push((a,crate::predicate::Compare::Ge,b));}
                else{s.equalities.push((a,b));}
            }
            if kind==sql::JoinType::Full{
                self.materialize_full_using(s,&keys,cells,backups)?;
            }else{
            let prefer=usize::from(kind==sql::JoinType::Right);
            let mut items=Vec::new();let mut aliases=Vec::new();let mut distinct=Vec::new();
            for ((item,alias),d) in std::mem::take(&mut s.items).into_iter()
                .zip(std::mem::take(&mut s.aliases)).zip(std::mem::take(&mut s.distinct_args)){
                if matches!(item,Item::Star){
                    for column in &left.names{
                        items.push(Item::Column(name(if keys.contains(column){prefer}else{0},column)));
                        aliases.push(None);distinct.push(false);
                    }
                    if !kind.existence(){
                        for column in right.names.iter().filter(|n|!keys.contains(n)){
                            items.push(Item::Column(name(1,column)));
                            aliases.push(None);distinct.push(false);
                        }
                    }
                }else{items.push(item);aliases.push(alias);distinct.push(d);}
            }
            s.items=items;s.aliases=aliases;s.distinct_args=distinct;s.using_columns=keys;
            }
            }
        }
        for (_,rhs) in &mut s.set_ops{self.bind_using_joins(rhs,cells,backups)?;}
        Ok(())
    }
    // The primary binding of INNER/LEFT/RIGHT USING keeps its own
    // declared type. FULL must coalesce into a lossless common domain.
    fn using_common_type(a:LogicalType,b:LogicalType)->Result<LogicalType,DatabaseError>{
        if a==b{return Ok(a);}
        if super::relational::naive_temporal_pair(a,b){
            return Ok(super::set_ops::common_schema(&[a],&[b])?[0]);
        }
        if super::relational::numeric_key_family(a,b).is_none(){
            return Err(error("USING mixed key types require a supported exact common domain or explicit casts"));
        }
        super::typed_arithmetic::math_common_domain(&[a,b])
    }
    fn normalize_using_value(v:Value,t:LogicalType)->Result<Value,DatabaseError>{
        Ok(super::set_ops::normalize(v,t)?)
    }
    // Bounded logical fallback for FULL USING. Preserve both qualified
    // inputs and append COALESCE coordinates only for merged keys.
    // The consumer then uses the existing single-relation SQL engine.
    fn materialize_outer_chains(&mut self,s:&mut Select,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        if (s.relations.len()>1&&has_local_group_all_expansion(s))||
            needs_bounded_join_aggregate(s)||
            (s.relations.len()>2&&(s.joins.iter().any(|j|*j!=sql::JoinType::Inner)||!s.join_predicates.is_empty())){
            self.materialize_full_using(s,&[],cells,backups)?;
        }
        for (_,rhs) in &mut s.set_ops{self.materialize_outer_chains(rhs,cells,backups)?;}
        Ok(())
    }
    // A left-associated chain has stage-local ON predicates. Reuse
    // the two-input engine and materialize each prefix under private
    // column names; never push final WHERE through null extension.
    fn outer_chain_rows(&mut self,q:Select,schemas:&[Vec<String>],domains:&[Vec<LogicalType>],
        cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)->Result<Vec<Vec<Value>>,DatabaseError>{
        use crate::predicate::Compare;
        use sql::{Name,Scalar,JoinType};
        let n=q.relations.len();
        if !(3..=16).contains(&n)||q.joins.len()!=n-1||
            q.asof||q.positional{
            return Err(error("unsupported outer JOIN chain"));
        }
        let aliases=q.relations.iter().map(|r|r.alias.clone()).collect::<Vec<_>>();
        if aliases.iter().enumerate().any(|(i,a)|aliases[..i].contains(a)){return Err(error("duplicate relation alias"));}
        let locate=|name:&Name|->Result<(usize,usize),DatabaseError>{
            let alias=name.qualifier.as_ref().ok_or_else(||error("outer chain requires qualified ON columns"))?;
            let side=aliases.iter().position(|a|a==alias).ok_or_else(||error("unknown outer chain qualifier"))?;
            let col=schemas[side].iter().position(|c|c==&name.column).ok_or_else(||error("unknown outer chain ON column"))?;
            Ok((side,col))
        };
        let mut conditions=vec![Vec::<(Name,Compare,Name)>::new();n];
        for (a,op,b) in q.equalities.iter().map(|(a,b)|(a,Compare::Eq,b))
            .chain(q.range_comparisons.iter().map(|(a,op,b)|(a,*op,b))){
            let (l,_)=locate(a)?;let (r,_)=locate(b)?;
            if l==r{return Err(error("outer chain requires cross-input ON comparisons"));}
            conditions[l.max(r)].push((a.clone(),op,b.clone()));
        }
        let visible=|side:usize|side==0||!q.joins[side-1].existence();
        let mut expressions=vec![Vec::<(Scalar,Compare,Scalar)>::new();n];
        for (stage,a,op,b) in &q.join_expressions{
            if *stage==0||*stage>=n{return Err(error("invalid JOIN expression stage"));}
            expressions[*stage].push((a.clone(),*op,b.clone()));
        }
        let mut predicates=vec![Vec::<Scalar>::new();n];
        for (stage,p) in &q.join_predicates{
            if *stage==0||*stage>=n{return Err(error("invalid residual JOIN stage"));}
            predicates[*stage].push(p.clone());
        }
        fn remap_operand(e:&mut Scalar,bind:&impl Fn(&Name)->Result<Name,DatabaseError>)->Result<(),DatabaseError>{
            match e{
                Scalar::Column(n)=>*n=bind(n)?,
                Scalar::Cast(a,..)|Scalar::Not(a)|Scalar::TemporalPart(_,a,_)=>remap_operand(a,bind)?,
                Scalar::Binary(_,a,b)|Scalar::Logic(_,a,b)|Scalar::TemporalDiff(_,a,b,_)=>{remap_operand(a,bind)?;remap_operand(b,bind)?;}
                Scalar::BinaryCall(crate::blob::Function::Window(_),_)=>return Err(error("window expression in JOIN ON")),
                Scalar::BinaryCall(_,args)|Scalar::ListCall(_,args)|Scalar::TemporalCall(_,args)=>{
                    for a in args{remap_operand(a,bind)?;}
                }
                Scalar::Literal(_)|Scalar::WideLiteral(_)|Scalar::RealLiteral(_)|Scalar::TextLiteral(_)|Scalar::Boolean(_)=>{},
                _=>return Err(error("unsupported stage-local JOIN operand")),
            }
            Ok(())
        }
        let mut prefix=q.relations[0].clone();
        for stage in 1..n{
            let mut s=q.clone();
            s.relations=vec![prefix.clone(),q.relations[stage].clone()];
            s.joins=vec![q.joins[stage-1]];
            s.equalities.clear();s.range_comparisons.clear();s.join_expressions.clear();
            s.join_predicates.clear();
            let bind_stage=|name:&Name|->Result<Name,DatabaseError>{
                let (side,col)=if name.qualifier.is_some(){locate(name)?}else{
                    let mut found=None;
                    for side in 0..=stage{
                        if side<stage&&!visible(side){continue;}
                        if let Some(col)=schemas[side].iter().position(|c|c==&name.column){
                            if found.is_some(){return Err(error("ambiguous stage-local JOIN column"));}
                            found=Some((side,col));
                        }
                    }
                    found.ok_or_else(||error("unknown stage-local JOIN column"))?
                };
                if side>stage||(side<stage&&!visible(side)){return Err(error("JOIN input is not visible at this stage"));}
                if side==stage||stage==1{return Ok(Name{qualifier:Some(aliases[side].clone()),column:schemas[side][col].clone()});}
                Ok(Name{qualifier:Some(prefix.alias.clone()),column:format!("_using_{side}_{col}")})
            };
            for (a,op,b) in &conditions[stage]{
                let (a,b)=(bind_stage(a)?,bind_stage(b)?);
                if *op==Compare::Eq{s.equalities.push((a,b));}else{s.range_comparisons.push((a,*op,b));}
            }
            for mut p in std::mem::take(&mut predicates[stage]){
                if contains_subquery(&p){return Err(error("subquery in stage-local JOIN ON not yet supported"));}
                remap_operand(&mut p,&bind_stage)?;
                s.join_predicates.push((1,p));
            }
            for (mut a,op,mut b) in std::mem::take(&mut expressions[stage]){
                if let (Scalar::Boolean(a),Scalar::Boolean(b))=(&a,&b){
                    if op==Compare::Eq{s.join_predicates.push((1,Scalar::Boolean(a==b)));continue;}
                }
                // Evaluate expressions against the already null-extended
                // prefix, not its original base rows. Constants receive
                // their own fresh stage-local coordinate.
                remap_operand(&mut a,&bind_stage)?;remap_operand(&mut b,&bind_stage)?;
                s.join_expressions.push((1,a,op,b));
            }
            if s.equalities.is_empty()&&s.range_comparisons.is_empty()&&s.join_predicates.is_empty()&&s.join_expressions.is_empty()&&s.joins[0]!=JoinType::Inner{
                s.join_predicates.push((1,Scalar::Boolean(true)));
            }
            s.items.clear();s.aliases.clear();s.distinct_args.clear();
            let mut names=Vec::new();let mut types=Vec::new();
            for side in 0..=stage{
                if !visible(side){continue;}
                for (col,name) in schemas[side].iter().enumerate(){
                    let original=Name{qualifier:Some(aliases[side].clone()),column:name.clone()};
                    let private=format!("_using_{side}_{col}");
                    s.items.push(Item::Column(bind_stage(&original)?));s.aliases.push(Some(private.clone()));
                    s.distinct_args.push(false);names.push(private);types.push(domains[side][col]);
                }
            }
            let ResultSet::Rows{rows,..}=self.select(s)?else{return Err(error("outer JOIN chain requires rows"));};
            // Each prefix is consumed exactly once. Release its private
            // catalog entry as soon as the next stage has completed.
            if stage>1{
                let (name,old)=backups.pop().ok_or_else(||error("missing outer prefix scope"))?;
                if name!=prefix.table||old.is_some(){return Err(error("invalid outer prefix scope"));}
                self.catalog.remove(&name);
            }
            if stage==n-1{return Ok(rows);}
            charge(cells,rows.len().max(1),wide::width(&types))?;
            let entry=self.build_cte(names,types,rows)?;
            let name=temporary_relation_name(&self.catalog,backups.len(),"outer_prefix")?;
            self.catalog.insert(name.clone(),entry);backups.push((name.clone(),None));
            prefix=sql::Relation{table:name.clone(),alias:name,json_source:None,series_source:None,
                unnest_source:None,ppr_source:None,derived:None};
        }
        unreachable!("nonempty outer chain")
    }
    // A chain retains original qualified columns separately from its
    // evolving visible schema. Synthetic FULL keys are ordinary
    // prefix coordinates in subsequent stages, never base-table keys.
    fn using_chain_rows(&mut self,q:&Select,schemas:&[Vec<String>],domains:&[Vec<LogicalType>],
        stages:&[(usize,Vec<String>)],cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)
        ->Result<(Vec<String>,Vec<LogicalType>,Vec<(String,String,LogicalType)>,Vec<Vec<Value>>),DatabaseError>{
        use crate::predicate::Compare;
        use sql::{Name,Scalar,JoinType};
        let n=q.relations.len();
        if !(3..=16).contains(&n)||q.joins.len()!=n-1||q.asof||q.positional{
            return Err(error("unsupported USING JOIN chain"));
        }
        let aliases=q.relations.iter().map(|r|r.alias.clone()).collect::<Vec<_>>();
        if aliases.iter().enumerate().any(|(i,a)|aliases[..i].contains(a)){return Err(error("duplicate relation alias"));}
        let mut using=vec![None;n];
        for (stage,keys) in stages{
            if *stage==0||*stage>=n||using[*stage].replace(keys.as_slice()).is_some(){return Err(error("invalid USING chain stage"));}
        }
        let locate=|name:&Name|->Result<(usize,usize),DatabaseError>{
            let alias=name.qualifier.as_ref().ok_or_else(||error("unqualified extracted JOIN key"))?;
            let side=aliases.iter().position(|a|a==alias).ok_or_else(||error("unknown JOIN qualifier"))?;
            let col=schemas[side].iter().position(|c|c==&name.column).ok_or_else(||error("unknown JOIN column"))?;
            Ok((side,col))
        };
        let mut conditions=vec![Vec::<(Name,Compare,Name)>::new();n];
        for (a,op,b) in q.equalities.iter().map(|(a,b)|(a,Compare::Eq,b))
            .chain(q.range_comparisons.iter().map(|(a,op,b)|(a,*op,b))){
            let (l,_)=locate(a)?;let (r,_)=locate(b)?;
            let stage=l.max(r);
            if l==r||using[stage].is_some(){return Err(error("invalid extracted JOIN chain comparison"));}
            conditions[stage].push((a.clone(),op,b.clone()));
        }
        for (stage,..) in &q.join_expressions{
            if *stage==0||*stage>=n||using[*stage].is_some(){return Err(error("invalid JOIN expression stage"));}
        }
        for (stage,_) in &q.join_predicates{
            if *stage==0||*stage>=n||using[*stage].is_some(){return Err(error("invalid JOIN predicate stage"));}
        }
        fn remap_operand(e:&mut Scalar,bind:&impl Fn(&Name)->Result<Name,DatabaseError>)->Result<(),DatabaseError>{
            match e{
                Scalar::Column(n)=>*n=bind(n)?,
                Scalar::Cast(a,..)|Scalar::Not(a)|Scalar::TemporalPart(_,a,_)=>remap_operand(a,bind)?,
                Scalar::Binary(_,a,b)|Scalar::Logic(_,a,b)|Scalar::TemporalDiff(_,a,b,_)=>{remap_operand(a,bind)?;remap_operand(b,bind)?;}
                Scalar::BinaryCall(crate::blob::Function::Window(_),_)=>return Err(error("window expression in JOIN ON")),
                Scalar::BinaryCall(_,args)|Scalar::ListCall(_,args)|Scalar::TemporalCall(_,args)=>{
                    for a in args{remap_operand(a,bind)?;}
                }
                Scalar::Literal(_)|Scalar::WideLiteral(_)|Scalar::RealLiteral(_)|Scalar::TextLiteral(_)|Scalar::Boolean(_)=>{},
            }
            Ok(())
        }
        let mut names=(0..schemas[0].len()).map(|i|format!("_using_0_{i}")).collect::<Vec<_>>();
        let mut types=domains[0].clone();
        let mut visible=schemas[0].iter().zip(&names).zip(&types)
            .map(|((n,p),&t)|(n.clone(),p.clone(),t)).collect::<Vec<_>>();
        let mut prefix=q.relations[0].clone();
        for stage in 1..n{
            let kind=q.joins[stage-1];
            let mut s=q.clone();
            s.relations=vec![prefix.clone(),q.relations[stage].clone()];
            s.joins=vec![kind];s.using_join=None;s.using_columns.clear();
            s.equalities.clear();s.range_comparisons.clear();s.join_expressions.clear();s.join_predicates.clear();
            s.items.clear();s.aliases.clear();s.distinct_args.clear();
            let left=|i:usize|Name{qualifier:Some(prefix.alias.clone()),
                column:if stage==1{schemas[0][i].clone()}else{names[i].clone()}};
            let right=|i:usize|Name{qualifier:Some(aliases[stage].clone()),column:schemas[stage][i].clone()};
            let left_slot=|p:&str|names.iter().position(|v|v==p).ok_or_else(||error("missing prefix coordinate"));
            let bind_stage=|name:&Name|->Result<Name,DatabaseError>{
                if name.qualifier.is_some(){
                    let (side,col)=locate(name)?;
                    if side==stage{return Ok(right(col));}
                    if side>stage{return Err(error("JOIN input is not yet visible"));}
                    return Ok(left(left_slot(&format!("_using_{side}_{col}"))?));
                }
                let mut found=None;
                for (public,physical,_) in &visible{
                    if public==&name.column{
                        if found.is_some(){return Err(error("ambiguous prefix JOIN column"));}
                        found=Some(left(left_slot(physical)?));
                    }
                }
                for (i,column) in schemas[stage].iter().enumerate(){
                    if column==&name.column{
                        if found.is_some(){return Err(error("ambiguous JOIN column"));}
                        found=Some(right(i));
                    }
                }
                found.ok_or_else(||error("unknown stage-local JOIN column"))
            };
            let mut pairs=Vec::<(usize,usize,usize,LogicalType)>::new();
            if let Some(keys)=using[stage]{
                let keys=if keys.is_empty(){
                    let keys=visible.iter().filter(|(k,_,_)|schemas[stage].contains(k)).map(|(k,_,_)|k.clone()).collect::<Vec<_>>();
                    if keys.is_empty(){return Err(error("No columns found to join on in NATURAL JOIN; use CROSS JOIN"));}
                    keys
                }else{keys.to_vec()};
                if keys.len()>64{return Err(error("USING key limit"));}
                for key in keys{
                    let mut matches=visible.iter().enumerate().filter(|(_,v)|v.0==key);
                    let (vi,(_,physical,ty))=matches.next().ok_or_else(||error(format!("USING column {key} missing on left")))?;
                    if matches.next().is_some(){return Err(error(format!("ambiguous USING column {key} on left")));}
                    let mut right_matches=schemas[stage].iter().enumerate().filter(|(_,v)|**v==key);
                    let (ri,_)=right_matches.next().ok_or_else(||error(format!("USING column {key} missing on right")))?;
                    if right_matches.next().is_some(){return Err(error(format!("ambiguous USING column {key} on right")));}
                    let li=left_slot(physical)?;
                    let common=Self::using_common_type(*ty,domains[stage][ri])?;
                    s.equalities.push((left(li),right(ri)));pairs.push((vi,li,ri,common));
                }
            }else{
                for (a,op,b) in &conditions[stage]{
                    let (a,b)=(bind_stage(a)?,bind_stage(b)?);
                    if *op==Compare::Eq{s.equalities.push((a,b));}else{s.range_comparisons.push((a,*op,b));}
                }
                for (_,p) in q.join_predicates.iter().filter(|(i,_)|*i==stage){
                    let mut p=p.clone();
                    if contains_subquery(&p){return Err(error("subquery in JOIN ON not yet supported"));}
                    remap_operand(&mut p,&bind_stage)?;s.join_predicates.push((1,p));
                }
                for (_,a,op,b) in q.join_expressions.iter().filter(|(i,..)|*i==stage){
                    let (mut a,mut b)=(a.clone(),b.clone());
                    if let (Scalar::Boolean(a),Scalar::Boolean(b))=(&a,&b){
                        if *op==Compare::Eq{s.join_predicates.push((1,Scalar::Boolean(a==b)));continue;}
                    }
                    if contains_subquery(&a)||contains_subquery(&b){return Err(error("subquery in JOIN ON not yet supported"));}
                    remap_operand(&mut a,&bind_stage)?;remap_operand(&mut b,&bind_stage)?;
                    s.join_expressions.push((1,a,*op,b));
                }
                if s.equalities.is_empty()&&s.range_comparisons.is_empty()&&s.join_predicates.is_empty()&&s.join_expressions.is_empty()&&kind!=JoinType::Inner{
                    s.join_predicates.push((1,Scalar::Boolean(true)));
                }
            }
            let left_width=names.len();
            for (i,name) in names.iter().enumerate(){
                s.items.push(Item::Column(left(i)));s.aliases.push(Some(name.clone()));s.distinct_args.push(false);
            }
            if !kind.existence(){
                for i in 0..schemas[stage].len(){
                    s.items.push(Item::Column(right(i)));s.aliases.push(Some(format!("_using_{stage}_{i}")));s.distinct_args.push(false);
                }
            }
            let mut next_types=types.clone();
            if !kind.existence(){next_types.extend_from_slice(&domains[stage]);}
            if kind==JoinType::Full{next_types.extend(pairs.iter().map(|p|p.3));}
            if wide::width(&next_types)>256{return Err(error("USING chain physical schema width limit"));}
            let ResultSet::Rows{mut rows,..}=self.select(s)?else{return Err(error("USING JOIN chain requires rows"));};
            if stage>1{
                let (name,old)=backups.pop().ok_or_else(||error("missing USING prefix scope"))?;
                if name!=prefix.table||old.is_some(){return Err(error("invalid USING prefix scope"));}
                self.catalog.remove(&name);
            }
            if !kind.existence(){
                names.extend((0..schemas[stage].len()).map(|i|format!("_using_{stage}_{i}")));
                for (vi,li,ri,common) in pairs.iter().copied(){
                    if kind==JoinType::Full{
                        let p=format!("_using_merge_{stage}_{vi}");
                        for row in &mut rows{
                            let (v,source)=if row[li]==Value::Null{
                                (row[left_width+ri].clone(),domains[stage][ri])
                            }else{(row[li].clone(),types[li])};
                            row.push(if source==common{v}else{Self::normalize_using_value(v,common)?});
                        }
                        names.push(p.clone());visible[vi].1=p;visible[vi].2=common;
                    }else if kind==JoinType::Right{
                        visible[vi].1=format!("_using_{stage}_{ri}");visible[vi].2=domains[stage][ri];
                    }
                }
                for (i,name) in schemas[stage].iter().enumerate(){
                    if !pairs.iter().any(|p|p.2==i){
                        visible.push((name.clone(),format!("_using_{stage}_{i}"),domains[stage][i]));
                    }
                }
            }
            types=next_types;
            if stage==n-1{return Ok((names,types,visible,rows));}
            charge(cells,rows.len().max(1),wide::width(&types))?;
            let entry=self.build_cte(names.clone(),types.clone(),rows)?;
            let name=temporary_relation_name(&self.catalog,backups.len(),"using_prefix")?;
            self.catalog.insert(name.clone(),entry);backups.push((name.clone(),None));
            prefix=sql::Relation{table:name.clone(),alias:name,json_source:None,series_source:None,
                unnest_source:None,ppr_source:None,derived:None};
        }
        unreachable!("nonempty USING chain")
    }
    fn materialize_full_using(&mut self,s:&mut Select,keys:&[String],cells:&mut usize,
        backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        self.materialize_join_consumer(s,keys,None,false,None,None,cells,backups)
    }
    // The local input crossed with a singleton parameter is a
    // broadcast, not a row-producing join. Keep immutable local
    // column encodings, including disk blocks. Rebase only the
    // parameter's dictionary coordinates onto a copy-on-write directory.
    fn dependent_overlay(&self,q:&Select,names:&[String],types:&[LogicalType],cells:&mut usize)
        ->Result<Option<Entry>,DatabaseError>{
        if q.relations.len()!=2||q.joins.as_slice()!=[sql::JoinType::Inner]||
            q.asof||q.positional||!q.equalities.is_empty()||!q.range_comparisons.is_empty()||
            !q.join_expressions.is_empty()||!q.join_predicates.is_empty(){return Ok(None);}
        let local=&self.catalog[&q.relations[0].table];
        let parameter=&self.catalog[&q.relations[1].table];
        Self::dependent_overlay_entries(local,parameter,names,types,cells)
    }
    fn dependent_overlay_entries(local:&Entry,parameter:&Entry,names:&[String],types:&[LogicalType],cells:&mut usize)
        ->Result<Option<Entry>,DatabaseError>{
        if parameter.rows>1{return Ok(None);}
        let lw=wide::width(&local.types);let pw=wide::width(&parameter.types);
        let width=lw.checked_add(pw).ok_or_else(||error("dependent overlay width overflow"))?;
        if width>256||wide::width(types)!=width||names.len()!=types.len(){return Err(error("dependent overlay schema mismatch"));}
        let mut blocks=Vec::new();let mut rows=0usize;
        let mut dictionary=local.dictionary.clone();
        if parameter.rows==1{
            let mut values=None;
            for b in 0..parameter.table.block_count(){
                let block=parameter.table.block_at(b)?;
                if block.row_count()==0{continue;}
                if block.row_count()!=1||values.is_some(){return Err(error("dependent singleton invariant"));}
                values=Some((0..pw).map(|i|block.column(i).expect("bound parameter lane").get(0)).collect::<Vec<_>>());
            }
            let mut values=values.ok_or_else(||error("missing dependent singleton row"))?;
            for (i,&t) in parameter.types.iter().enumerate(){
                let lane=wide::start(&parameter.types,i);
                let Some(id)=values[lane]else{continue;};
                if t==LogicalType::Varchar{
                    let text=parameter.dictionary.get(id).ok_or_else(||error("invalid dependent text ID"))?;
                    // A saturated shared directory may contain unused
                    // entries. Let the existing dense builder retry.
                    let Ok(id)=dictionary.intern(text)else{return Ok(None);};
                    values[lane]=Some(id);
                }else if t.is_sequence()||t.is_nested()||t.is_map()||matches!(t,LogicalType::Blob|LogicalType::BitString){
                    let bytes=parameter.dictionary.get_blob(id).ok_or_else(||error("invalid dependent binary ID"))?;
                    let Ok(id)=dictionary.intern_blob(bytes)else{return Ok(None);};
                    values[lane]=Some(id);
                }else if !(t.signed()||t.unsigned()||t.is_float()||t.is_decimal()||t.is_temporal()||
                    matches!(t,LogicalType::Boolean|LogicalType::HugeInt|LogicalType::UHugeInt|LogicalType::Uuid)){
                    return Ok(None);
                }
            }
            charge(cells,local.table.block_count().max(1),width)?;
            for b in 0..local.table.block_count(){
                let block=local.table.block_at(b)?;let n=block.row_count();
                let mut columns=(0..lw).map(|i|block.column(i).expect("bound local lane").clone()).collect::<Vec<_>>();
                columns.extend(values.iter().map(|&v|crate::predicate::Column::constant(v,n)));
                blocks.push(PredicateBlock::from_columns(n,columns,cache_limit()).map_err(QueryError::from)?);
                rows=rows.checked_add(n).ok_or_else(||error("dependent overlay row overflow"))?;
            }
            if rows!=local.rows{return Err(error("dependent overlay row count mismatch"));}
        }else{charge(cells,1,width)?;}
        Ok(Some(Entry{names:names.to_vec(),types:types.to_vec(),
            table:crate::query::Table::new(width,blocks)?,rows,dictionary,
            defaults:vec![None;width],not_null:vec![false;types.len()],checks:Vec::new(),keys:Vec::new(),foreign:Vec::new()}))
    }
    fn materialize_join_consumer(&mut self,s:&mut Select,keys:&[String],stages:Option<&[(usize,Vec<String>)]>,local_precedence:bool,
        prepared:Option<(Vec<Vec<String>>,Vec<Vec<LogicalType>>,Vec<Vec<Value>>)>,local_prefix:Option<&Entry>,cells:&mut usize,
        backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        let (schemas,domains,prepared_rows)=if let Some((schemas,domains,rows))=prepared{
            (schemas,domains,Some(rows))
        }else{
            let schemas=s.relations.iter().map(|r|self.catalog.get(&r.table).map(|e|e.names.clone())
                .ok_or_else(||error("unknown materialized JOIN input"))).collect::<Result<Vec<_>,_>>()?;
            let domains=s.relations.iter().map(|r|self.catalog[&r.table].types.clone()).collect::<Vec<_>>();
            (schemas,domains,None)
        };
        let group_all=has_local_group_all_expansion(s);
        let direct_group_all=group_all&&s.joins.iter().all(|j|*j==sql::JoinType::Inner)&&
            s.join_predicates.is_empty()&&s.join_expressions.is_empty();
        let bounded_aggregate=(needs_bounded_join_aggregate(s)||direct_group_all)&&
            stages.is_none()&&prepared_rows.is_none()&&!local_precedence;
        let aliases=s.relations.iter().map(|r|r.alias.clone()).collect::<Vec<_>>();
        let visible=(0..schemas.len()).map(|i|(!group_all&&schemas.len()==2)||i==0||!s.joins[i-1].existence()).collect::<Vec<_>>();
        let mut physical_names=Vec::new();let mut types=Vec::new();
        let mut q=s.clone();q.items.clear();q.aliases.clear();q.distinct_args.clear();
        q.filter=None;q.groups.clear();q.grouping_sets=None;q.having=None;q.qualify=None;
        q.distinct=None;q.order.clear();q.limit=None;q.offset=0;q.set_ops.clear();q.ctes.clear();
        q.using_columns.clear();
        for (side,names) in schemas.iter().enumerate(){
            if !visible[side]{continue;}
            for (i,column) in names.iter().enumerate(){
                let private=format!("_using_{side}_{i}");
                q.items.push(Item::Column(sql::Name{qualifier:Some(aliases[side].clone()),column:column.clone()}));
                q.aliases.push(Some(private.clone()));q.distinct_args.push(false);
                physical_names.push(private);types.push(domains[side][i]);
            }
        }
        let mut merged=Vec::new();
        for (i,key) in keys.iter().enumerate(){
            let l=schemas[0].iter().position(|v|v==key).ok_or_else(||error("missing FULL USING left key"))?;
            let r=schemas[1].iter().position(|v|v==key).ok_or_else(||error("missing FULL USING right key"))?;
            let name=format!("_using_merged_{i}");
            physical_names.push(name.clone());types.push(Self::using_common_type(domains[0][l],domains[1][r])?);
            merged.push((key.clone(),name,l,schemas[0].len()+r));
        }
        let (chain_columns,chain_rows)=if let Some(stages)=stages{
            let (names,domains,columns,rows)=self.using_chain_rows(&q,&schemas,&domains,stages,cells,backups)?;
            physical_names=names;types=domains;
            (Some(columns),Some(rows))
        }else{(None,prepared_rows)};
        if wide::width(&types)>256{return Err(error("FULL USING physical schema width limit"));}
        let private=temporary_relation_name(&self.catalog,backups.len(),"full_using")?;
        let remap=|n:&mut sql::Name|->Result<(),DatabaseError>{
            if n.qualifier.is_none(){
                // In a dependent SELECT, the first input is the
                // local lexical scope, not an ordinary sibling of
                // its outer parameter binding.
                if local_precedence{
                    let mut local=None;
                    for side in 0..schemas.len()-1{
                        if !visible[side]{continue;}
                        for (i,column) in schemas[side].iter().enumerate(){
                            if column==&n.column{
                                if local.is_some(){return Err(error("ambiguous local dependent column"));}
                                local=Some((side,i));
                            }
                        }
                    }
                    if let Some((side,i))=local{
                        n.column=format!("_using_{side}_{i}");n.qualifier=Some(private.clone());return Ok(());
                    }
                }
                if let Some(columns)=&chain_columns{
                    let mut matches=columns.iter().filter(|(name,_,_)|name==&n.column);
                    let (_,name,_)=matches.next().ok_or_else(||error(format!("unknown JOIN column {}",n.column)))?;
                    if matches.next().is_some(){return Err(error(format!("ambiguous JOIN column {}",n.column)));}
                    n.column=name.clone();n.qualifier=Some(private.clone());return Ok(());
                }
                if let Some((_,name,_,_))=merged.iter().find(|(k,_,_,_)|k==&n.column){
                    n.column=name.clone();n.qualifier=Some(private.clone());return Ok(());
                }
            }
            let mut found=None;
            for side in 0..schemas.len(){
                if !visible[side]||n.qualifier.as_ref().is_some_and(|v|v!=&aliases[side]){continue;}
                if let Some(i)=schemas[side].iter().position(|v|v==&n.column){
                    if found.is_some(){return Err(error("ambiguous FULL USING column"));}
                    found=Some(format!("_using_{side}_{i}"));
                }
            }
            n.column=found.ok_or_else(||error(format!("unknown FULL USING column {}",n.column)))?;
            n.qualifier=Some(private.clone());Ok(())
        };
        fn scalar(e:&mut sql::Scalar,remap:&impl Fn(&mut sql::Name)->Result<(),DatabaseError>)->Result<(),DatabaseError>{
            use sql::Scalar::*;
            match e{
                Column(n)=>remap(n)?,
                BinaryCall(_,args)|ListCall(_,args)|TemporalCall(_,args)=>{
                    for a in args{scalar(a,remap)?;}
                }
                Cast(a,..)|Not(a)|TemporalPart(_,a,_)=>scalar(a,remap)?,
                Binary(_,a,b)|Logic(_,a,b)|TemporalDiff(_,a,b,_)=>{scalar(a,remap)?;scalar(b,remap)?;}
                _=>{},
            }
            Ok(())
        }
        fn condition(c:&mut sql::Condition,remap:&impl Fn(&mut sql::Name)->Result<(),DatabaseError>)->Result<(),DatabaseError>{
            use sql::Condition::*;
            match c{
                Compare(n,..)|RealCompare(n,..)|TextCompare(n,..)|IsNull(n)|Truth(n)=>remap(n)?,
                Regex(v)=>remap(&mut v.column)?,Pattern(v)=>remap(&mut v.column)?,
                ColumnCompare(a,_,b)=>{remap(a)?;remap(b)?;}
                And(a,b)|Or(a,b)=>{condition(a,remap)?;condition(b,remap)?;}
                Not(a)=>condition(a,remap)?,
                Constant(_)=>{},
                SubqueryExists(_)|SubqueryCompare(..)=>return Err(error("FULL USING with correlated subquery filter not yet supported")),
            }
            Ok(())
        }
        let mut items=Vec::new();let mut out_aliases=Vec::new();let mut distinct=Vec::new();
        for ((mut item,alias),d) in std::mem::take(&mut s.items).into_iter()
            .zip(std::mem::take(&mut s.aliases)).zip(std::mem::take(&mut s.distinct_args)){
            if matches!(item,Item::Star){
                if let Some(columns)=&chain_columns{
                    for (public,name,_) in columns{
                        items.push(Item::Column(sql::Name{qualifier:Some(private.clone()),column:name.clone()}));
                        out_aliases.push(Some(public.clone()));distinct.push(false);
                    }
                    continue;
                }
                for side in 0..schemas.len(){
                    if !visible[side]{continue;}
                    for (i,column) in schemas[side].iter().enumerate(){
                        if side==1&&keys.contains(column){continue;}
                        let name=merged.iter().find(|(k,_,_,_)|k==column)
                            .map_or_else(||format!("_using_{side}_{i}"),|(_,n,_,_)|n.clone());
                        items.push(Item::Column(sql::Name{qualifier:Some(private.clone()),column:name}));
                        out_aliases.push(Some(column.clone()));distinct.push(false);
                    }
                }
                continue;
            }
            let label=match &mut item{
                Item::Column(n)=>{let label=n.column.clone();remap(n)?;label}
                Item::Aggregate(a,n)=>{
                    let f=match a{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Avg=>"avg",Agg::Min=>"min",Agg::Max=>"max"};
                    let label=format!("{f}({}{})",if d{"DISTINCT "}else{""},n.as_ref().map_or("*",|n|n.column.as_str()));
                    if let Some(n)=n{remap(n)?;}label
                }
                Item::Expression(e)|Item::AggregateExpression(_,e) if contains_subquery(e)=>
                    return Err(error("FULL USING with subquery projection not yet supported")),
                Item::Expression(e)=>{let label=e.label();scalar(e,&remap)?;label}
                Item::AggregateExpression(a,e)=>{
                    let f=match a{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Avg=>"avg",Agg::Min=>"min",Agg::Max=>"max"};
                    let label=format!("{f}({}{})",if d{"DISTINCT "}else{""},e.label());
                    scalar(e,&remap)?;label
                }
                _=>return Err(error("FULL USING specialized text projection not yet supported")),
            };
            items.push(item);out_aliases.push(Some(alias.unwrap_or(label)));distinct.push(d);
        }
        for g in &mut s.groups{
            // The deferred GROUP BY ALL key is a lowering marker,
            // not a reference to any relation or output column.
            if !deferred_group_all_key(g){remap(g)?;}
        }
        if let Some(sets)=&mut s.grouping_sets{
            for set in sets{for g in set{remap(g)?;}}
        }
        if let Some(on)=&mut s.distinct{
            for n in on{remap(n)?;}
        }
        if let Some(c)=&mut s.filter{condition(c,&remap)?;}
        if let Some(h)=&mut s.having{
            let aggregate_names=h.aggregates.iter().map(|(n,_,_)|n.clone()).collect::<Vec<_>>();
            for (_,item,_) in &mut h.aggregates{
                match item{
                    Item::Aggregate(_,Some(n))=>remap(n)?,
                    Item::Aggregate(_,None)=>{},
                    Item::AggregateExpression(_,e) if !contains_subquery(e)=>scalar(e,&remap)?,
                    _=>return Err(error("unsupported HAVING aggregate after JOIN")),
                }
            }
            // HAVING names the projected headings and private aggregate
            // aliases in addition to qualified grouping coordinates.
            // QUALIFY is already defined by the single-input window
            // engine over projected headings, so leave it unchanged.
            let having_name=|n:&mut sql::Name|->Result<(),DatabaseError>{
                if n.qualifier.is_none()&&(aggregate_names.contains(&n.column)||
                    out_aliases.iter().any(|a|a.as_ref()==Some(&n.column))){return Ok(());}
                remap(n)
            };
            condition(&mut h.predicate,&having_name)?;
        }
        for o in &mut s.order{
            if let sql::OrderKey::Column(n)=&mut o.key{
                if n.qualifier.is_some()||!out_aliases.iter().any(|a|a.as_ref()==Some(&n.column)){remap(n)?;}
            }
        }
        let overlay=if local_precedence&&keys.is_empty()&&stages.is_none(){
            if let Some(prefix)=local_prefix{
                let parameter=self.catalog.get(&q.relations.last().ok_or_else(||error("missing dependent parameter"))?.table)
                    .ok_or_else(||error("missing dependent parameter entry"))?;
                if physical_names.get(..prefix.names.len())!=Some(prefix.names.as_slice())||
                    types.get(..prefix.types.len())!=Some(prefix.types.as_slice()){
                    return Err(error("dependent prefix schema mismatch"));
                }
                Self::dependent_overlay_entries(prefix,parameter,&physical_names,&types,cells)?
            }else{self.dependent_overlay(&q,&physical_names,&types,cells)?}
        }else{None};
        let entry=if let Some(entry)=overlay{entry}else{
        let mut rows=if let Some(rows)=chain_rows{
            charge(cells,rows.len().max(1),wide::width(&types))?;
            rows
        }else if s.positional{
            // The physical scan preserves input order. Do not push
            // predicates or LIMIT below pairing: either changes ordinals.
            let count=self.catalog[&s.relations[0].table].rows.max(self.catalog[&s.relations[1].table].rows);
            if count>self.limits.max_result_rows{return Err(QueryError::JoinOutputLimit.into());}
            charge(cells,count.max(1),wide::width(&types))?;
            let left_width=schemas[0].len();
            let right_width=schemas[1].len();
            let mut rows=vec![vec![Value::Null;left_width+right_width];count];
            for side in 0..2{
                let entry=&self.catalog[&s.relations[side].table];
                let mut table=entry.table.query_view(cache_limit())?;
                let mut ordinal=0usize;
                let start=if side==0{0}else{left_width};
                table.visit_indexed(None,|_,block,selection|{
                    for row in selection.rows(){
                        let dst=rows.get_mut(ordinal).ok_or(QueryError::InvalidBindings)?;
                        for (i,&ty) in entry.types.iter().enumerate(){
                            dst[start+i]=super::wide_select::read_value_at(block,ty,&entry.dictionary,wide::start(&entry.types,i),row);
                        }
                        ordinal=ordinal.checked_add(1).ok_or(QueryError::Overflow)?;
                    }
                    Ok(())
                })?;
                if ordinal!=entry.rows{return Err(error("POSITIONAL row count mismatch"));}
            }
            rows
        }else{
            // Project pure INNER fallback directly rather than
            // materializing all intermediate join prefixes.
            let rows=if schemas.len()>2&&!bounded_aggregate{self.outer_chain_rows(q,&schemas,&domains,cells,backups)?}
                else{let ResultSet::Rows{rows,..}=self.select(q)?else{return Err(error("FULL USING requires row result"));};rows};
            charge(cells,rows.len().max(1),wide::width(&types))?;
            rows
        };
        let merged_start=schemas.iter().map(Vec::len).sum::<usize>();
        for row in &mut rows{
            for (i,(_,_,l,r)) in merged.iter().enumerate(){
                let (v,source)=if row[*l]==Value::Null{(row[*r].clone(),types[*r])}
                    else{(row[*l].clone(),types[*l])};
                let target=types[merged_start+i];
                row.push(if source==target{v}else{Self::normalize_using_value(v,target)?});
            }
        }
        self.build_cte(physical_names,types,rows)?
        };
        self.catalog.insert(private.clone(),entry);backups.push((private.clone(),None));
        s.relations=vec![sql::Relation{table:private.clone(),alias:private,json_source:None,series_source:None,
            unnest_source:None,ppr_source:None,derived:None}];
        s.items=items;s.aliases=out_aliases;s.distinct_args=distinct;
        s.joins.clear();s.equalities.clear();s.range_comparisons.clear();s.join_predicates.clear();s.join_expressions.clear();
        s.using_columns.clear();s.positional=false;
        Ok(())
    }
    fn materialize_join_expressions(&mut self,s:&mut Select,cells:&mut usize,
        backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        if !s.join_expressions.is_empty(){
            let schemas=s.relations.iter().map(|r|self.catalog.get(&r.table)
                .map(|e|e.names.clone()).ok_or_else(||error("unknown computed JOIN input")))
                .collect::<Result<Vec<_>,_>>()?;
            let mut keys=vec![Vec::<(String,sql::Scalar)>::new();s.relations.len()];
            let aliases=s.relations.iter().map(|r|r.alias.clone()).collect::<Vec<_>>();
            let mut bind_key=|expr:sql::Scalar,side:usize|->Result<sql::Name,DatabaseError>{
                if let sql::Scalar::Column(n)=&expr{return Ok(n.clone());}
                let alias=aliases[side].clone();
                let mut name=format!("\0.join_key_{}",keys[side].len());
                while schemas[side].contains(&name)||keys[side].iter().any(|(n,_)|n==&name){name.push('_');}
                keys[side].push((name.clone(),expr));
                Ok(sql::Name{qualifier:Some(alias),column:name})
            };
            for (stage,a,op,b) in std::mem::take(&mut s.join_expressions){
                if stage==0||stage>=aliases.len(){return Err(error("invalid computed JOIN stage"));}
                let side=|e:&sql::Scalar|->Result<Option<usize>,DatabaseError>{
                    sql::join_operand_alias(e).map_err(DatabaseError::Sql)?.map(|q|
                        aliases[..=stage].iter().position(|a|a==q).ok_or_else(||error("unknown computed JOIN alias"))).transpose()
                };
                let (l,r)=match (side(&a)?,side(&b)?){
                    (Some(l),Some(r))=>(l,r),
                    (Some(l),None)=>(l,if l==stage{stage-1}else{stage}),
                    (None,Some(r))=>(if r==stage{stage-1}else{stage},r),
                    (None,None)=>(stage-1,stage),
                };
                if l==r||l.max(r)!=stage{return Err(error("invalid computed JOIN input pairing"));}
                let a=bind_key(a,l)?;let b=bind_key(b,r)?;
                if op==crate::predicate::Compare::Eq{s.equalities.push((a,b));}
                else{s.range_comparisons.push((a,op,b));}
            }
            drop(bind_key);
            for (side,keys) in keys.into_iter().enumerate(){
                if keys.is_empty(){continue;}
                let r=&s.relations[side];
                let old=&self.catalog[&r.table];
                let entry=super::typed_arithmetic::computed_join_entry(old,&r.alias,&keys,|rows,width|charge(cells,rows,width))?;
                let name=temporary_relation_name(&self.catalog,backups.len(),"computed_join")?;
                self.catalog.insert(name.clone(),entry);backups.push((name.clone(),None));
                s.relations[side].table=name;
            }
            // Star must expose the pre-overlay schemas. SEMI/ANTI still
            // expose only the left input. ORDER BY ALL sees only outputs.
            let visible=if s.joins.first().is_some_and(|j|j.existence()){1}else{s.relations.len()};
            let mut items=Vec::new();let mut aliases=Vec::new();let mut distinct=Vec::new();
            for ((item,alias),d) in std::mem::take(&mut s.items).into_iter()
                .zip(std::mem::take(&mut s.aliases)).zip(std::mem::take(&mut s.distinct_args)){
                if matches!(item,Item::Star){
                    for (side,names) in schemas.iter().take(visible).enumerate(){
                        for column in names{
                            items.push(Item::Column(sql::Name{qualifier:Some(s.relations[side].alias.clone()),column:column.clone()}));
                            aliases.push(None);distinct.push(false);
                        }
                    }
                }else{items.push(item);aliases.push(alias);distinct.push(d);}
            }
            s.items=items;s.aliases=aliases;s.distinct_args=distinct;
        }
        for (_,rhs) in &mut s.set_ops{self.materialize_join_expressions(rhs,cells,backups)?;}
        Ok(())
    }
    // Prove the parameter support for a conservative deterministic
    // subset. Unknown expression forms fail closed: per-row evaluation
    // is retained for volatile calls, windows, and other operators.
    fn lateral_local_visible(query:&Select,side:usize)->bool{
        side==0||!query.joins[side-1].existence()
    }
    // Local scope has lexical priority. A hidden or unknown qualified
    // local column must not accidentally resolve in the outer scope.
    fn lateral_local_name(query:&Select,schemas:&[Vec<String>],name:&sql::Name)->Result<bool,DatabaseError>{
        let mut count=0usize;
        let mut qualified=false;
        for (side,relation) in query.relations.iter().enumerate(){
            if let Some(alias)=&name.qualifier{
                if alias!=&relation.alias{continue;}
                qualified=true;
            }
            if !Self::lateral_local_visible(query,side){continue;}
            count+=schemas[side].iter().filter(|n|*n==&name.column).count();
        }
        if count>1{return Err(error("ambiguous local LATERAL column"));}
        if count==0&&qualified{return Err(error("unknown or hidden local LATERAL column"));}
        Ok(count==1)
    }
    // A reusable local prefix must be independent of outer parameters
    // and deterministic. Check each ON expression in its own lexical
    // stage, including the current SEMI/ANTI right input, but excluding
    // hidden right inputs of preceding existence joins.
    fn local_on_is_deterministic(query:&Select,schemas:&[Vec<String>])->bool{
        Self::deterministic_on_dependencies(query,schemas,|_|false)
    }
    fn deterministic_on_dependencies(query:&Select,schemas:&[Vec<String>],mut outer:impl FnMut(&sql::Name)->bool)->bool{
        use sql::Scalar as S;
        if schemas.len()!=query.relations.len()||query.joins.len()+1!=schemas.len(){return false;}
        let local=|n:&sql::Name,stage:usize|->bool{
            if stage==0||stage>=schemas.len(){return false;}
            let mut count=0usize;
            for side in 0..=stage{
                if side<stage&&!Self::lateral_local_visible(query,side){continue;}
                if n.qualifier.as_ref().is_some_and(|a|a!=&query.relations[side].alias){continue;}
                count+=schemas[side].iter().filter(|c|*c==&n.column).count();
            }
            count==1
        };
        fn deterministic(e:&S,local:&mut impl FnMut(&sql::Name)->bool)->bool{
            match e{
                S::Column(n)=>local(n),
                S::Literal(_)|S::WideLiteral(_)|S::RealLiteral(_)|S::TextLiteral(_)|S::Boolean(_)=>true,
                S::Cast(a,..)|S::Not(a)|S::TemporalPart(_,a,_)=>deterministic(a,local),
                S::Binary(_,a,b)|S::Logic(_,a,b)|S::TemporalDiff(_,a,b,_)=>deterministic(a,local)&&deterministic(b,local),
                S::ListCall(crate::list::Function::Comparison(_),args) if args.len()==2=>args.iter().all(|a|deterministic(a,local)),
                S::ListCall(crate::list::Function::IsNull(_),args) if args.len()==1=>args.iter().all(|a|deterministic(a,local)),
                S::BinaryCall(crate::blob::Function::DistinctFrom(_),args) if args.len()==2=>args.iter().all(|a|deterministic(a,local)),
                _=>false,
            }
        }
        let side=|n:&sql::Name|query.relations.iter().position(|r|n.qualifier.as_ref()==Some(&r.alias));
        let pair=|a:&sql::Name,b:&sql::Name|match(side(a),side(b)){
            (Some(l),Some(r)) if l!=r=>local(a,l.max(r))&&local(b,l.max(r)),
            _=>false,
        };
        if !query.equalities.iter().all(|(a,b)|pair(a,b))||
            !query.range_comparisons.iter().all(|(a,_,b)|pair(a,b)){return false;}
        // Only explicitly qualified outer references are admitted
        // in ON; never resolve a hidden or later local alias as outer.
        let mut bind=|n:&sql::Name,stage:usize|local(n,stage)||
            (n.qualifier.as_ref().is_some_and(|q|!query.relations.iter().any(|r|&r.alias==q))&&outer(n));
        for (stage,a,_,b) in &query.join_expressions{
            if *stage==0||*stage>=schemas.len()||
                !deterministic(a,&mut |n|bind(n,*stage))||!deterministic(b,&mut |n|bind(n,*stage)){return false;}
        }
        for (stage,e) in &query.join_predicates{
            if *stage==0||*stage>=schemas.len()||!deterministic(e,&mut |n|bind(n,*stage)){return false;}
        }
        true
    }
    fn lateral_support(query:&Select,outer:&str,outer_names:&[String],local_schemas:&[Vec<String>])
        ->Option<Vec<usize>>{
        use sql::{Condition as C,Scalar as S};
        // Grouping coordinates and HAVING are analyzed below. Keep
        // QUALIFY, DISTINCT ON and unclassified expression calls out
        // of the deterministic support proof.
        if query.qualify.is_some()||query.distinct.as_ref().is_some_and(|v|!v.is_empty()){
            return None;
        }
        let mut support=BTreeSet::new();
        if !Self::deterministic_on_dependencies(query,local_schemas,|n|{
            if n.qualifier.as_deref()!=Some(outer){return false;}
            if let Some(i)=outer_names.iter().position(|v|v==&n.column){support.insert(i);true}else{false}
        }){return None;}
        let mut name=|n:&sql::Name|->Option<()>{
            if Self::lateral_local_name(query,local_schemas,n).ok()?{return Some(());}
            if n.qualifier.as_deref().is_some_and(|q|q!=outer){return None;}
            support.insert(outer_names.iter().position(|v|v==&n.column)?);
            Some(())
        };
        fn scalar(e:&S,visit:&mut impl FnMut(&sql::Name)->Option<()>)->Option<()>{
            match e{
                S::Column(n)=>visit(n),
                S::Literal(_)|S::WideLiteral(_)|S::RealLiteral(_)|S::TextLiteral(_)|S::Boolean(_)=>Some(()),
                S::Cast(a,..)|S::Not(a)|S::TemporalPart(_,a,_)=>scalar(a,visit),
                S::Binary(_,a,b)|S::Logic(_,a,b)|S::TemporalDiff(_,a,b,_)=>{
                    scalar(a,visit)?;scalar(b,visit)
                }
                S::ListCall(crate::list::Function::Comparison(_),args) if args.len()==2=>{
                    scalar(&args[0],visit)?;scalar(&args[1],visit)
                }
                S::ListCall(crate::list::Function::IsNull(_),args) if args.len()==1=>scalar(&args[0],visit),
                _=>None,
            }
        }
        fn condition(c:&C,visit:&mut impl FnMut(&sql::Name)->Option<()>)->Option<()>{
            match c{
                C::Compare(n,..)|C::RealCompare(n,..)|C::TextCompare(n,..)|C::IsNull(n)|C::Truth(n)=>visit(n),
                C::ColumnCompare(a,_,b)=>{visit(a)?;visit(b)},
                C::Constant(_)=>Some(()),
                C::And(a,b)|C::Or(a,b)=>{condition(a,visit)?;condition(b,visit)},
                C::Not(a)=>condition(a,visit),
                _=>None,
            }
        }
        for item in &query.items{
            match item{
                Item::Star if local_schemas.iter().enumerate().any(|(i,n)|Self::lateral_local_visible(query,i)&&!n.is_empty())=>{},
                Item::Column(n)|Item::Aggregate(_,Some(n))=>name(n)?,
                Item::Aggregate(_,None)=>{},
                Item::Expression(e)|Item::AggregateExpression(_,e)=>scalar(e,&mut name)?,
                _=>return None,
            }
        }
        if let Some(c)=&query.filter{condition(c,&mut name)?;}
        for g in &query.groups{name(g)?;}
        if let Some(sets)=&query.grouping_sets{
            for set in sets{for g in set{name(g)?;}}
        }
        if let Some(h)=&query.having{
            // Hidden aggregates may depend on outer columns not used
            // by the SELECT list. Include their operands before
            // resolving references to projected and aggregate aliases.
            for (_,item,_) in &h.aggregates{
                match item{
                    Item::Aggregate(_,Some(n))=>name(n)?,
                    Item::Aggregate(_,None)=>{},
                    Item::AggregateExpression(_,e)=>scalar(e,&mut name)?,
                    _=>return None,
                }
            }
            condition(&h.predicate,&mut |n|{
                if n.qualifier.is_none()&&(query.aliases.iter().any(|a|a.as_ref()==Some(&n.column))||
                    h.aggregates.iter().any(|(a,_,_)|a==&n.column)){Some(())}
                else{name(n)}
            })?;
        }
        for order in &query.order{
            if let sql::OrderKey::Column(n)=&order.key{
                if n.qualifier.is_none()&&query.aliases.iter().any(|a|a.as_ref()==Some(&n.column)){continue;}
                name(n)?;
            }
        }
        drop(name);
        Some(support.into_iter().collect())
    }
    // Materialize the parameter-independent local JOIN only once.
    // Admission proves stage-local binding and deterministic ON
    // expressions. The consumer keeps its original lexical schema.
    fn dependent_local_prefix(&mut self,inner:&Select,cells:&mut usize)->Result<Option<Entry>,DatabaseError>{
        if inner.relations.len()<2||inner.using_join.is_some()||inner.asof||inner.positional{return Ok(None);}
        let schemas=inner.relations.iter().map(|r|self.catalog.get(&r.table).map(|e|e.names.clone())
            .ok_or_else(||error("unknown local prefix input"))).collect::<Result<Vec<_>,_>>()?;
        if !Self::local_on_is_deterministic(inner,&schemas){return Ok(None);}
        let domains=inner.relations.iter().map(|r|self.catalog[&r.table].types.clone()).collect::<Vec<_>>();
        let mut q=inner.clone();
        q.items.clear();q.aliases.clear();q.distinct_args.clear();
        q.filter=None;q.groups.clear();q.grouping_sets=None;q.having=None;q.qualify=None;
        q.distinct=None;q.order.clear();q.limit=None;q.offset=0;q.set_ops.clear();q.ctes.clear();
        let mut names=Vec::new();let mut types=Vec::new();
        for (side,columns) in schemas.iter().enumerate(){
            if !Self::lateral_local_visible(inner,side){continue;}
            for (col,name) in columns.iter().enumerate(){
                let physical=format!("_using_{side}_{col}");
                q.items.push(Item::Column(sql::Name{qualifier:Some(inner.relations[side].alias.clone()),column:name.clone()}));
                q.aliases.push(Some(physical.clone()));q.distinct_args.push(false);
                names.push(physical);types.push(domains[side][col]);
            }
        }
        let mut scope=Vec::new();
        let result=if q.relations.len()>2{self.outer_chain_rows(q,&schemas,&domains,cells,&mut scope)}
            else{self.select(q).and_then(|r|match r{
                ResultSet::Rows{rows,..}=>Ok(rows),_=>Err(error("dependent prefix requires rows"))
            })};
        for (name,old) in scope.into_iter().rev(){
            self.catalog.remove(&name);if let Some(old)=old{self.catalog.insert(name,old);}
        }
        let rows=result?;
        charge(cells,rows.len().max(1),wide::width(&types))?;
        self.build_cte(names,types,rows).map(Some)
    }
    // Substitute explicitly qualified outer parameters into the inner
    // ON tree before joining the local relations. A constant is not
    // subject to RIGHT/FULL null extension of any local relation.
    // The stored logical type is retained, including typed NULL.
    fn bind_dependent_on(query:&mut Select,outer:&str,names:&[String],types:&[LogicalType],
        values:Option<&[Value]>)->Result<(),DatabaseError>{
        use sql::Scalar as S;
        fn literal(v:&Value,t:LogicalType)->Result<S,DatabaseError>{
            let raw=match v{
                Value::Null=>S::Literal(None),
                Value::Integer(n)=>if let Ok(n)=i64::try_from(*n){S::Literal(Some(n))}
                    else{S::WideLiteral(wide::Integer::Signed(*n))},
                Value::Unsigned(n)|Value::Count(n)=>S::WideLiteral(wide::Integer::Unsigned(*n)),
                Value::Boolean(v)=>return Ok(S::Boolean(*v)),
                Value::Text(v) if t==LogicalType::Varchar=>return Ok(S::TextLiteral(v.to_string())),
                Value::Decimal(d)=>S::RealLiteral(d.to_string()),
                Value::Date(d)=>S::TextLiteral(crate::temporal::format_date(*d)),
                Value::Time(n)=>S::TextLiteral(crate::temporal::format_time(*n)),
                Value::Timestamp(n)|Value::TimestampS(n)|Value::TimestampMs(n)|Value::TimestampNs(n)=>
                    S::TextLiteral(crate::temporal::format_precise_timestamp(t,*n)),
                Value::TimestampTz(n)=>S::TextLiteral(crate::temporal::format_timestamp_tz(*n)),
                Value::TimeTz(n)=>S::TextLiteral(crate::temporal::format_time_tz(*n)),
                Value::Interval(v)=>S::TextLiteral(v.format()),
                Value::Uuid(v)=>S::TextLiteral(crate::uuid::format(*v)),
                _=>return Err(error("unsupported dependent ON parameter type")),
            };
            Ok(S::Cast(Box::new(raw),t,false))
        }
        fn rewrite(e:&mut S,bind:&impl Fn(&sql::Name)->Result<Option<S>,DatabaseError>)->Result<(),DatabaseError>{
            match e{
                S::Column(n)=>{if let Some(v)=bind(n)?{*e=v;}},
                S::Cast(a,..)|S::Not(a)|S::TemporalPart(_,a,_)=>rewrite(a,bind)?,
                S::Binary(_,a,b)|S::Logic(_,a,b)|S::TemporalDiff(_,a,b,_)=>{rewrite(a,bind)?;rewrite(b,bind)?;},
                S::BinaryCall(_,args)|S::ListCall(_,args)|S::TemporalCall(_,args)=>{
                    for a in args{rewrite(a,bind)?;}
                }
                _=>{},
            }
            Ok(())
        }
        let bind=|n:&sql::Name|->Result<Option<S>,DatabaseError>{
            if n.qualifier.as_deref()!=Some(outer){return Ok(None);}
            let i=names.iter().position(|v|v==&n.column).ok_or_else(||error("unknown dependent ON parameter"))?;
            let ty=*types.get(i).ok_or_else(||error("dependent ON schema mismatch"))?;
            let v=if let Some(values)=values{values.get(i).ok_or_else(||error("dependent ON row mismatch"))?}else{&Value::Null};
            literal(v,ty).map(Some)
        };
        for (_,e) in &mut query.join_predicates{
            if contains_subquery(e){return Err(error("subquery in dependent JOIN ON not yet supported"));}
            rewrite(e,&bind)?;
        }
        for (_,a,_,b) in &mut query.join_expressions{rewrite(a,&bind)?;rewrite(b,&bind)?;}
        Ok(())
    }
    // Explicit qualified captures in a direct query block. Local
    // aliases shadow the enclosing parameter. Opaque nested SQL is
    // deliberately not inspected here; each child binds separately.
    fn qualified_parameter_capture(q:&Select,outer:&str)->bool{
        use sql::{Condition as C,Scalar as S};
        let name=|n:&sql::Name|n.qualifier.as_deref()==Some(outer);
        fn scalar(e:&S,n:&impl Fn(&sql::Name)->bool)->bool{
            match e{
                S::Column(v)=>n(v),
                S::Cast(a,..)|S::Not(a)|S::TemporalPart(_,a,_)=>scalar(a,n),
                S::Binary(_,a,b)|S::Logic(_,a,b)|S::TemporalDiff(_,a,b,_)=>scalar(a,n)||scalar(b,n),
                S::BinaryCall(_,args)|S::ListCall(_,args)|S::TemporalCall(_,args)=>args.iter().any(|a|scalar(a,n)),
                _=>false,
            }
        }
        fn condition(e:&C,n:&impl Fn(&sql::Name)->bool)->bool{
            match e{
                C::Compare(v,..)|C::RealCompare(v,..)|C::TextCompare(v,..)|C::IsNull(v)|C::Truth(v)|C::SubqueryCompare(v,..)=>n(v),
                C::Regex(v)=>n(&v.column),C::Pattern(v)=>n(&v.column),
                C::ColumnCompare(a,_,b)=>n(a)||n(b),
                C::And(a,b)|C::Or(a,b)=>condition(a,n)||condition(b,n),
                C::Not(a)=>condition(a,n),
                _=>false,
            }
        }
        fn item(i:&Item,n:&impl Fn(&sql::Name)->bool)->bool{
            match i{
                Item::Column(v)|Item::Aggregate(_,Some(v))=>n(v),
                Item::Regex(v)=>n(&v.column),Item::TextTransform(v)=>n(&v.column),Item::Pattern(v)=>n(&v.column),
                Item::Expression(e)|Item::AggregateExpression(_,e)=>scalar(e,n),
                _=>false,
            }
        }
        let direct=!q.relations.iter().any(|r|r.alias==outer)&&(
            q.items.iter().any(|i|item(i,&name))||
            q.filter.as_ref().is_some_and(|p|condition(p,&name))||
            q.groups.iter().any(&name)||
            q.grouping_sets.as_ref().is_some_and(|sets|sets.iter().flatten().any(&name))||
            q.distinct.as_ref().is_some_and(|on|on.iter().any(&name))||
            q.having.as_ref().is_some_and(|h|condition(&h.predicate,&name)||h.aggregates.iter().any(|(_,i,_)|item(i,&name)))||
            q.qualify.as_ref().is_some_and(|p|condition(p,&name))||
            q.order.iter().any(|o|matches!(&o.key,sql::OrderKey::Column(n) if name(n)))||
            q.equalities.iter().any(|(a,b)|name(a)||name(b))||
            q.range_comparisons.iter().any(|(a,_,b)|name(a)||name(b))||
            q.join_expressions.iter().any(|(_,a,_,b)|scalar(a,&name)||scalar(b,&name))||
            q.join_predicates.iter().any(|(_,p)|scalar(p,&name)));
        direct||q.set_ops.iter().any(|(_,rhs)|Self::qualified_parameter_capture(rhs,outer))
    }
    fn source_parameter_capture(q:&Select,outer:&str)->bool{
        if q.relations.iter().any(|r|r.alias==outer){return false;}
        let sole=q.relations.len()==1;
        let argument=|n:&sql::Name|Self::dependent_source_argument(n,outer,sole);
        q.relations.iter().any(|r|
            r.series_source.as_ref().is_some_and(|s|s.input_columns.iter().flatten().any(&argument))||
            r.unnest_source.as_ref().is_some_and(|s|Self::expansion_has_capture(&s.input,outer,sole))||
            r.json_source.as_ref().is_some_and(|s|[&s.document,&s.path].iter().any(|a|
                matches!(a,sql::JsonArgument::Column(n) if argument(n)))))
    }
    fn lexical_parameter_capture(q:&Select,outer:&str)->bool{
        Self::qualified_parameter_capture(q,outer)||Self::source_parameter_capture(q,outer)||
            q.ctes.iter().any(|c|Self::lexical_parameter_capture(&c.source,outer))||
            q.set_ops.iter().any(|(_,rhs)|Self::lexical_parameter_capture(rhs,outer))
    }
    // FROM-function arguments cannot see the function's own output.
    fn visit_expansion_columns(e:&mut sql::Scalar,visit:&mut impl FnMut(&mut sql::Name)->Result<(),DatabaseError>)->Result<(),DatabaseError>{
        use sql::Scalar::*;
        match e{
            Column(n)=>visit(n)?,
            BinaryCall(_,args)|ListCall(_,args)|TemporalCall(_,args)=>for a in args{Self::visit_expansion_columns(a,visit)?;},
            Cast(a,..)|Not(a)|TemporalPart(_,a,_)=>Self::visit_expansion_columns(a,visit)?,
            Binary(_,a,b)|Logic(_,a,b)|TemporalDiff(_,a,b,_)=>{
                Self::visit_expansion_columns(a,visit)?;Self::visit_expansion_columns(b,visit)?;
            }
            Literal(_)|WideLiteral(_)|RealLiteral(_)|TextLiteral(_)|Boolean(_)=>{},
        }
        Ok(())
    }
    fn expansion_has_capture(e:&sql::Scalar,outer:&str,sole:bool)->bool{
        use sql::Scalar::*;
        match e{
            Column(n)=>Self::dependent_source_argument(n,outer,sole),
            BinaryCall(_,args)|ListCall(_,args)|TemporalCall(_,args)=>args.iter().any(|a|Self::expansion_has_capture(a,outer,sole)),
            Cast(a,..)|Not(a)|TemporalPart(_,a,_)=>Self::expansion_has_capture(a,outer,sole),
            Binary(_,a,b)|Logic(_,a,b)|TemporalDiff(_,a,b,_)=>Self::expansion_has_capture(a,outer,sole)||Self::expansion_has_capture(b,outer,sole),
            Literal(_)|WideLiteral(_)|RealLiteral(_)|TextLiteral(_)|Boolean(_)=>false,
        }
    }
    // Parenthesized operands retain their own AST and ordering
    // boundary. Inspect ordinary derived scopes without treating
    // nested LATERAL sibling bindings as captures of this parameter.
    fn deep_parameter_capture(&self,q:&Select,outer:&str,depth:usize)->Result<bool,DatabaseError>{
        if depth>16{return Err(error("dependent capture nesting limit"));}
        if Self::lexical_parameter_capture(q,outer){return Ok(true);}
        for c in &q.ctes{
            if self.deep_parameter_capture(&c.source,outer,depth+1)?{return Ok(true);}
        }
        for (_,rhs) in &q.set_ops{
            if self.deep_parameter_capture(rhs,outer,depth+1)?{return Ok(true);}
        }
        if !q.relations.iter().any(|r|r.alias==outer){
            for r in &q.relations{
                if let Some(d)=&r.derived{
                    if !d.lateral&&self.deep_parameter_capture(&parse_subquery(self,&d.query)?,outer,depth+1)?{return Ok(true);}
                }
            }
        }
        Ok(false)
    }
    fn dependent_dynamic_layout(q:&Select)->bool{
        !q.ctes.is_empty()||q.relations.iter().any(|r|r.derived.is_some()||
            (r.alias!="\0.scalar_unit"&&r.series_source.is_some())||r.unnest_source.is_some()||r.json_source.is_some())||
            q.set_ops.iter().any(|(_,rhs)|Self::dependent_dynamic_layout(rhs))
    }
    // Arguments are bound before a table function creates its output.
    // In a sole FROM source no local preceding binding exists.
    fn dependent_source_argument(n:&sql::Name,outer:&str,sole:bool)->bool{
        match n.qualifier.as_deref(){Some(q)=>q==outer,None=>sole}
    }
    // A single affine source has a statically known schema even
    // when its cardinality depends on the parameter. Include every
    // argument in the support proof, not just projected columns.
    fn dependent_series_support(q:&Select,outer:&str,names:&[String])->Option<Vec<usize>>{
        if q.relations.len()!=1||!q.ctes.is_empty()||!q.set_ops.is_empty(){return None;}
        let relation=&q.relations[0];
        if relation.alias==outer||relation.alias=="\0.scalar_unit"{return None;}
        let source=relation.series_source.as_ref()?;
        let mut columns=vec![if source.inclusive{"generate_series".to_owned()}else{"range".to_owned()}];
        if source.ordinality{columns.push("ordinality".into());}
        if let Some(aliases)=&source.columns{
            if aliases.len()>columns.len(){return None;}
            for (dst,src) in columns.iter_mut().zip(aliases){*dst=src.clone();}
        }
        if columns.iter().collect::<BTreeSet<_>>().len()!=columns.len(){return None;}
        let mut support=Self::lateral_support(q,outer,names,&[columns])?;
        for n in source.input_columns.iter().flatten(){
            if !Self::dependent_source_argument(n,outer,true){return None;}
            support.push(names.iter().position(|v|v==&n.column)?);
        }
        support.sort_unstable();support.dedup();
        Some(support)
    }
    // Resolve only explicitly qualified enclosing series arguments.
    // The usual series codec still performs cardinality, overflow,
    // step and ordinality checks, retaining compressed affine blocks.
    fn materialize_dependent_series(&mut self,q:&mut Select,capture:DependentBinding<'_>,
        cells:&mut usize,scope:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        let (parameter,names,types,row)=capture;
        let shadowed=q.relations.iter().any(|r|r.alias==parameter.alias);
        let sole=q.relations.len()==1;
        for relation in &mut q.relations{
            if relation.alias=="\0.scalar_unit"{continue;}
            let Some(mut source)=relation.series_source.take()else{continue;};
            if source.args.len()!=source.input_columns.len(){return Err(error("dependent series argument width mismatch"));}
            for (arg,binding) in source.args.iter_mut().zip(&mut source.input_columns){
                let Some(n)=binding.take()else{continue;};
                if shadowed||!Self::dependent_source_argument(&n,&parameter.alias,sole){
                    return Err(error("ambiguous dependent series argument or unknown qualifier"));
                }
                let i=names.iter().position(|v|v==&n.column).ok_or_else(||error("unknown dependent series parameter"))?;
                let t=*types.get(i).ok_or_else(||error("dependent series schema mismatch"))?;
                if !matches!(t,LogicalType::TinyInt|LogicalType::SmallInt|LogicalType::Integer|LogicalType::BigInt|
                    LogicalType::UTinyInt|LogicalType::USmallInt|LogicalType::UInteger|LogicalType::UBigInt){
                    return Err(error("dependent series argument requires integer type"));
                }
                *arg=match row.and_then(|r|r.get(i)){
                    None|Some(Value::Null)=>None,
                    Some(Value::Integer(v))=>Some(i64::try_from(*v).map_err(|_|error("dependent series BIGINT overflow"))?),
                    Some(Value::Unsigned(v))=>Some(i64::try_from(*v).map_err(|_|error("dependent series BIGINT overflow"))?),
                    _=>return Err(error("invalid dependent series parameter value")),
                };
            }
            let entry=self.series_relation(source,cells)?;
            let name=temporary_relation_name(&self.catalog,scope.len(),"dependent_series")?;
            self.catalog.insert(name.clone(),entry);relation.table=name.clone();scope.push((name,None));
        }
        Ok(())
    }
    // Deterministic list construction may be quotiented by its input
    // coordinates. Restrict calls to explicitly classified pure
    // operations; unclassified functions remain on the fallback.
    fn deterministic_expansion_input(e:&sql::Scalar,bind:&mut impl FnMut(&sql::Name)->Option<LogicalType>)->Option<()>{
        use sql::Scalar as S;
        use crate::list::Function as F;
        match e{
            S::Column(n)=>{bind(n)?;},
            S::Literal(_)|S::WideLiteral(_)|S::RealLiteral(_)|S::TextLiteral(_)|S::Boolean(_)=>{},
            S::Cast(a,..)|S::Not(a)=>Self::deterministic_expansion_input(a,bind)?,
            S::Binary(_,a,b)|S::Logic(_,a,b)=>{
                Self::deterministic_expansion_input(a,bind)?;
                Self::deterministic_expansion_input(b,bind)?;
            }
            S::ListCall(f,args) if matches!(f,F::ListValue|F::ArrayValue|F::Append|F::Prepend|
                F::Concat|F::StrictConcat|F::Slice|F::Range|F::GenerateSeries|F::Comparison(_)|F::IsNull(_))=>{
                for a in args{Self::deterministic_expansion_input(a,bind)?;}
            }
            _=>return None,
        }
        Some(())
    }
    // Include all observable argument coordinates, even those not
    // projected by the consumer. Infer the element schema without
    // evaluating a parameter row.
    fn dependent_expansion_support(q:&Select,outer:&str,names:&[String],types:&[LogicalType])->Option<Vec<usize>>{
        if q.relations.len()!=1||!q.ctes.is_empty()||!q.set_ops.is_empty()||names.len()!=types.len(){return None;}
        let relation=&q.relations[0];
        if relation.alias==outer{return None;}
        let mut arguments=Vec::new();
        let mut bind=|n:&sql::Name|->Option<LogicalType>{
            if !Self::dependent_source_argument(n,outer,true){return None;}
            let i=names.iter().position(|v|v==&n.column)?;
            arguments.push(i);Some(types[i])
        };
        let columns=if let Some(source)=&relation.unnest_source{
            Self::deterministic_expansion_input(&source.input,&mut bind)?;
            let ty=super::typed_arithmetic::output_type(&source.input,types,&|n|{
                if !Self::dependent_source_argument(n,outer,true){return Err(error("unknown expansion type qualifier"));}
                let column=names.iter().position(|v|v==&n.column).ok_or_else(||error("unknown expansion type column"))?;
                Ok(crate::optimizer::ColumnRef{relation:0,column})
            }).ok()?;
            let (_,_,columns,_)=from_unnest_schema(ty,matches!(&source.input,sql::Scalar::Literal(None)),source).ok()?;
            columns
        }else if let Some(source)=&relation.json_source{
            let json=crate::nested::catalog_type(&crate::nested::NestedType::Json).ok()?;
            for (arg,document) in [(&source.document,true),(&source.path,false)]{
                if let sql::JsonArgument::Column(n)=arg{
                    let ty=bind(n)?;
                    if ty!=LogicalType::Varchar&&!(document&&ty==json){return None;}
                }
            }
            ["key","value","type","atom","id","parent","fullkey","path","rowid"]
                .into_iter().map(str::to_owned).collect()
        }else{return None;};
        let mut support=Self::lateral_support(q,outer,names,&[columns])?;
        support.extend(arguments);support.sort_unstable();support.dedup();
        Some(support)
    }
    // Expand captured row-producing functions using the same typed
    // codecs as ordinary FROM sources. A NULL argument supplies zero
    // rows but still binds the declared element/output schema.
    fn materialize_dependent_expansions(&mut self,q:&mut Select,capture:DependentBinding<'_>,
        cells:&mut usize,scope:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        let (parameter,names,types,row)=capture;
        let shadowed=q.relations.iter().any(|r|r.alias==parameter.alias);
        let sole=q.relations.len()==1;
        let bind=|n:&sql::Name|->Result<(LogicalType,&Value),DatabaseError>{
            if shadowed||!Self::dependent_source_argument(n,&parameter.alias,sole){
                return Err(error("ambiguous dependent expansion argument or unknown qualifier"));
            }
            let i=names.iter().position(|v|v==&n.column).ok_or_else(||error("unknown dependent expansion parameter"))?;
            let ty=*types.get(i).ok_or_else(||error("dependent expansion schema mismatch"))?;
            let value=match row{Some(r)=>r.get(i).ok_or_else(||error("dependent expansion row mismatch"))?,None=>&Value::Null};
            Ok((ty,value))
        };
        for relation in &mut q.relations{
            let entry=if let Some(mut source)=relation.unnest_source.take(){
                if let sql::Scalar::Column(n)=&source.input{
                    let (ty,value)=bind(n)?;
                    let (child,child_ty,names,types)=from_unnest_schema(ty,false,&source)?;
                    let nested=super::typed_arithmetic::unnest_input_value(ty,value)?;
                    let mut dictionary=super::Dictionary::default();
                    let rows=from_unnest_rows(nested,&child,child_ty,source.ordinality,&mut dictionary,
                        &mut 0,&mut 0,self.limits.max_table_rows)?;
                    charge(cells,rows.len().max(1),wide::width(&types))?;
                    self.build_cte(names,types,rows)?
                }else{
                    let mut captured=false;
                    Self::visit_expansion_columns(&mut source.input,&mut |n|{
                        bind(n)?;
                        captured=true;
                        n.qualifier=Some(parameter.alias.clone());
                        Ok(())
                    })?;
                    if captured{
                        self.unnest_input_relation(source,parameter.clone(),true,cells)?
                    }else{self.constant_from_unnest(source,cells,scope)?}
                }
            }else if let Some(mut source)=relation.json_source.take(){
                let json=crate::nested::catalog_type(&crate::nested::NestedType::Json).map_err(|_|error("invalid JSON type"))?;
                let read=|arg:sql::JsonArgument,document:bool|->Result<sql::JsonArgument,DatabaseError>{
                    let sql::JsonArgument::Column(n)=arg else{return Ok(arg);};
                    let (ty,value)=bind(&n)?;
                    if ty!=LogicalType::Varchar&&!(document&&ty==json){
                        return Err(error("dependent JSON requires JSON or VARCHAR document and VARCHAR path"));
                    }
                    let value=match value{
                        Value::Null=>None,
                        Value::Text(v) if ty==LogicalType::Varchar=>Some(v.to_string()),
                        Value::Nested(_,bytes) if ty==json=>match crate::nested::NestedType::Json.decode_value(bytes)
                            .map_err(|_|error("invalid dependent JSON payload"))?{
                            crate::nested::NestedValue::Json(v)=>Some(v),
                            _=>return Err(error("invalid dependent JSON value")),
                        },
                        _=>return Err(error("invalid dependent JSON argument")),
                    };
                    Ok(sql::JsonArgument::Literal(value))
                };
                source.document=read(source.document,true)?;
                source.path=read(source.path,false)?;
                self.json_relation(source,cells)?
            }else{continue;};
            let name=temporary_relation_name(&self.catalog,scope.len(),"dependent_expansion")?;
            self.catalog.insert(name.clone(),entry);relation.table=name.clone();scope.push((name,None));
        }
        Ok(())
    }
    fn materialize_dependent_set_inputs(&mut self,q:&mut Select,capture:DependentBinding<'_>,
        cells:&mut usize,scope:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        if !q.ctes.is_empty(){return Err(error("branch-local WITH requires a parenthesized set operand"));}
        self.materialize_ordinary_derived_sources_scoped(q,cells,scope,Some(capture))?;
        self.materialize_dependent_series(q,capture,cells,scope)?;
        self.materialize_dependent_expansions(q,capture,cells,scope)?;
        for (_,rhs) in &mut q.set_ops{
            self.materialize_dependent_set_inputs(rhs,capture,cells,scope)?;
        }
        Ok(())
    }
    // Direct compound operands each have their own lexical FROM
    // scope. Inspect every branch before creating any parameter
    // classes; grouped/derived operands are still handled separately.
    fn compound_dependent_layout(&self,q:&Select,outer:&str,outer_names:&[String])
        ->Result<(usize,usize,Option<Vec<usize>>),DatabaseError>{
        self.compound_dependent_layout_scoped(q,outer,outer_names,false)
    }
    fn compound_dependent_layout_scoped(&self,q:&Select,outer:&str,outer_names:&[String],explicit:bool)
        ->Result<(usize,usize,Option<Vec<usize>>),DatabaseError>{
        if !(1..=7).contains(&q.relations.len())||q.joins.len()+1!=q.relations.len()||
            !q.ctes.is_empty()||q.using_join.is_some()||q.asof||q.positional||
            has_scalar_projection_subqueries(q)||has_mark_filter(q){
            return Err(error("unsupported dependent compound operand"));
        }
        let mut schemas=Vec::new();let mut rows=0usize;let mut width=0usize;
        let mut aliases=BTreeSet::new();
        for r in &q.relations{
            if (!explicit&&r.alias==outer)||!aliases.insert(r.alias.as_str())||r.derived.is_some()||
                r.json_source.is_some()||r.unnest_source.is_some()||r.ppr_source.is_some(){
                return Err(error("unsupported dependent compound input"));
            }
            if r.alias=="\0.scalar_unit"&&q.relations.len()==1{
                schemas.push(Vec::new());rows=1;continue;
            }
            if r.series_source.is_some(){return Err(error("dependent compound series not yet supported"));}
            let e=self.catalog.get(&r.table).ok_or_else(||error("unknown dependent compound table"))?;
            schemas.push(e.names.clone());
            rows=rows.checked_add(e.rows.max(1)).ok_or_else(||error("dependent compound scan overflow"))?;
            width=width.checked_add(wide::width(&e.types)).ok_or_else(||error("dependent compound width overflow"))?;
        }
        // The compound ORDER BY binds output headings, not FROM
        // coordinates. Its expression forms are limited to names and
        // ordinals by the parser, so it adds no parameter dependency.
        let mut core=q.clone();core.set_ops.clear();
        if !q.set_ops.is_empty(){core.order.clear();}
        let mut support=if explicit{None}else{Self::lateral_support(&core,outer,outer_names,&schemas)};
        for (_,rhs) in &q.set_ops{
            let (r,w,other)=self.compound_dependent_layout_scoped(rhs,outer,outer_names,explicit)?;
            rows=rows.checked_add(r).ok_or_else(||error("dependent compound scan overflow"))?;
            width=width.max(w);
            support=match(support,other){
                (Some(mut a),Some(b))=>{a.extend(b);a.sort_unstable();a.dedup();Some(a)}
                _=>None,
            };
        }
        Ok((rows,width,support))
    }
    fn prepare_dependent_compound(&mut self,q:&mut Select,parameter:&sql::Relation,
        names:&[String],types:&[LogicalType],row:Option<&[Value]>,
        cells:&mut usize,scope:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        self.prepare_dependent_compound_scoped(q,parameter,names,types,row,cells,scope,false)
    }
    fn prepare_dependent_compound_scoped(&mut self,q:&mut Select,parameter:&sql::Relation,
        names:&[String],types:&[LogicalType],row:Option<&[Value]>,
        cells:&mut usize,scope:&mut Vec<(String,Option<Entry>)>,explicit:bool)->Result<(),DatabaseError>{
        let mut ops=std::mem::take(&mut q.set_ops);
        let order=if ops.is_empty(){None}else{Some(std::mem::take(&mut q.order))};
        // A noncapturing operand keeps its original FROM and alias
        // scope. A local alias can shadow the outer parameter in one
        // branch without changing the captures of sibling branches.
        let positional_group=q.relations.len()==1&&q.relations[0].alias=="\0.set_operand"&&
            q.relations[0].derived.is_none()&&matches!(q.items.as_slice(),[Item::Star]);
        if positional_group||(explicit&&!Self::qualified_parameter_capture(q,&parameter.alias)){
            if let Some(order)=order{q.order=order;}
            for (_,rhs) in &mut ops{
                self.prepare_dependent_compound_scoped(rhs,parameter,names,types,row,cells,scope,explicit)?;
            }
            q.set_ops=ops;
            return Ok(());
        }
        Self::bind_dependent_on(q,&parameter.alias,names,types,row)?;
        if q.relations.len()==1&&q.relations[0].alias=="\0.scalar_unit"{
            q.relations=vec![parameter.clone()];
        }else{
            let schemas=q.relations.iter().map(|r|self.catalog.get(&r.table).map(|e|e.names.clone())
                .ok_or_else(||error("unknown dependent compound input"))).collect::<Result<Vec<_>,_>>()?;
            let mut items=Vec::new();let mut aliases=Vec::new();let mut distinct=Vec::new();
            for ((item,heading),d) in std::mem::take(&mut q.items).into_iter()
                .zip(std::mem::take(&mut q.aliases)).zip(std::mem::take(&mut q.distinct_args)){
                if matches!(item,Item::Star){
                    for (side,columns) in schemas.iter().enumerate(){
                        if !Self::lateral_local_visible(q,side){continue;}
                        for col in columns{
                            items.push(Item::Column(sql::Name{qualifier:Some(q.relations[side].alias.clone()),column:col.clone()}));
                            aliases.push(None);distinct.push(false);
                        }
                    }
                }else{items.push(item);aliases.push(heading);distinct.push(d);}
            }
            q.items=items;q.aliases=aliases;q.distinct_args=distinct;
            q.relations.push(parameter.clone());q.joins.push(sql::JoinType::Inner);
            self.materialize_join_consumer(q,&[],None,true,None,None,cells,scope)?;
        }
        if let Some(order)=order{q.order=order;}
        for (_,rhs) in &mut ops{
            self.prepare_dependent_compound_scoped(rhs,parameter,names,types,row,cells,scope,explicit)?;
        }
        q.set_ops=ops;
        Ok(())
    }
    // Lower a captured query only inside the current frontier/catalog
    // scope. The callback also covers schema-only checks of empty rounds.
    fn with_dependent_query<T>(&mut self,mut q:Select,capture:Option<DependentBinding<'_>>,
        cells:&mut usize,run:impl FnOnce(&mut Self,Select,&mut usize)->Result<T,DatabaseError>)->Result<T,DatabaseError>{
        let Some((parameter,names,types,row))=capture else{return run(self,q,cells);};
        if !self.deep_parameter_capture(&q,&parameter.alias,0)?{return run(self,q,cells);}
        let mut scope=Vec::new();
        let result=(||{
            self.install_dependent_ctes(&mut q,(parameter,names,types,row),cells,&mut scope)?;
            if Self::dependent_dynamic_layout(&q){
                self.materialize_dependent_set_inputs(&mut q,(parameter,names,types,row),cells,&mut scope)?;
            }
            if Self::qualified_parameter_capture(&q,&parameter.alias){
                let (scans,w,_)=self.compound_dependent_layout_scoped(&q,&parameter.alias,names,true)?;
                let w=w.checked_add(wide::width(types)).ok_or_else(||error("dependent query width overflow"))?;
                if w>256{return Err(error("dependent query physical width limit"));}
                charge(cells,scans.max(1),w.max(1))?;
                self.prepare_dependent_compound_scoped(&mut q,parameter,names,types,row,cells,&mut scope,true)?;
            }
            run(self,q,cells)
        })();
        for (name,old) in scope.into_iter().rev(){
            self.catalog.remove(&name);if let Some(old)=old{self.catalog.insert(name,old);}
        }
        result
    }
    // Root WITH definitions are visible for the complete dependent
    // body, including all direct set operands. Each nested definition
    // gets its own child scope and releases it before the next sibling.
    fn install_dependent_ctes(&mut self,q:&mut Select,capture:DependentBinding<'_>,cells:&mut usize,
        scope:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        let (parameter,names,types,row)=capture;
        for cte in std::mem::take(&mut q.ctes){
            let name=cte.name.clone();
            let entry=if self.deep_parameter_capture(&cte.source,&parameter.alias,0)?{
                self.captured_definition_entry(cte,parameter,names,types,row,cells)?
            }else{self.cte_entry(cte,cells)?};
            let old=self.catalog.insert(name.clone(),entry);
            scope.push((name,old));
        }
        Ok(())
    }
    // Materialize a directly captured definition while the parameter
    // entry is alive. All consumer relations belong to this definition,
    // not to the subsequent sibling definitions or the public catalog.
    fn captured_definition_entry(&mut self,cte:Cte,parameter:&sql::Relation,
        names:&[String],types:&[LogicalType],row:Option<&[Value]>,cells:&mut usize)->Result<Entry,DatabaseError>{
        let _depth=SubqueryDepth::enter()?;
        let capture=Some((parameter,names,types,row));
        if cte.recursive&&(cte.key.is_some()||references(self,&cte.source,&cte.name,0)?!=0||
            references(self,&cte.source,&sql::recurring_name(&cte.name),0)?!=0){
            return self.recursive_entry_scoped(cte,cells,capture);
        }
        let Cte{name,columns,source,recursive,key,payload}=cte;
        self.with_dependent_query(source,capture,cells,|db,source,cells|
            db.cte_entry(Cte{name,columns,source,recursive,key,payload},cells))

    }
    // A dependent SELECT uses typed parameter relations. Deterministic
    // invocations can share an exact support coordinate; arbitrary
    // SELECTs retain individual row identities. Raw physical lanes
    // deliberately distinguish calendar payloads with equal SQL keys.
    fn derived_lateral(&mut self,s:&mut Select,source:sql::DerivedSource,bound_inner:Option<Select>,cells:&mut usize,
        backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        if s.relations.len()!=2||s.joins.len()!=1||!matches!(s.joins[0],sql::JoinType::Inner|sql::JoinType::Left)||
            s.asof||s.positional||s.using_join.is_some(){
            return Err(error("derived LATERAL requires two inputs with INNER or LEFT semantics"));
        }
        let _depth=SubqueryDepth::enter()?;
        let outer_alias=s.relations[0].alias.clone();
        if outer_alias==s.relations[1].alias{return Err(error("duplicate LATERAL alias"));}
        let inner=if let Some(inner)=bound_inner{inner}else{parse_subquery(self,&source.query)?};
        if !(1..=7).contains(&inner.relations.len())||inner.joins.len()+1!=inner.relations.len()||
            inner.using_join.is_some()||inner.asof||inner.positional||
            inner.relations.iter().any(|r|r.ppr_source.is_some())||
            has_scalar_projection_subqueries(&inner)||has_mark_filter(&inner){
            return Err(error("derived LATERAL requires a scalar SELECT or up to seven supported inner inputs"));
        }
        // Derived definitions are evaluated in each invocation's
        // private scope. No quotient is assumed for opaque nested
        // definitions: they may have effects or hidden dependencies.
        let dynamic_local=Self::dependent_dynamic_layout(&inner);
        let compound=!inner.set_ops.is_empty()||
            (inner.relations.len()==1&&inner.relations[0].alias=="\0.set_operand");
        let scalar=inner.relations.len()==1&&inner.relations[0].alias=="\0.scalar_unit";
        let mut local_schemas=Vec::new();let mut local_rows=0usize;let mut local_width=0usize;
        if scalar{local_schemas.push(Vec::new());local_rows=1;}
        else{
            let mut aliases=BTreeSet::new();
            for relation in &inner.relations{
                if relation.alias==outer_alias||!aliases.insert(relation.alias.as_str()){
                    return Err(error("unsupported inner source, duplicate or shadowed LATERAL alias"));
                }
                if relation.derived.is_some()||relation.series_source.is_some()||relation.unnest_source.is_some()||
                    relation.json_source.is_some()||inner.ctes.iter().any(|c|c.name==relation.table){
                    local_schemas.push(Vec::new());continue;
                }
                let e=self.catalog.get(&relation.table).ok_or_else(||error("unknown LATERAL inner table"))?;
                local_schemas.push(e.names.clone());
                local_rows=local_rows.checked_add(e.rows.max(1)).ok_or_else(||error("LATERAL scan count overflow"))?;
                local_width=local_width.checked_add(wide::width(&e.types)).ok_or_else(||error("LATERAL schema width overflow"))?;
            }
        }
        let left=self.catalog.get(&s.relations[0].table).ok_or_else(||error("unknown LATERAL outer input"))?;
        let left_names=left.names.clone();let left_types=left.types.clone();
        let width=wide::width(&left_types);
        if width>=256{return Err(error("derived LATERAL outer physical width limit"));}
        let support=if compound&&!dynamic_local{
            let (rows,w,support)=self.compound_dependent_layout(&inner,&outer_alias,&left_names)?;
            local_rows=rows;local_width=w;support
        }else if dynamic_local{
            Self::dependent_series_support(&inner,&outer_alias,&left_names).or_else(||
                Self::dependent_expansion_support(&inner,&outer_alias,&left_names,&left_types))
        }else{Self::lateral_support(&inner,&outer_alias,&left_names,&local_schemas)};
        let reuse_local=!compound&&!dynamic_local&&support.is_some()&&inner.relations.len()>1;
        if support.is_none()&&left.rows>4096{return Err(error("derived LATERAL parameter row limit"));}
        let parameter_columns=support.clone().unwrap_or_else(||(0..left_types.len()).collect());
        let mut parameter_names=parameter_columns.iter().map(|&i|left_names[i].clone()).collect::<Vec<_>>();
        let mut parameter_types=parameter_columns.iter().map(|&i|left_types[i]).collect::<Vec<_>>();
        // A zero-dimensional parameter has exactly one possible
        // binding. The physical engine still needs a nonempty schema.
        if parameter_columns.is_empty(){
            parameter_names.push("_rd_lateral_unit".into());parameter_types.push(LogicalType::BigInt);
        }
        let parameter_width=wide::width(&parameter_types);
        if parameter_width.saturating_add(local_width)>256{return Err(error("derived LATERAL inner physical width limit"));}
        let lanes=support.map(|cols|cols.into_iter().flat_map(|i|{
            let start=wide::start(&left_types,i);start..start+wide::width(&[left_types[i]])
        }).collect::<Vec<_>>());
        charge(cells,left.rows.max(1),width+1)?;
        let mut directory=HashMap::<Vec<Option<i64>>,i64>::new();
        let mut parameters=Vec::new();let mut blocks=Vec::new();
        let mut outer_rows=0usize;
        for b in 0..left.table.block_count(){
            let block=left.table.block_at(b)?;
            let mut ids=Vec::with_capacity(block.row_count());
            for row in 0..block.row_count(){
                outer_rows=outer_rows.checked_add(1).ok_or_else(||error("LATERAL row count overflow"))?;
                let key=lanes.as_ref().map(|lanes|lanes.iter().map(|&i|
                    block.column(i).expect("bound parameter lane").get(row)).collect::<Vec<_>>());
                if let Some(id)=key.as_ref().and_then(|k|directory.get(k)){
                    ids.push(Some(*id));continue;
                }
                if parameters.len()>=4096{return Err(error("derived LATERAL distinct parameter limit"));}
                let id=i64::try_from(parameters.len()).map_err(|_|error("LATERAL row identity overflow"))?;
                ids.push(Some(id));
                if let Some(key)=key{
                    charge(cells,1,key.len().max(1))?;
                    directory.insert(key,id);
                }
                let values=if parameter_columns.is_empty(){vec![Value::Integer(0)]}else{
                    parameter_columns.iter().map(|&i|super::wide_select::read_value_at(
                        &block,left_types[i],&left.dictionary,wide::start(&left_types,i),row)).collect::<Vec<_>>()
                };
                charge(cells,1,parameter_width)?;
                parameters.push(values);
            }
            let mut columns=(0..width).map(|i|block.column(i).expect("bound LATERAL column").clone()).collect::<Vec<_>>();
            columns.push(crate::representation::choose(ids));
            blocks.push(PredicateBlock::from_columns(block.row_count(),columns,cache_limit()).map_err(QueryError::from)?);
        }
        if outer_rows!=left.rows{return Err(error("LATERAL outer row count mismatch"));}
        // Meter the number of actual invocations, including scans that
        // produce no rows. The final join still meters bag expansion.
        charge(cells,parameters.len().max(1).checked_mul(local_rows.max(1)).ok_or_else(||error("LATERAL work overflow"))?,
            parameter_width.saturating_add(local_width).max(1))?;
        let mut ln=left_names.clone();ln.push("\0.json_correlation".into());
        let mut lt=left_types.clone();lt.push(LogicalType::BigInt);
        let left_entry=Entry{names:ln,types:lt,table:crate::query::Table::new(width+1,blocks)?,rows:left.rows,
            dictionary:left.dictionary.clone(),defaults:vec![None;width+1],not_null:vec![false;left_types.len()+1],
            checks:Vec::new(),keys:Vec::new(),foreign:Vec::new()};
        let mut output:Option<(Vec<String>,Vec<LogicalType>)>=None;let mut result_rows=Vec::new();
        let empty=parameters.is_empty();
        let local_prefix=if reuse_local&&parameters.len()>1{
            let prefix=self.dependent_local_prefix(&inner,cells)?;
            if let Some(entry)=&prefix{
                // Count all subsequent scans of the shared prefix.
                // Reusing its storage does not eliminate filtering.
                charge(cells,parameters.len().checked_mul(entry.rows.max(1)).ok_or_else(||error("dependent prefix work overflow"))?,
                    wide::width(&entry.types).saturating_add(parameter_width))?;
            }
            prefix
        }else{None};
        // An empty outer input still binds the declared right schema.
        // LIMIT 0 in the schema probe prevents emitting a right row.
        let invocations=if empty{vec![Vec::new()]}else{parameters.into_iter().map(|r|vec![r]).collect()};
        for (id,rows) in invocations.into_iter().enumerate(){
            let mut query=inner.clone();
            if !compound{
                Self::bind_dependent_on(&mut query,&outer_alias,&parameter_names,&parameter_types,
                    rows.first().map(Vec::as_slice))?;
            }
            let parameter_row=if dynamic_local||compound{rows.first().cloned()}else{None};
            let param=self.build_cte(parameter_names.clone(),parameter_types.clone(),rows)?;
            let param_name=temporary_relation_name(&self.catalog,backups.len(),"lateral_param")?;
            self.catalog.insert(param_name.clone(),param);
            let mut local_scope=vec![(param_name.clone(),None)];
            let result=(||{
                let parameter=sql::Relation{table:param_name,alias:outer_alias.clone(),json_source:None,
                    series_source:None,unnest_source:None,ppr_source:None,derived:None};
                self.install_dependent_ctes(&mut query,(&parameter,&parameter_names,&parameter_types,
                    parameter_row.as_deref()),cells,&mut local_scope)?;
                if compound{
                    // The declared local CTEs did not exist during
                    // outer parameter classification. Check actual
                    // operand widths and charge their scans now.
                    if dynamic_local{
                        self.materialize_dependent_set_inputs(&mut query,(&parameter,&parameter_names,&parameter_types,
                            parameter_row.as_deref()),cells,&mut local_scope)?;
                        let (scans,w,_)=self.compound_dependent_layout(&query,&parameter.alias,&parameter_names)?;
                        let w=w.checked_add(parameter_width).ok_or_else(||error("dependent compound width overflow"))?;
                        if w>256{return Err(error("dependent compound physical width limit"));}
                        charge(cells,scans.max(1),w.max(1))?;
                    }
                    self.prepare_dependent_compound(&mut query,&parameter,&parameter_names,&parameter_types,
                        parameter_row.as_deref(),cells,&mut local_scope)?;
                }else if scalar{query.relations=vec![parameter];}
                else{
                    let mut prepared=None;
                    let resolved_schemas=if dynamic_local{
                        self.materialize_ordinary_derived_sources_scoped(&mut query,cells,&mut local_scope,
                            Some((&parameter,&parameter_names,&parameter_types,parameter_row.as_deref())))?;
                        self.materialize_dependent_series(&mut query,(&parameter,&parameter_names,&parameter_types,
                            parameter_row.as_deref()),cells,&mut local_scope)?;
                        self.materialize_dependent_expansions(&mut query,(&parameter,&parameter_names,&parameter_types,
                            parameter_row.as_deref()),cells,&mut local_scope)?;
                        if query.relations.iter().any(|r|r.derived.is_some()){
                            let mut capture=false;
                            for r in &query.relations{
                                if let Some(d)=&r.derived{
                                    let child=parse_subquery(self,&d.query)?;
                                    capture|=self.deep_parameter_capture(&child,&parameter.alias,0)?;
                                }
                            }
                            let (schemas,domains,mut joined)=if capture{
                                // The enclosing parameter is an immutable
                                // environment, not part of local null extension.
                                if query.relations.len()>=16{
                                    return Err(error("ancestor LATERAL capture exceeds stage limit"));
                                }
                                let mut chain=query.clone();
                                chain.relations.insert(0,parameter.clone());
                                chain.joins.insert(0,sql::JoinType::Inner);
                                for (stage,_,_,_) in &mut chain.join_expressions{*stage+=1;}
                                for (stage,_) in &mut chain.join_predicates{*stage+=1;}
                                let (mut schemas,mut domains,mut rows)=self.derived_lateral_chain_scoped(
                                    &chain,Some((parameter.alias.as_str(),parameter_row.as_deref())),cells,&mut local_scope)?;
                                if schemas.first()!=Some(&parameter_names)||domains.first()!=Some(&parameter_types){
                                    return Err(error("ancestor LATERAL parameter schema mismatch"));
                                }
                                schemas.remove(0);domains.remove(0);
                                for row in &mut rows{
                                    if row.len()<parameter_names.len(){return Err(error("ancestor LATERAL row width mismatch"));}
                                    row.rotate_left(parameter_names.len());
                                }
                                (schemas,domains,rows)
                            }else{
                                self.derived_lateral_chain(&query,cells,&mut local_scope)?
                            };
                            let local_width=domains.iter().enumerate().filter(|(side,_)|
                                Self::lateral_local_visible(&query,*side)).map(|(_,d)|wide::width(d)).sum::<usize>();
                            let width=local_width.checked_add(parameter_width).ok_or_else(||error("nested dependent width overflow"))?;
                            if width>256{return Err(error("nested dependent schema width limit"));}
                            charge(cells,joined.len().max(1),width)?;
                            if parameter_row.is_none(){joined.clear();}
                            else if !capture{
                                if let Some(row)=&parameter_row{
                                    for r in &mut joined{r.extend(row.iter().cloned());}
                                }
                            }
                            let mut all_schemas=schemas.clone();all_schemas.push(parameter_names.clone());
                            let mut all_domains=domains;all_domains.push(parameter_types.clone());
                            prepared=Some((all_schemas,all_domains,joined));
                            schemas
                        }else{
                            let mut schemas=Vec::new();let mut width=parameter_width;let mut rows=0usize;
                            for r in &query.relations{
                                let e=self.catalog.get(&r.table).ok_or_else(||error("unknown derived dependent input"))?;
                                width=width.checked_add(wide::width(&e.types)).ok_or_else(||error("derived dependent width overflow"))?;
                                rows=rows.checked_add(e.rows.max(1)).ok_or_else(||error("derived dependent scan overflow"))?;
                                schemas.push(e.names.clone());
                            }
                            if width>256{return Err(error("derived dependent schema width limit"));}
                            charge(cells,rows.max(1),width)?;
                            schemas
                        }
                    }else{local_schemas.clone()};
                    // A plain star belongs to the inner table, not to
                    // the additional parameter binding.
                    let mut items=Vec::new();let mut aliases=Vec::new();let mut distinct=Vec::new();
                    for ((item,heading),d) in std::mem::take(&mut query.items).into_iter()
                        .zip(std::mem::take(&mut query.aliases)).zip(std::mem::take(&mut query.distinct_args)){
                        if matches!(item,Item::Star){
                            for (side,columns) in resolved_schemas.iter().enumerate(){
                                if !Self::lateral_local_visible(&query,side){continue;}
                                for col in columns{
                                    items.push(Item::Column(sql::Name{qualifier:Some(query.relations[side].alias.clone()),column:col.clone()}));
                                    aliases.push(None);distinct.push(false);
                                }
                            }
                        }else{items.push(item);aliases.push(heading);distinct.push(d);}
                    }
                    query.items=items;query.aliases=aliases;query.distinct_args=distinct;
                    query.relations.push(parameter);query.joins.push(sql::JoinType::Inner);
                    self.materialize_join_consumer(&mut query,&[],None,true,prepared,local_prefix.as_ref(),cells,&mut local_scope)?;
                }
                if empty{query.limit=Some(0);}
                self.select_typed(query)
            })();
            for (name,old) in local_scope.into_iter().rev(){
                self.catalog.remove(&name);
                if let Some(entry)=old{self.catalog.insert(name,entry);}
            }
            let (types,result)=result?;
            let ResultSet::Rows{columns,rows}=result else{return Err(error("LATERAL SELECT requires rows"));};
            let headings=names(columns,source.columns.clone())?;
            if headings.len()!=types.len()||wide::width(&types)>=256{return Err(error("LATERAL result schema limit"));}
            if let Some((old_names,old_types))=&output{
                if old_names!=&headings||old_types!=&types{return Err(error("LATERAL result schema changed"));}
            }else{output=Some((headings,types.clone()));}
            if empty{continue;}
            charge(cells,rows.len().max(1),wide::width(&types)+1)?;
            if rows.len()>self.limits.max_table_rows.saturating_sub(result_rows.len()){return Err(QueryError::JoinOutputLimit.into());}
            for mut row in rows{
                if row.len()!=types.len(){return Err(error("LATERAL result width mismatch"));}
                row.push(Value::Integer(id as i128));result_rows.push(row);
            }
        }
        let (right_names,mut types)=output.ok_or_else(||error("missing LATERAL result schema"))?;
        let mut physical=right_names.clone();
        let hidden=(0..=physical.len()).map(|i|format!("_rd_correlation_{i}")).find(|n|!physical.contains(n))
            .ok_or_else(||error("LATERAL hidden column collision"))?;
        physical.push(hidden);types.push(LogicalType::BigInt);
        let mut right=self.build_cte(physical,types,result_rows)?;
        *right.names.last_mut().ok_or_else(||error("missing LATERAL correlation column"))?="\0.json_correlation".into();
        self.install_correlated_sources(s,left_entry,right,left_names,right_names,cells,backups)
    }
    // Map original lexical names to the flattened, null-extended
    // prefix. The local inner relation shadows outer names. Preserve
    // projection headings before replacing the physical coordinates.
    fn remap_lateral_inner(&self,q:&mut Select,prefix:&sql::Relation,
        aliases:&[String],schemas:&[Vec<String>],visible:&[bool])->Result<(),DatabaseError>{
        self.remap_lateral_inner_scoped(q,prefix,aliases,schemas,visible,None)
    }
    fn remap_lateral_inner_scoped(&self,q:&mut Select,prefix:&sql::Relation,
        aliases:&[String],schemas:&[Vec<String>],visible:&[bool],ancestor:Option<&str>)->Result<(),DatabaseError>{
        self.remap_lateral_inner_lexical(q,prefix,aliases,schemas,visible,ancestor,&[])
    }
    fn remap_lateral_inner_lexical(&self,q:&mut Select,prefix:&sql::Relation,
        aliases:&[String],schemas:&[Vec<String>],visible:&[bool],ancestor:Option<&str>,
        inherited_ctes:&[String])->Result<(),DatabaseError>{
        if !(1..=7).contains(&q.relations.len())||q.joins.len()+1!=q.relations.len()||
            has_mark_filter(q)||has_scalar_projection_subqueries(q){
            return Err(error("unsupported chained LATERAL inner scope"));
        }
        // A derived or local CTE source discovers its schema inside
        // the invocation. Qualified names can be kept for that binder;
        // never guess whether an unqualified name belongs to an
        // unknown local schema or an outer lexical coordinate.
        let deferred=q.relations.iter().map(|r|r.derived.is_some()||
            (r.alias!="\0.scalar_unit"&&r.series_source.is_some())||r.unnest_source.is_some()||r.json_source.is_some()||
            inherited_ctes.contains(&r.table)||q.ctes.iter().any(|c|c.name==r.table)).collect::<Vec<_>>();
        let local_schemas=q.relations.iter().zip(&deferred).map(|(r,&defer)|{
            if r.alias=="\0.scalar_unit"||defer{Ok(Vec::new())}else{
                self.catalog.get(&r.table).map(|e|e.names.clone()).ok_or_else(||error("unknown chained LATERAL inner input"))
            }
        }).collect::<Result<Vec<_>,DatabaseError>>()?;
        // Snapshot only the lexical scope; the mutable projection and
        // predicates below are rewritten against this immutable copy.
        let local_scope=q.clone();
        let bind=|n:&mut sql::Name|->Result<(),DatabaseError>{
            if let Some(alias)=&n.qualifier{
                if let Some(side)=local_scope.relations.iter().position(|r|&r.alias==alias){
                    if deferred[side]{
                        if !Self::lateral_local_visible(&local_scope,side){return Err(error("hidden deferred LATERAL input"));}
                        return Ok(());
                    }
                }
            }else if deferred.iter().enumerate().any(|(side,&d)|d&&Self::lateral_local_visible(&local_scope,side)){
                return Err(error("chained LATERAL with deferred local schemas requires qualified column references"));
            }
            if Self::lateral_local_name(&local_scope,&local_schemas,n)?{return Ok(());}
            let mut found=None;let mut inherited=None;
            for (side,columns) in schemas.iter().enumerate(){
                if !visible[side]||n.qualifier.as_ref().is_some_and(|a|a!=&aliases[side]){continue;}
                let target=if n.qualifier.is_none()&&ancestor==Some(aliases[side].as_str()){
                    &mut inherited
                }else{&mut found};
                for (col,name) in columns.iter().enumerate(){
                    if name==&n.column{
                        if target.is_some(){return Err(error("ambiguous outer LATERAL column"));}
                        *target=Some((side,col));
                    }
                }
            }
            let (side,col)=found.or(inherited).ok_or_else(||error(format!("unknown outer LATERAL column {}",n.column)))?;
            n.qualifier=Some(prefix.alias.clone());n.column=format!("_using_{side}_{col}");Ok(())
        };
        fn scalar(e:&mut sql::Scalar,bind:&impl Fn(&mut sql::Name)->Result<(),DatabaseError>)->Result<(),DatabaseError>{
            use sql::Scalar::*;
            match e{
                Column(n)=>bind(n)?,
                BinaryCall(_,args)|ListCall(_,args)|TemporalCall(_,args)=>for a in args{scalar(a,bind)?;},
                Cast(a,..)|Not(a)|TemporalPart(_,a,_)=>scalar(a,bind)?,
                Binary(_,a,b)|Logic(_,a,b)|TemporalDiff(_,a,b,_)=>{scalar(a,bind)?;scalar(b,bind)?;},
                Literal(_)|WideLiteral(_)|RealLiteral(_)|TextLiteral(_)|Boolean(_)=>{},
            }
            Ok(())
        }
        fn condition(c:&mut sql::Condition,bind:&impl Fn(&mut sql::Name)->Result<(),DatabaseError>)->Result<(),DatabaseError>{
            use sql::Condition::*;
            match c{
                Compare(n,..)|RealCompare(n,..)|TextCompare(n,..)|IsNull(n)|Truth(n)=>bind(n)?,
                Regex(r)=>bind(&mut r.column)?,Pattern(p)=>bind(&mut p.column)?,
                ColumnCompare(a,_,b)=>{bind(a)?;bind(b)?;},
                And(a,b)|Or(a,b)=>{condition(a,bind)?;condition(b,bind)?;},
                Not(a)=>condition(a,bind)?,Constant(_)=>{},
                SubqueryExists(_)|SubqueryCompare(..)=>return Err(error("nested LATERAL filter subquery not supported")),
            }
            Ok(())
        }
        for (i,item) in q.items.iter_mut().enumerate(){
            match item{
                Item::Column(n)=>{
                    if q.aliases[i].is_none(){q.aliases[i]=Some(n.column.clone());}
                    bind(n)?;
                }
                Item::Aggregate(_,Some(n))=>bind(n)?,
                Item::Expression(e)|Item::AggregateExpression(_,e)=>{
                    if contains_subquery(e){return Err(error("nested LATERAL projection subquery not supported"));}
                    scalar(e,&bind)?;
                }
                Item::Star|Item::Aggregate(_,None)=>{},
                _=>return Err(error("specialized chained LATERAL projection not supported")),
            }
        }
        // FROM-function arguments precede their own output schema.
        // Resolve sole-source unqualified names in the enclosing
        // prefix, with immediate lexical scope ahead of the ancestor.
        let bind_arg=|n:&mut sql::Name|->Result<(),DatabaseError>{
            if n.qualifier.is_some(){
                if local_scope.relations.iter().any(|r|n.qualifier.as_ref()==Some(&r.alias)){
                    return Err(error("local sibling table-function arguments not yet supported"));
                }
                return bind(n);
            }
            if local_scope.relations.len()!=1{return Err(error("ambiguous chained table-function argument"));}
            let mut found=None;let mut inherited=None;
            for (side,columns) in schemas.iter().enumerate(){
                if !visible[side]{continue;}
                let target=if ancestor==Some(aliases[side].as_str()){&mut inherited}else{&mut found};
                for (col,name) in columns.iter().enumerate(){
                    if name==&n.column{
                        if target.is_some(){return Err(error("ambiguous enclosing table-function argument"));}
                        *target=Some((side,col));
                    }
                }
            }
            let (side,col)=found.or(inherited).ok_or_else(||error("unknown enclosing table-function argument"))?;
            n.qualifier=Some(prefix.alias.clone());n.column=format!("_using_{side}_{col}");
            Ok(())
        };
        for r in &mut q.relations{
            if let Some(series)=&mut r.series_source{
                for n in series.input_columns.iter_mut().flatten(){bind_arg(n)?;}
            }
            if let Some(source)=&mut r.unnest_source{
                Self::visit_expansion_columns(&mut source.input,&mut |n|bind_arg(n))?;
            }
            if let Some(source)=&mut r.json_source{
                for arg in [&mut source.document,&mut source.path]{
                    if let sql::JsonArgument::Column(n)=arg{bind_arg(n)?;}
                }
            }
        }
        // ON names have a smaller scope than the final projection:
        // the current right input remains visible even for SEMI/ANTI,
        // whereas later inputs must not bind. Outer names are rewritten
        // to the already materialized prefix before parameter analysis.
        let bind_on=|n:&mut sql::Name,stage:usize|->Result<(),DatabaseError>{
            if stage==0||stage>=local_schemas.len(){return Err(error("invalid chained dependent ON stage"));}
            let mut count=0usize;
            let mut qualified_local=false;
            for (side,r) in local_scope.relations.iter().enumerate(){
                if n.qualifier.as_ref().is_some_and(|a|a!=&r.alias){continue;}
                qualified_local|=n.qualifier.is_some();
                if side>stage||(side<stage&&!Self::lateral_local_visible(&local_scope,side)){continue;}
                if deferred[side]{
                    if n.qualifier.is_some(){return Ok(());}
                    return Err(error("deferred chained LATERAL ON requires qualified columns"));
                }
                count+=local_schemas[side].iter().filter(|c|*c==&n.column).count();
            }
            if count==1{return Ok(());}
            if count>1||qualified_local{return Err(error("ambiguous or hidden chained dependent ON column"));}
            if n.qualifier.is_none(){return Err(error("outer dependent ON references require qualification"));}
            bind(n)
        };
        for (stage,p) in &mut q.join_predicates{
            if contains_subquery(p){return Err(error("nested subquery in chained dependent ON not supported"));}
            scalar(p,&|n|bind_on(n,*stage))?;
        }
        for (stage,a,_,b) in &mut q.join_expressions{
            if contains_subquery(a)||contains_subquery(b){return Err(error("nested subquery in chained dependent ON not supported"));}
            scalar(a,&|n|bind_on(n,*stage))?;scalar(b,&|n|bind_on(n,*stage))?;
        }
        if let Some(c)=&mut q.filter{condition(c,&bind)?;}
        for g in &mut q.groups{bind(g)?;}
        if let Some(sets)=&mut q.grouping_sets{for set in sets{for g in set{bind(g)?;}}}
        if let Some(on)=&mut q.distinct{for n in on{bind(n)?;}}
        if let Some(h)=&mut q.having{
            let aggregate_names=h.aggregates.iter().map(|(n,_,_)|n.clone()).collect::<Vec<_>>();
            for (_,item,_) in &mut h.aggregates{
                match item{
                    Item::Aggregate(_,Some(n))=>bind(n)?,
                    Item::Aggregate(_,None)=>{},
                    Item::AggregateExpression(_,e) if !contains_subquery(e)=>scalar(e,&bind)?,
                    _=>return Err(error("unsupported chained LATERAL HAVING aggregate")),
                }
            }
            let having_name=|n:&mut sql::Name|->Result<(),DatabaseError>{
                if n.qualifier.is_none()&&(aggregate_names.contains(&n.column)||
                    q.aliases.iter().any(|a|a.as_ref()==Some(&n.column))){return Ok(());}
                bind(n)
            };
            condition(&mut h.predicate,&having_name)?;
        }
        // Window partition/order/filter coordinates live in the
        // scalar arguments already traversed above. QUALIFY binds
        // projected headings, so must not be rewritten as base names.
        if q.set_ops.is_empty(){
            for o in &mut q.order{
                if let sql::OrderKey::Column(n)=&mut o.key{
                    if n.qualifier.is_some()||!q.aliases.iter().any(|a|a.as_ref()==Some(&n.column)){bind(n)?;}
                }
            }
        }
        // Definitions bind in declaration order. An earlier CTE is
        // a deferred local schema, not a column of the outer prefix.
        // Leave uncaptured definitions to the ordinary CTE resolver.
        let mut cte_scope=inherited_ctes.to_vec();
        for cte in &mut q.ctes{
            if aliases.iter().any(|a|Self::lexical_parameter_capture(&cte.source,a)){
                let mut definition_scope=cte_scope.clone();
                if cte.recursive{
                    definition_scope.push(cte.name.clone());
                    definition_scope.push(sql::recurring_name(&cte.name));
                }
                self.remap_lateral_inner_lexical(&mut cte.source,prefix,aliases,schemas,visible,ancestor,&definition_scope)?;
            }
            if !cte_scope.contains(&cte.name){cte_scope.push(cte.name.clone());}
        }
        // Each direct set branch sees the same outer prefix but has
        // its own local scope. Compound ORDER BY is output-bound.
        for (_,rhs) in &mut q.set_ops{
            self.remap_lateral_inner_lexical(rhs,prefix,aliases,schemas,visible,ancestor,&cte_scope)?;
        }
        Ok(())
    }
    fn derived_lateral_chain(&mut self,q:&Select,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)
        ->Result<(Vec<Vec<String>>,Vec<Vec<LogicalType>>,Vec<Vec<Value>>),DatabaseError>{
        self.derived_lateral_chain_scoped(q,None,cells,backups)
    }
    fn derived_lateral_chain_scoped(&mut self,q:&Select,ancestor:Option<(&str,Option<&[Value]>)>,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)
        ->Result<(Vec<Vec<String>>,Vec<Vec<LogicalType>>,Vec<Vec<Value>>),DatabaseError>{
        use sql::{Name,Scalar,JoinType};
        use crate::predicate::Compare;
        let n=q.relations.len();
        if !(2..=16).contains(&n)||q.joins.len()!=n-1||q.asof||q.positional||q.using_join.is_some()||
            q.relations[0].derived.is_some(){
            return Err(error("unsupported derived LATERAL chain"));
        }
        let aliases=q.relations.iter().map(|r|r.alias.clone()).collect::<Vec<_>>();
        if aliases.iter().enumerate().any(|(i,a)|aliases[..i].contains(a)){return Err(error("duplicate LATERAL relation alias"));}
        let visible=(0..n).map(|i|i==0||!q.joins[i-1].existence()).collect::<Vec<_>>();
        let mut conditions=vec![Vec::<(Name,Compare,Name)>::new();n];
        for (a,op,b) in q.equalities.iter().map(|(a,b)|(a,Compare::Eq,b))
            .chain(q.range_comparisons.iter().map(|(a,op,b)|(a,*op,b))){
            let side=|name:&Name|aliases.iter().position(|v|Some(v)==name.qualifier.as_ref())
                .ok_or_else(||error("unknown LATERAL JOIN qualifier"));
            let (l,r)=(side(a)?,side(b)?);
            if l==r{return Err(error("invalid LATERAL chain comparison"));}
            conditions[l.max(r)].push((a.clone(),op,b.clone()));
        }
        let first=self.catalog.get(&q.relations[0].table).ok_or_else(||error("unknown first LATERAL input"))?;
        let mut schemas=vec![first.names.clone()];let mut domains=vec![first.types.clone()];
        if let Some((alias,row))=ancestor{
            if alias!=aliases[0]||row.is_some_and(|r|r.len()!=schemas[0].len())||
                first.rows!=usize::from(row.is_some()){
                return Err(error("invalid immutable ancestor binding"));
            }
        }
        let mut prefix=q.relations[0].clone();
        for stage in 1..n{
            let kind=q.joins[stage-1];
            let mut right=q.relations[stage].clone();
            let source=right.derived.take();
            let mut inner=if let Some(d)=&source{
                if !d.lateral{return Err(error("unmaterialized derived JOIN input"));}
                let mut inner=parse_subquery(self,&d.query)?;
                if stage>1{self.remap_lateral_inner_scoped(&mut inner,&prefix,&aliases,&schemas,&visible,ancestor.map(|(alias,_)|alias))?;}
                Some(inner)
            }else{None};
            // Lower the dependent right side before binding its ON
            // predicates, because its schema is discovered by binding
            // the parameterized SELECT, including on an empty prefix.
            let mut s=q.clone();
            s.relations=vec![prefix.clone(),right];s.joins=vec![kind];
            s.ctes.clear();s.set_ops.clear();s.items.clear();s.aliases.clear();s.distinct_args.clear();
            s.equalities.clear();s.range_comparisons.clear();s.join_predicates.clear();s.join_expressions.clear();
            s.filter=None;s.groups.clear();s.grouping_sets=None;s.having=None;s.qualify=None;
            s.distinct=None;s.order.clear();s.limit=None;s.offset=0;s.using_columns.clear();
            let mut stage_scope=Vec::new();
            let result=(||{
                if let Some(source)=source{self.derived_lateral(&mut s,source,inner.take(),cells,&mut stage_scope)?;}
                let entry=self.catalog.get(&s.relations[1].table).ok_or_else(||error("unknown LATERAL chain right input"))?;
                let hidden=if stage_scope.is_empty(){0}else{
                    if entry.names.last().map(String::as_str)!=Some("\0.json_correlation")||
                        entry.types.last()!=Some(&LogicalType::BigInt){
                        return Err(error("missing LATERAL chain correlation coordinate"));
                    }
                    1
                };
                let count=entry.names.len().checked_sub(hidden).ok_or_else(||error("LATERAL chain schema underflow"))?;
                if count==0||entry.names.len()!=entry.types.len(){return Err(error("invalid LATERAL chain right schema"));}
                schemas.push(entry.names[..count].to_vec());domains.push(entry.types[..count].to_vec());
                let bind=|name:&Name|->Result<Name,DatabaseError>{
                    let mut found=None;let mut inherited=None;
                    for side in 0..=stage{
                        if side<stage&&!visible[side]{continue;}
                        if name.qualifier.as_ref().is_some_and(|a|a!=&aliases[side]){continue;}
                        for (col,c) in schemas[side].iter().enumerate(){
                            if c==&name.column{
                                let target=if side==0&&ancestor.is_some()&&name.qualifier.is_none(){
                                    &mut inherited
                                }else{&mut found};
                                if target.is_some(){return Err(error("ambiguous stage-local LATERAL JOIN column"));}
                                *target=Some((side,col));
                            }
                        }
                    }
                    let (side,col)=found.or(inherited).ok_or_else(||error("unknown stage-local LATERAL JOIN column"))?;
                    Ok(if side==stage||stage==1{Name{qualifier:Some(aliases[side].clone()),column:schemas[side][col].clone()}}
                        else{Name{qualifier:Some(prefix.alias.clone()),column:format!("_using_{side}_{col}")}})
                };
                fn operand(e:&mut Scalar,bind:&impl Fn(&Name)->Result<Name,DatabaseError>)->Result<(),DatabaseError>{
                    match e{
                        Scalar::Column(n)=>*n=bind(n)?,
                        Scalar::Cast(a,..)|Scalar::Not(a)|Scalar::TemporalPart(_,a,_)=>operand(a,bind)?,
                        Scalar::Binary(_,a,b)|Scalar::Logic(_,a,b)|Scalar::TemporalDiff(_,a,b,_)=>{operand(a,bind)?;operand(b,bind)?;},
                        Scalar::BinaryCall(crate::blob::Function::Window(_),_)=>return Err(error("window in LATERAL ON")),
                        Scalar::BinaryCall(_,args)|Scalar::ListCall(_,args)|Scalar::TemporalCall(_,args)=>for a in args{operand(a,bind)?;},
                        Scalar::Literal(_)|Scalar::WideLiteral(_)|Scalar::RealLiteral(_)|Scalar::TextLiteral(_)|Scalar::Boolean(_)=>{},
                    }
                    Ok(())
                }
                for (a,op,b) in &conditions[stage]{
                    let (a,b)=(bind(a)?,bind(b)?);
                    if *op==Compare::Eq{s.equalities.push((a,b));}else{s.range_comparisons.push((a,*op,b));}
                }
                for (_,p) in q.join_predicates.iter().filter(|(i,_)|*i==stage){
                    if contains_subquery(p){return Err(error("subquery in LATERAL ON not supported"));}
                    let mut p=p.clone();operand(&mut p,&bind)?;s.join_predicates.push((1,p));
                }
                for (_,a,op,b) in q.join_expressions.iter().filter(|(i,..)|*i==stage){
                    let (mut a,mut b)=(a.clone(),b.clone());
                    if contains_subquery(&a)||contains_subquery(&b){return Err(error("subquery in LATERAL ON not supported"));}
                    if let (Scalar::Boolean(a),Scalar::Boolean(b))=(&a,&b){
                        if *op==Compare::Eq{s.join_predicates.push((1,Scalar::Boolean(a==b)));continue;}
                    }
                    operand(&mut a,&bind)?;operand(&mut b,&bind)?;s.join_expressions.push((1,a,*op,b));
                }
                if s.equalities.is_empty()&&s.range_comparisons.is_empty()&&s.join_predicates.is_empty()&&s.join_expressions.is_empty()&&kind!=JoinType::Inner{
                    s.join_predicates.push((1,Scalar::Boolean(true)));
                }
                let mut names=Vec::new();let mut types=Vec::new();
                for side in 0..=stage{
                    if !visible[side]{continue;}
                    for (col,name) in schemas[side].iter().enumerate(){
                        let physical=format!("_using_{side}_{col}");
                        s.items.push(Item::Column(bind(&Name{qualifier:Some(aliases[side].clone()),column:name.clone()})?));
                        s.aliases.push(Some(physical.clone()));s.distinct_args.push(false);
                        names.push(physical);types.push(domains[side][col]);
                    }
                }
                if wide::width(&types)>256{return Err(error("LATERAL chain physical schema limit"));}
                let ResultSet::Rows{rows,..}=self.select(s)?else{return Err(error("LATERAL JOIN stage requires rows"));};
                Ok::<_,DatabaseError>((names,types,rows))
            })();
            for (name,old) in stage_scope.into_iter().rev(){
                self.catalog.remove(&name);if let Some(old)=old{self.catalog.insert(name,old);}
            }
            let (names,types,mut rows)=result?;
            if let Some((_,binding))=ancestor{
                // Restore only the environment coordinates. Local
                // columns remain NULL on unmatched right rows.
                if let Some(binding)=binding{
                    if matches!(kind,JoinType::Right|JoinType::Full){
                        for r in &mut rows{
                            let env=r.get_mut(..binding.len()).ok_or_else(||error("ancestor stage row width mismatch"))?;
                            env.clone_from_slice(binding);
                        }
                    }
                }else{rows.clear();}
            }
            if stage>1{
                let (name,old)=backups.pop().ok_or_else(||error("missing LATERAL prefix scope"))?;
                if name!=prefix.table||old.is_some(){return Err(error("invalid LATERAL prefix scope"));}
                self.catalog.remove(&name);
            }
            if stage==n-1{return Ok((schemas,domains,rows));}
            charge(cells,rows.len().max(1),wide::width(&types))?;
            let entry=self.build_cte(names,types,rows)?;
            let name=temporary_relation_name(&self.catalog,backups.len(),"lateral_prefix")?;
            self.catalog.insert(name.clone(),entry);backups.push((name.clone(),None));
            prefix=sql::Relation{table:name.clone(),alias:name,json_source:None,series_source:None,
                unnest_source:None,ppr_source:None,derived:None};
        }
        unreachable!("nonempty LATERAL chain")
    }
    fn materialize_ordinary_derived_sources(&mut self,s:&mut Select,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        self.materialize_ordinary_derived_sources_scoped(s,cells,backups,None)
    }
    fn materialize_ordinary_derived_sources_scoped(&mut self,s:&mut Select,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>,
        capture:Option<(&sql::Relation,&[String],&[LogicalType],Option<&[Value]>)>)->Result<(),DatabaseError>{
        for relation in &mut s.relations{
            if relation.derived.as_ref().is_some_and(|d|d.lateral){continue;}
            let Some(source)=relation.derived.take()else{continue;};
            let _depth=SubqueryDepth::enter()?;
            let query=parse_subquery(self,&source.query)?;
            // The identity CTE path shares compressed blocks; computed
            // relations use the existing bounded typed builder.
            let captured=if let Some(binding)=capture{
                if self.deep_parameter_capture(&query,&binding.0.alias,0)?{Some(binding)}else{None}
            }else{None};
            let entry=if relation.alias=="\0.set_operand"{
                // This is a private positional bag, not a user-named
                // derived table. Preserve arbitrary output headings
                // (including repeated names or expression labels)
                // without imposing the public identifier constraint.
                let (types,result)=self.with_dependent_query(query,captured,cells,|db,q,_|db.select_typed(q))?;
                let ResultSet::Rows{columns:headings,rows}=result else{return Err(error("grouped query requires rows"));};
                if headings.len()!=types.len()||types.is_empty()||wide::width(&types)>256||
                    rows.iter().any(|r|r.len()!=types.len()){
                    return Err(error("grouped query schema mismatch"));
                }
                charge(cells,rows.len().max(1),wide::width(&types))?;
                let internal=(0..types.len()).map(|i|format!("_set_col_{i}")).collect();
                let mut entry=self.build_cte(internal,types,rows)?;
                entry.names=headings;
                entry
            }else if let Some((parameter,names,types,row))=captured{
                self.captured_definition_entry(sql::Cte{name:relation.alias.clone(),columns:source.columns,
                    source:query,recursive:false,key:None,payload:Vec::new()},parameter,names,types,row,cells)?
            }else{
                self.cte_entry(sql::Cte{name:relation.alias.clone(),columns:source.columns,
                    source:query,recursive:false,key:None,payload:Vec::new()},cells)?
            };
            let name=temporary_relation_name(&self.catalog,backups.len(),"derived")?;
            self.catalog.insert(name.clone(),entry);
            relation.table=name.clone();backups.push((name,None));
        }
        Ok(())
    }
    fn materialize_derived_sources(&mut self,s:&mut Select,cells:&mut usize,backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        self.materialize_ordinary_derived_sources(s,cells,backups)?;
        if s.relations.iter().any(|r|r.derived.as_ref().is_some_and(|d|d.lateral)){
            if s.relations.len()>2{
                let prepared=self.derived_lateral_chain(s,cells,backups)?;
                self.materialize_join_consumer(s,&[],None,false,Some(prepared),None,cells,backups)?;
            }else{
                if s.relations.len()!=2||!s.relations[1].derived.as_ref().is_some_and(|d|d.lateral){
                    return Err(error("invalid derived LATERAL stage"));
                }
                let source=s.relations[1].derived.take().expect("checked LATERAL source");
                self.derived_lateral(s,source,None,cells,backups)?;
            }
        }
        for (_,rhs) in &mut s.set_ops{self.materialize_derived_sources(rhs,cells,backups)?;}
        Ok(())
    }
    fn subquery_filter_type(&self,n:&sql::Name,relations:&[sql::Relation])->Result<LogicalType,DatabaseError>{
        let mut found=None;
        for r in relations{
            if n.qualifier.as_ref().is_some_and(|q|q!=&r.alias){continue;}
            let entry=self.catalog.get(&r.table).ok_or_else(||error("unknown filter relation"))?;
            if let Some(i)=entry.names.iter().position(|v|v==&n.column){
                if found.is_some(){return Err(error("ambiguous filter column"));}
                found=Some(entry.types[i]);
            }
        }
        found.ok_or_else(||error("unknown subquery filter column"))
    }
    fn resolve_subquery_filter(&mut self,c:sql::Condition,relations:&[sql::Relation],count:&mut usize)->Result<sql::Condition,DatabaseError>{
        use sql::Condition::*;
        use crate::predicate::Compare::*;
        Ok(match c{
            SubqueryExists(source)=>{
                let _depth=subquery_charge(count)?;
                let mut q=parse_subquery(self,&source)?;
                q.limit=Some(q.limit.unwrap_or(1).min(1));
                let ResultSet::Rows{rows,..}=self.select(q)?else{return Err(error("EXISTS requires rows"));};
                Constant(!rows.is_empty())
            }
            SubqueryCompare(n,op,all,source)=>{
                let _depth=subquery_charge(count)?;
                let left=self.subquery_filter_type(&n,relations)?;
                let (types,result)=self.select_typed(parse_subquery(self,&source)?)?;
                let ResultSet::Rows{rows,..}=result else{return Err(error("quantified filter requires rows"));};
                if types.len()!=1||rows.iter().any(|r|r.len()!=1){return Err(error("quantified filter requires one column"));}
                // Do not change comparison semantics by rounding an
                // RHS to the left domain. Integral literals are exact;
                // other mixed types need the future scalar filter binder.
                let integral=|t:LogicalType|t.signed()||t.unsigned()||matches!(t,LogicalType::HugeInt|LogicalType::UHugeInt);
                if left!=types[0]&&!(integral(left)&&integral(types[0])){
                    return Err(error("quantified WHERE requires matching types or explicit cast"));
                }
                if !(integral(left)||left.is_decimal()||matches!(left,LogicalType::Varchar|LogicalType::Boolean)){
                    return Err(error("quantified WHERE type unsupported"));
                }
                if rows.is_empty(){Constant(all)}
                else{
                    let mut unique=HashSet::new();
                    let mut null=false;
                    let ordered=matches!(op,Lt|Le|Gt|Ge);
                    let want_min=matches!(op,Gt|Ge)!=all;
                    let mut best:Option<Value>=None;
                    let mut terms=Vec::new();
                    for mut row in rows{
                        let v=row.pop().ok_or_else(||error("invalid quantified row"))?;
                        if v==Value::Null{null=true;continue;}
                        if ordered&&left==types[0]{
                            if best.as_ref().map_or(true,|old|{
                                let cmp=super::compare_values(&v,old,false,false);
                                if want_min{cmp==Ordering::Less}else{cmp==Ordering::Greater}
                            }){best=Some(v);}
                        }else if unique.insert(v.clone()){
                            if unique.len()>MAX_QUANTIFIED_DISTINCT{return Err(error("quantified WHERE distinct value limit"));}
                            terms.push(subquery_filter_literal(&n,op,v)?);
                        }
                    }
                    if let Some(v)=best{terms.push(subquery_filter_literal(&n,op,v)?);}
                    if null{terms.push(Compare(n.clone(),op,None));}
                    balanced_filter(terms,all)
                }
            }
            And(a,b)=>filter_join(self.resolve_subquery_filter(*a,relations,count)?,self.resolve_subquery_filter(*b,relations,count)?,true),
            Or(a,b)=>filter_join(self.resolve_subquery_filter(*a,relations,count)?,self.resolve_subquery_filter(*b,relations,count)?,false),
            Not(a)=>match self.resolve_subquery_filter(*a,relations,count)?{Constant(v)=>Constant(!v),a=>Not(Box::new(a))},
            other=>other,
        })
    }
}


impl Database{
    // A qualified correlated existential predicate is a semi/anti
    // join. Inner-local filters are evaluated once in a private source,
    // before matching; outer-local conjuncts remain WHERE predicates.
    // Never push an outer-dependent condition into an ANTI input.
    fn try_decorrelate_exists(&self,s:&mut Select,allow_private_source:bool)->Result<(),DatabaseError>{
        use sql::{Condition as C,JoinType,Scalar};
        use crate::predicate::Compare;
        if s.relations.len()!=1||!s.joins.is_empty()||!s.equalities.is_empty()||!s.range_comparisons.is_empty(){return Ok(());}
        fn conjuncts(c:C,out:&mut Vec<C>){
            match c{C::And(a,b)=>{conjuncts(*a,out);conjuncts(*b,out);},c=>out.push(c)}
        }
        // Only existing scalar predicate forms with local names may
        // move into the filtered input. OR/NOT remain intact.
        fn local(c:&C,bind:&impl Fn(&sql::Name)->bool)->bool{
            match c{
                C::Compare(n,..)|C::RealCompare(n,..)|C::TextCompare(n,..)|C::IsNull(n)|C::Truth(n)=>bind(n),
                C::Regex(r)=>bind(&r.column),C::Pattern(p)=>bind(&p.column),
                C::Constant(_)=>true,
                C::And(a,b)|C::Or(a,b)=>local(a,bind)&&local(b,bind),
                C::Not(a)=>local(a,bind),
                _=>false,
            }
        }
        let Some(filter)=s.filter.clone()else{return Ok(());};
        let mut terms=Vec::new();conjuncts(filter,&mut terms);
        let mut candidate=None;
        for (i,c) in terms.iter().enumerate(){
            let found=match c{
                C::SubqueryExists(src)=>Some((src,false)),
                C::Not(a)=>match a.as_ref(){C::SubqueryExists(src)=>Some((src,true)),_=>None},
                _=>None,
            };
            if let Some((source,anti))=found{
                if candidate.is_some(){return Ok(());}
                candidate=Some((i,source,anti));
            }
        }
        let Some((position,source,anti))=candidate else{return Ok(());};
        if terms.iter().enumerate().any(|(i,c)|i!=position&&!local(c,&|n|self.subquery_filter_type(n,&s.relations).is_ok())){return Ok(());}
        let mut q=parse_subquery(self,source)?;
        if q.relations.len()!=1||!q.ctes.is_empty()||!q.set_ops.is_empty()||!q.joins.is_empty()
            ||!q.equalities.is_empty()||!q.range_comparisons.is_empty()||!q.groups.is_empty()||q.distinct.is_some()||q.offset!=0
            ||q.grouping_sets.is_some()||q.having.is_some()||q.qualify.is_some()||q.limit.is_some()||!q.order.is_empty()
            ||q.distinct_args.iter().any(|&v|v){return Ok(());}
        let inner=&q.relations[0];let outer=&s.relations[0];
        if outer.alias==inner.alias||inner.derived.is_some()||inner.json_source.is_some()||inner.unnest_source.is_some()
            ||inner.series_source.is_some()||inner.ppr_source.is_some(){return Ok(());}
        if !q.items.iter().all(|i|matches!(i,Item::Star|Item::Expression(Scalar::Literal(Some(_)))|Item::Expression(Scalar::Boolean(_)))){
            return Ok(());
        }
        let Some(filter)=q.filter.take()else{return Ok(());};
        let mut predicates=Vec::new();conjuncts(filter,&mut predicates);
        let mut equalities=Vec::new();let mut ranges=Vec::new();let mut inner_filters=Vec::new();
        let mut mixed_exact=false;
        let mut key_columns=Vec::<sql::Name>::new();
        for p in predicates{
            if let C::ColumnCompare(a,op,b)=&p{
                let (left,right,op)=if a.qualifier.as_ref()==Some(&outer.alias)&&b.qualifier.as_ref()==Some(&inner.alias){
                    (a,b,*op)
                }else if b.qualifier.as_ref()==Some(&outer.alias)&&a.qualifier.as_ref()==Some(&inner.alias){
                    (b,a,match op{Compare::Lt=>Compare::Gt,Compare::Le=>Compare::Ge,Compare::Gt=>Compare::Lt,Compare::Ge=>Compare::Le,x=>*x})
                }else{return Ok(());};
                let lt=self.subquery_filter_type(left,&s.relations)?;
                let rt=self.subquery_filter_type(right,&q.relations)?;
                // Equality can share the canonical exact coordinate of
                // ordinary joins and scalar correlation quotients. Keep
                // the same common-domain guard as the scalar binder.
                // Ordered comparisons retain their existing admission.
                if lt!=rt{
                    if op!=Compare::Eq||super::relational::numeric_key_family(lt,rt)!=Some(true)||
                        super::typed_arithmetic::math_common_domain(&[lt,rt]).is_err(){return Ok(());}
                    mixed_exact=true;
                }else if !(lt.signed()||lt.unsigned()||lt.is_decimal()||lt.is_float()||
                    matches!(lt,LogicalType::HugeInt|LogicalType::UHugeInt|LogicalType::Varchar|LogicalType::Boolean))
                    ||lt.is_temporal(){return Ok(());}
                if !key_columns.contains(right){key_columns.push(right.clone());}
                if op==Compare::Eq{equalities.push((left.clone(),right.clone()));}
                else{ranges.push((left.clone(),op,right.clone()));}
            }else if local(&p,&|n|self.subquery_filter_type(n,&q.relations).is_ok()){
                inner_filters.push(p);
            }else{return Ok(());}
        }
        if equalities.is_empty()&&ranges.is_empty(){return Ok(());}
        // Comparison joins use a separate ordered-value path, not the
        // canonical equality overlay. Do not mix the contracts.
        if mixed_exact&&!ranges.is_empty(){return Ok(());}
        if !inner_filters.is_empty()&&!allow_private_source{return Ok(());}
        let mut relation=q.relations[0].clone();
        if !inner_filters.is_empty(){
            // The input only exposes key columns. Its aliases remain
            // stable; the generated catalog name cannot be user-written.
            let name=temporary_relation_name(&self.catalog,0,"exists_keys")?;
            q.filter=Some(balanced_filter(inner_filters,true));
            q.items=key_columns.into_iter().map(Item::Column).collect();
            q.aliases=vec![None;q.items.len()];q.distinct_args=vec![false;q.items.len()];
            relation.table=name.clone();
            s.ctes.push(sql::Cte{name,columns:None,source:q,recursive:false,key:None,payload:Vec::new()});
        }
        terms.remove(position);
        s.filter=if terms.is_empty(){None}else{Some(balanced_filter(terms,true))};
        s.relations.push(relation);
        s.equalities.extend(equalities);s.range_comparisons.extend(ranges);
        s.joins.push(if anti{JoinType::Anti}else{JoinType::Semi});
        Ok(())
    }
}


// Grouping extensions reuse the ordinary typed aggregation path.
// A grouping set is a bag-producing branch; omitted grouping keys
// are NULL in the output, not synthetic NULLs in the input.
const MAX_GROUPING_RESULT_CELLS:usize=8_388_608;
fn grouping_label(item:&Item,alias:&Option<String>,distinct:bool)->Result<String,DatabaseError>{
    if let Some(a)=alias{return Ok(a.clone());}
    let name=|a:Agg|match a{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Min=>"min",Agg::Max=>"max",Agg::Avg=>"avg"};
    let prefix=if distinct{"DISTINCT "}else{""};
    Ok(match item{
        Item::Column(n)=>n.column.clone(),
        Item::Aggregate(a,n)=>format!("{}({prefix}{})",name(*a),n.as_ref().map_or_else(||"*".into(),|n|n.column.clone())),
        Item::AggregateExpression(a,e)=>format!("{}({prefix}{})",name(*a),e.label()),
        _=>return Err(error("grouping extension requires columns or supported aggregates")),
    })
}
// Conservative first admission for computed grouping measures.
// Scalar arithmetic and casts are delegated to the established binder;
// arbitrary function calls retain their explicit unsupported boundary.
fn grouping_measure_safe(e:&sql::Scalar)->bool{
    use sql::Scalar::*;
    match e{
        Column(_)|Literal(_)|WideLiteral(_)|RealLiteral(_)|TextLiteral(_)|Boolean(_)=>true,
        Cast(a,..)|Not(a)=>grouping_measure_safe(a),
        Binary(_,a,b)|Logic(_,a,b)=>grouping_measure_safe(a)&&grouping_measure_safe(b),
        _=>false,
    }
}
impl Database{
    // Evaluate deterministic grouping expressions on real, filtered
    // input rows. Preserve the original column coordinates and alias
    // so aggregate measures and HAVING continue to bind normally.
    fn materialize_group_all(&mut self,s:&mut Select,cells:&mut usize,
        backups:&mut Vec<(String,Option<Entry>)>)->Result<(),DatabaseError>{
        if s.groups.iter().any(|g|g.qualifier.is_none()&&g.column==sql::GROUP_ALL_EXPANSION){
            if s.relations.len()!=1||!s.joins.is_empty()||s.grouping_sets.is_some(){
                return Err(error("computed GROUP BY ALL requires a single ordinary input"));
            }
            let relation=s.relations[0].clone();
            let entry=self.catalog.get(&relation.table).ok_or_else(||error("unknown GROUP BY ALL input"))?;
            let source_names=entry.names.clone();
            let source_types=entry.types.clone();
            let col=|name:String|sql::Name{qualifier:Some(relation.alias.clone()),column:name};
            // Rebuild grouping keys from the visible projection.
            // JOIN lowering expands stars and preserves their labels.
            // Canonicalize qualified and unqualified references so
            // projecting a column twice never creates two key lanes.
            let mut keys=Vec::new();
            let mut names=source_names.clone();
            let mut projected=source_names.iter().map(|n|Item::Column(col(n.clone()))).collect::<Vec<_>>();
            let mut items=Vec::new();let mut aliases=Vec::new();let mut distinct=Vec::new();
            for ((item,alias),d) in s.items.iter().cloned().zip(s.aliases.iter().cloned()).zip(s.distinct_args.iter().copied()){
                match item{
                    Item::Star=>{
                        for name in &source_names{
                            let n=col(name.clone());
                            if !keys.contains(&n){keys.push(n.clone());}
                            items.push(Item::Column(n));aliases.push(Some(name.clone()));distinct.push(false);
                        }
                    }
                    Item::Column(n)=>{
                        if n.qualifier.as_ref().is_some_and(|q|q!=&relation.alias)||!source_names.contains(&n.column){
                            return Err(error(format!("unknown GROUP BY ALL column {}",n.column)));
                        }
                        let key=col(n.column.clone());
                        if !keys.contains(&key){keys.push(key.clone());}
                        items.push(Item::Column(key));aliases.push(alias);distinct.push(d);
                    }
                    Item::Expression(sql::Scalar::ListCall(crate::list::Function::Statistical(stat),args))=>{
                        items.push(Item::Expression(sql::Scalar::ListCall(crate::list::Function::Statistical(stat),args)));
                        aliases.push(alias);distinct.push(d);
                    }
                    Item::Expression(e)=>{
                        if !grouping_measure_safe(&e){
                            return Err(error("GROUP BY ALL computed keys currently require deterministic arithmetic, casts or Boolean expressions"));
                        }
                        let mut ordinal=names.len();
                        let name=loop{
                            let name=format!("_group_all_value_{ordinal}");
                            if !names.contains(&name){break name;}
                            ordinal=ordinal.checked_add(1).ok_or_else(||error("GROUP BY ALL key overflow"))?;
                        };
                        let n=col(name.clone());keys.push(n.clone());
                        aliases.push(Some(alias.unwrap_or_else(||e.label())));
                        items.push(Item::Column(n));distinct.push(false);
                        names.push(name);projected.push(Item::Expression(e));
                    }
                    item=>{items.push(item);aliases.push(alias);distinct.push(d);}
                }
            }
            if names.len()>source_names.len(){
                let mut q=s.clone();
                q.ctes.clear();q.set_ops.clear();q.groups.clear();q.grouping_sets=None;
                q.having=None;q.qualify=None;q.order.clear();q.limit=None;q.offset=0;q.distinct=None;
                q.items=projected;q.aliases=names.iter().cloned().map(Some).collect();
                q.distinct_args=vec![false;q.items.len()];
                let types=self.ctas_core_types(&q)?;
                if types.get(..source_types.len())!=Some(source_types.as_slice())||types.len()!=names.len()||
                    wide::width(&types)>256{
                    return Err(error("GROUP BY ALL temporary schema width or type mismatch"));
                }
                let ResultSet::Rows{rows,..}=self.select(q)?else{return Err(error("GROUP BY ALL keys require rows"));};
                charge(cells,rows.len().max(1),wide::width(&types))?;
                let entry=self.build_cte(names,types,rows)?;
                let private=temporary_relation_name(&self.catalog,backups.len(),"group_all")?;
                self.catalog.insert(private.clone(),entry);backups.push((private.clone(),None));
                s.relations[0].table=private;
                // WHERE ran before grouping-key evaluation, exactly once.
                s.filter=None;
            }
            s.groups=keys;s.items=items;s.aliases=aliases;s.distinct_args=distinct;
        }
        for (_,rhs) in &mut s.set_ops{self.materialize_group_all(rhs,cells,backups)?;}
        Ok(())
    }
}
fn remap_having(c:&mut sql::Condition,resolve:&impl Fn(&sql::Name)->Result<usize,DatabaseError>)->Result<(),DatabaseError>{
    use sql::Condition::*;
    let n=match c{
        Compare(n,..)|RealCompare(n,..)|TextCompare(n,..)|IsNull(n)|Truth(n)=>n,
        Regex(s)=>&mut s.column,Pattern(s)=>&mut s.column,
        And(a,b)|Or(a,b)=>{remap_having(a,resolve)?;return remap_having(b,resolve);},
        Not(a)=>return remap_having(a,resolve),
        _=>return Err(error("HAVING subqueries and column-to-column comparisons are not yet supported")),
    };
    let slot=resolve(n)?;
    *n=sql::Name{qualifier:None,column:format!("_group_value_{slot}")};
    Ok(())
}
impl Database{
    // Resolve qualified and unqualified names to the same identity.
    fn grouping_column(&self,s:&Select,n:&sql::Name)->Result<(usize,usize),DatabaseError>{
        let visible=if s.joins.first().is_some_and(|j|j.existence()){1}else{s.relations.len()};
        let mut found=None;
        for (r,rel) in s.relations.iter().take(visible).enumerate(){
            if n.qualifier.as_ref().is_some_and(|q|q!=&rel.alias){continue;}
            let entry=self.catalog.get(&rel.table).ok_or_else(||error("unknown grouping source"))?;
            if let Some(i)=entry.names.iter().position(|v|v==&n.column){
                if found.is_some(){return Err(error("ambiguous grouping column"));}
                found=Some((r,i));
            }
        }
        found.ok_or_else(||error("unknown grouping column"))
    }
    pub(super) fn select_grouping_extensions(&mut self,mut s:Select)->Result<ResultSet,DatabaseError>{
        // DISTINCT is applied to visible result rows after HAVING,
        // never to grouping-set inputs or hidden aggregate columns.
        let distinct=s.distinct.take();
        if distinct.as_ref().is_some_and(|on|!on.is_empty()){return Err(error("DISTINCT ON with grouping extensions not yet supported"));}
        let sets=s.grouping_sets.take();
        let having=s.having.take();
        let order=std::mem::take(&mut s.order);let limit=s.limit.take();let offset=std::mem::take(&mut s.offset);
        let visible=s.items.len();
        let headings=s.items.iter().zip(&s.aliases).zip(&s.distinct_args)
            .map(|((i,a),d)|grouping_label(i,a,*d)).collect::<Result<Vec<_>,_>>()?;
        if let Some(h)=having.as_ref(){
            for (name,item,distinct) in &h.aggregates{
                // Repeated simple aggregates share their projected slot.
                // Computed aggregate expressions are left independent.
                let existing=s.items.iter().zip(&s.distinct_args).position(|(old,d)|{
                    if d!=distinct{return false;}
                    matches!((old,item),(Item::Aggregate(a,x),Item::Aggregate(b,y)) if a==b&&x==y)
                });
                if existing.is_none(){
                    s.items.push(item.clone());s.aliases.push(Some(name.clone()));s.distinct_args.push(*distinct);
                }
            }
        }
        let types=self.ctas_core_types(&s)?;
        if types.len()!=s.items.len(){return Err(error("grouping output width mismatch"));}
        if distinct.is_some()&&types[..visible].iter().any(|t|
            !(t.signed()||t.unsigned()||t.is_float()||t.is_decimal()||
                matches!(t,LogicalType::HugeInt|LogicalType::UHugeInt|LogicalType::Boolean|LogicalType::Varchar))){
            return Err(error("DISTINCT grouping output requires canonical numeric, boolean or text values"));
        }
        let group_keys=s.groups.iter().map(|n|self.grouping_column(&s,n)).collect::<Result<BTreeSet<_>,_>>()?;
        let is_aggregate=|i:&Item|matches!(i,Item::Aggregate(..)|Item::AggregateExpression(..));
        if !s.items.iter().any(is_aggregate)&&s.groups.is_empty()&&sets.is_none(){
            return Err(error("HAVING requires grouping or an aggregate"));
        }
        let mut projection_keys=Vec::with_capacity(s.items.len());
        for item in &s.items{
            match item{
                Item::Column(n)=>{
                    let key=self.grouping_column(&s,n)?;
                    if !group_keys.contains(&key){return Err(error("column must appear in GROUP BY"));}
                    projection_keys.push(Some(key));
                }
                Item::Aggregate(..)|Item::AggregateExpression(..)=>projection_keys.push(None),
                _=>return Err(error("unsupported grouping projection")),
            }
        }
        // Computed measures are independent of omitted grouping
        // coordinates: every branch evaluates them on its real input.
        // Do not admit effectful calls to this repeated-scan lowering.
        if sets.is_some()&&s.items.iter().any(|i|matches!(i,Item::AggregateExpression(_,e) if !grouping_measure_safe(e))){
            return Err(error("effectful or unsupported computed grouping-set measure"));
        }
        // Resolve HAVING against output aliases, grouping columns and
        // synthetic aggregate names. No ambiguous first-match binding.
        let resolve=|n:&sql::Name|->Result<usize,DatabaseError>{
            if let Some(h)=having.as_ref(){
                if let Some((_,item,distinct))=h.aggregates.iter().find(|(k,_,_)|n.qualifier.is_none()&&k==&n.column){
                    if let Some(i)=s.aliases.iter().position(|v|v.as_ref()==Some(&n.column)){return Ok(i);}
                    return s.items.iter().zip(&s.distinct_args).position(|(old,d)|d==distinct&&matches!((old,item),(Item::Aggregate(a,x),Item::Aggregate(b,y)) if a==b&&x==y))
                        .ok_or_else(||error("missing HAVING aggregate"));
                }
            }
            if n.qualifier.is_none(){
                let mut slots=headings.iter().enumerate().filter(|(_,h)|*h==&n.column).map(|(i,_)|i);
                if let Some(i)=slots.next(){
                    if slots.next().is_some(){return Err(error("ambiguous HAVING alias"));}
                    return Ok(i);
                }
            }
            let key=self.grouping_column(&s,n)?;
            projection_keys.iter().position(|k|*k==Some(key)).ok_or_else(||error("HAVING requires a projected grouping key"))
        };
        let mut predicate=having.as_ref().map(|h|h.predicate.clone());
        if let Some(p)=predicate.as_mut(){remap_having(p,&resolve)?;}
        let keys=super::bind_order(&order,&headings,|n|{
            let i=resolve(n)?;
            if i>=visible{return Err(error("ORDER BY requires a projected output"));}
            Ok(i)
        })?;
        let sets=sets.unwrap_or_else(||vec![s.groups.clone()]);
        if sets.len()>sql::MAX_GROUPING_SETS{return Err(error("grouping set limit"));}
        let mut all=Vec::new();
        // Preserve duplicate grouping sets (UNION ALL semantics).
        for set in sets{
            let included=set.iter().map(|n|self.grouping_column(&s,n)).collect::<Result<BTreeSet<_>,_>>()?;
            let mut q=s.clone();q.groups=set;
            let positions=projection_keys.iter().enumerate().filter_map(|(i,k)|
                k.map_or(true,|k|included.contains(&k)).then_some(i)).collect::<Vec<_>>();
            q.items=positions.iter().map(|&i|s.items[i].clone()).collect();
            q.aliases=positions.iter().map(|&i|s.aliases[i].clone()).collect();
            q.distinct_args=positions.iter().map(|&i|s.distinct_args[i]).collect();
            // The empty set returns one row even for an empty source.
            // A hidden COUNT also keeps key-only grouped branches on
            // the aggregation path when no visible key is retained.
            let dummy=q.items.is_empty()||!q.items.iter().any(is_aggregate);
            if dummy{q.items.push(Item::Aggregate(Agg::Count,None));q.aliases.push(Some("_group_dummy".into()));q.distinct_args.push(false);}
            let ResultSet::Rows{rows,..}=self.select(q)?else{return Err(error("grouping branch requires rows"));};
            let width=positions.len()+usize::from(dummy);
            if rows.iter().any(|r|r.len()!=width){return Err(error("grouping branch width mismatch"));}
            if rows.len()>self.limits.max_result_rows.saturating_sub(all.len())||
                rows.len()>MAX_GROUPING_RESULT_CELLS/types.len().max(1)-all.len().min(MAX_GROUPING_RESULT_CELLS/types.len().max(1)){
                return Err(QueryError::JoinOutputLimit.into());
            }
            for row in rows{
                let mut out=vec![Value::Null;types.len()];
                for (&i,v) in positions.iter().zip(row){out[i]=v;}
                all.push(out);
            }
        }
        if let Some(predicate)=predicate{
            // Run the established typed predicate engine on a private
            // aggregate relation. Carry row indices to retain original
            // logical result values and discard all hidden aggregates.
            let mut names=(0..types.len()).map(|i|format!("_group_value_{i}")).collect::<Vec<_>>();
            names.push("_group_row".into());
            let mut domains=types.clone();domains.push(LogicalType::BigInt);
            if all.len()>MAX_GROUPING_RESULT_CELLS/wide::width(&domains).max(1){return Err(QueryError::JoinOutputLimit.into());}
            let mut materialized=all.clone();
            for (i,r) in materialized.iter_mut().enumerate(){r.push(Value::Integer(i as i128));}
            let entry=self.build_cte(names,domains,materialized)?;
            let name=temporary_relation_name(&self.catalog,0,"having")?;
            self.catalog.insert(name.clone(),entry);
            let q=Select{main_tables:Vec::new(),ctes:Vec::new(),set_ops:Vec::new(),distinct:None,distinct_args:vec![false],
                items:vec![Item::Column(sql::Name{qualifier:None,column:"_group_row".into()})],
                relations:vec![sql::Relation{table:name.clone(),alias:name.clone(),json_source:None,series_source:None,
                    unnest_source:None,ppr_source:None,derived:None}],equalities:Vec::new(),range_comparisons:Vec::new(),join_expressions:Vec::new(),join_predicates:Vec::new(),asof:false,positional:false,using_join:None,using_columns:Vec::new(),joins:Vec::new(),
                filter:Some(predicate),groups:Vec::new(),grouping_sets:None,having:None,qualify:None,aliases:vec![None],
                order:Vec::new(),limit:None,offset:0};
            let result=self.select(q);
            self.catalog.remove(&name);
            let ResultSet::Rows{rows,..}=result?else{return Err(error("HAVING requires rows"));};
            let mut retained=Vec::with_capacity(rows.len());
            for row in rows{
                let [Value::Integer(i)]=row.as_slice()else{return Err(error("invalid HAVING row index"));};
                let i=usize::try_from(*i).map_err(|_|error("invalid HAVING row index"))?;
                retained.push(all.get(i).ok_or_else(||error("invalid HAVING row index"))?.clone());
            }
            all=retained;
        }
        if distinct.is_some(){
            let ordered=super::finish_rows(all,headings,&keys,0,None,self.limits.max_result_rows)?;
            super::distinct::finish_materialized(ordered,offset,limit,self.limits.max_result_rows)
        }else{
            super::finish_rows(all,headings,&keys,offset,limit,self.limits.max_result_rows)
        }
    }
}


impl Database{
    // Apply the ordinary typed predicate binder to computed window
    // values. Keep a row identity column so that hidden sort keys and
    // original value representations survive filtering.
    pub(super) fn qualify_window_rows(&mut self,mut predicate:sql::Condition,headings:&[String],
        types:&[LogicalType],rows:Vec<Vec<Value>>)->Result<Vec<Vec<Value>>,DatabaseError>{
        if headings.len()>types.len(){return Err(error("QUALIFY schema mismatch"));}
        let resolve=|n:&sql::Name|->Result<usize,DatabaseError>{
            if n.qualifier.is_some(){return Err(error("QUALIFY currently requires an unqualified projected name"));}
            let mut found=headings.iter().enumerate().filter(|(_,h)|*h==&n.column).map(|(i,_)|i);
            let slot=found.next().ok_or_else(||error("unknown QUALIFY output"))?;
            if found.next().is_some(){return Err(error("ambiguous QUALIFY output"));}
            Ok(slot)
        };
        remap_having(&mut predicate,&resolve)?;
        let mut names=(0..headings.len()).map(|i|format!("_group_value_{i}")).collect::<Vec<_>>();
        names.push("_qualify_row".into());
        let mut domains=types[..headings.len()].to_vec();domains.push(LogicalType::BigInt);
        if rows.len()>MAX_GROUPING_RESULT_CELLS/wide::width(&domains).max(1){return Err(QueryError::JoinOutputLimit.into());}
        let mut materialized=Vec::with_capacity(rows.len());
        for (i,row) in rows.iter().enumerate(){
            let mut values=row[..headings.len()].to_vec();values.push(Value::Integer(i as i128));materialized.push(values);
        }
        let entry=self.build_cte(names,domains,materialized)?;
        let name=temporary_relation_name(&self.catalog,0,"qualify")?;
        self.catalog.insert(name.clone(),entry);
        let q=Select{main_tables:Vec::new(),ctes:Vec::new(),set_ops:Vec::new(),distinct:None,distinct_args:vec![false],
            items:vec![Item::Column(sql::Name{qualifier:None,column:"_qualify_row".into()})],
            relations:vec![sql::Relation{table:name.clone(),alias:name.clone(),json_source:None,series_source:None,
                unnest_source:None,ppr_source:None,derived:None}],equalities:Vec::new(),range_comparisons:Vec::new(),join_expressions:Vec::new(),join_predicates:Vec::new(),asof:false,positional:false,using_join:None,using_columns:Vec::new(),joins:Vec::new(),
            filter:Some(predicate),groups:Vec::new(),grouping_sets:None,having:None,qualify:None,aliases:vec![None],
            order:Vec::new(),limit:None,offset:0};
        let result=self.select(q);
        self.catalog.remove(&name);
        let ResultSet::Rows{rows:ids,..}=result?else{return Err(error("QUALIFY requires rows"));};
        let mut keep=vec![false;rows.len()];
        for row in ids{
            let [Value::Integer(i)]=row.as_slice()else{return Err(error("invalid QUALIFY row identity"));};
            let i=usize::try_from(*i).map_err(|_|error("invalid QUALIFY row identity"))?;
            *keep.get_mut(i).ok_or_else(||error("invalid QUALIFY row identity"))?=true;
        }
        Ok(rows.into_iter().zip(keep).filter_map(|(r,k)|k.then_some(r)).collect())
    }
}


#[cfg(test)]
mod extended_exists_decorrelation_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn correlated_composite_keys_and_local_filters(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k BIGINT,g BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,g BIGINT,active BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1,1),(2,2,1),(3,2,2),(4,NULL,1),(5,2,1)").unwrap();
        db.execute("INSERT INTO b VALUES (2,1,1),(2,1,1),(2,2,0),(1,1,0),(NULL,1,1)").unwrap();
        let ids=|v:&[i128]|v.iter().map(|&x|vec![Value::Integer(x)]).collect::<Vec<_>>();
        let pred="SELECT 1 FROM b AS i WHERE i.k=o.k AND i.g=o.g AND (i.active=1 OR i.active=2)";
        assert_eq!(rows(&mut db,&format!("SELECT id FROM a AS o WHERE id>1 AND EXISTS({pred}) ORDER BY id")),ids(&[2,5]));
        assert_eq!(rows(&mut db,&format!("SELECT id FROM a AS o WHERE NOT EXISTS({pred}) ORDER BY id")),ids(&[1,3,4]));
        assert_eq!(db.catalog.len(),2);
        db.execute(&format!("CREATE TABLE out AS SELECT id FROM a AS o WHERE EXISTS({pred})")).unwrap();
        assert_eq!(rows(&mut db,"SELECT id FROM out ORDER BY id"),ids(&[2,5]));
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn mixed_exact_equality_exists_and_not_exists(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k BIGINT,g INTEGER)").unwrap();
        db.execute("CREATE TABLE b(k DECIMAL(20,2),g BIGINT,active BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,9007199254740992,1),(2,9007199254740993,1),(3,9007199254740993,2),(4,NULL,1),(5,9007199254740993,1),(6,-7,1),(7,9007199254740994,1)").unwrap();
        db.execute("INSERT INTO b VALUES (9007199254740993.00,1,1),(9007199254740993.00,1,1),(9007199254740993.01,2,1),(NULL,1,1),(-7.00,1,1),(9007199254740992.00,1,0)").unwrap();
        let pred="SELECT 1 FROM b AS i WHERE i.k=o.k AND o.g=i.g AND i.active=1";
        let ids=|v:&[i128]|v.iter().map(|&x|vec![Value::Integer(x)]).collect::<Vec<_>>();
        assert_eq!(rows(&mut db,&format!("SELECT o.id FROM a AS o WHERE EXISTS({pred}) ORDER BY o.id")),ids(&[2,5,6]));
        assert_eq!(rows(&mut db,&format!("SELECT o.id FROM a AS o WHERE NOT EXISTS({pred}) ORDER BY o.id")),ids(&[1,3,4,7]));
        assert_eq!(rows(&mut db,&format!("SELECT COUNT(*) FROM a AS o WHERE EXISTS({pred})")),vec![vec![Value::Count(3)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn mixed_correlation_range_and_anti_join(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k BIGINT,g BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,g BIGINT,active BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1,1),(2,3,1),(3,1,2),(4,NULL,1)").unwrap();
        db.execute("INSERT INTO b VALUES (2,1,1),(3,1,1),(4,2,0),(NULL,1,1)").unwrap();
        let ids=|v:&[i128]|v.iter().map(|&x|vec![Value::Integer(x)]).collect::<Vec<_>>();
        let pred="SELECT 1 FROM b AS i WHERE i.k>o.k AND o.g=i.g AND i.active=1";
        assert_eq!(rows(&mut db,&format!("SELECT o.id FROM a AS o WHERE EXISTS({pred}) ORDER BY o.id")),ids(&[1]));
        assert_eq!(rows(&mut db,&format!("SELECT o.id FROM a AS o WHERE NOT EXISTS({pred}) ORDER BY o.id")),ids(&[2,3,4]));
        assert_eq!(rows(&mut db,&format!("SELECT COUNT(*) FROM a AS o WHERE EXISTS({pred})")),vec![vec![Value::Count(1)]]);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod scalar_correlation_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn scalar_aggregates_reuse_duplicate_composite_keys(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k BIGINT,g BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,g BIGINT,v BIGINT,active BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1,1),(2,1,1),(3,2,1),(4,NULL,1)").unwrap();
        db.execute("INSERT INTO b VALUES (1,1,10,1),(1,1,20,1),(1,1,NULL,1),(1,2,90,1),(1,1,99,0)").unwrap();
        let pred="FROM b AS i WHERE i.k=o.k AND i.g=o.g AND i.active=1";
        let sql=format!("SELECT o.id,(SELECT COUNT(*) {pred}) AS n,(SELECT SUM(i.v) {pred}) AS total,(SELECT AVG(i.v) {pred}) AS mean FROM a AS o ORDER BY o.id");
        let i=Value::Integer;
        assert_eq!(rows(&mut db,&sql),vec![vec![i(1),i(3),i(30),Value::float(15.0)],vec![i(2),i(3),i(30),Value::float(15.0)],
            vec![i(3),i(0),Value::Null,Value::Null],vec![i(4),i(0),Value::Null,Value::Null]]);
        assert_eq!(db.catalog.len(),2);
        db.execute(&format!("CREATE TABLE out AS {sql}")).unwrap();
        assert_eq!(rows(&mut db,"SELECT id,n,total,mean FROM out ORDER BY id").len(),4);
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn scalar_column_cardinality_text_and_hidden_scope(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v VARCHAR)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(1),(2),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,'one'),(99,'unreferenced'),(99,'duplicate')").unwrap();
        let sql="SELECT *,(SELECT i.v FROM b AS i WHERE i.k=o.k) AS value FROM a AS o ORDER BY k";
        let ResultSet::Rows{columns,rows:r}=db.execute(sql).unwrap()else{panic!("rows");};
        assert_eq!(columns,vec!["k","value"]);
        assert_eq!(r,vec![vec![Value::Integer(1),Value::Text("one".into())];2].into_iter()
            .chain([vec![Value::Integer(2),Value::Null],vec![Value::Null,Value::Null]]).collect::<Vec<_>>());
        db.execute("INSERT INTO b VALUES (1,'two')").unwrap();
        assert!(db.execute(sql).is_err());
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod filtered_scalar_correlation_tests{
    use super::*;
    #[test]
    fn outer_filter_excludes_unneeded_scalar_cardinality_errors(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,active BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1),(1,1),(2,0),(3,1),(NULL,1)").unwrap();
        db.execute("INSERT INTO b VALUES (1,10),(2,20),(2,21)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT o.k,(SELECT i.v FROM b AS i WHERE i.k=o.k) AS v FROM a AS o WHERE o.active=1 ORDER BY o.k").unwrap()else{panic!("rows");};
        let i=Value::Integer;
        assert_eq!(rows,vec![vec![i(1),i(10)],vec![i(1),i(10)],vec![i(3),Value::Null],vec![Value::Null,Value::Null]]);
        assert_eq!(db.catalog.len(),2);
        assert!(db.execute("SELECT o.k,(SELECT i.v FROM b AS i WHERE i.k=o.k) FROM a AS o WHERE o.active=0").is_err());
        assert_eq!(db.catalog.len(),2);
        let ResultSet::Rows{rows,..}=db.execute("SELECT o.k,(SELECT COUNT(*) FROM b AS i WHERE i.k=o.k) FROM a AS o WHERE o.active=99").unwrap()else{panic!("rows");};
        assert!(rows.is_empty());
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod expression_scalar_correlation_tests{
    use super::*;
    #[test]
    fn aggregate_expression_reuses_composite_key_states(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT,w BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(1),(2)").unwrap();
        db.execute("INSERT INTO b VALUES (1,2,3),(1,4,5),(1,NULL,7)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT o.k,(SELECT COUNT(i.v+i.w) FROM b AS i WHERE i.k=o.k) AS n FROM a AS o ORDER BY o.k").unwrap()else{panic!("rows");};
        let i=Value::Integer;
        assert_eq!(rows,vec![vec![i(1),i(2)],vec![i(1),i(2)],vec![i(2),i(0)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn correlated_distinct_uses_parameter_local_quotients(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(1),(2),(3),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,7),(1,7),(1,9),(1,NULL),(2,7),(2,7),(3,NULL),(NULL,4)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT o.k,(SELECT COUNT(DISTINCT i.v) FROM b AS i WHERE i.k=o.k) AS n,(SELECT SUM(DISTINCT i.v) FROM b AS i WHERE i.k=o.k) AS s FROM a AS o ORDER BY o.k NULLS LAST").unwrap()else{panic!("rows");};
        let i=Value::Integer;let z=Value::Null;
        assert_eq!(rows,vec![vec![i(1),i(2),i(16)],vec![i(1),i(2),i(16)],vec![i(2),i(1),i(7)],vec![i(3),i(0),z.clone()],vec![z.clone(),i(0),z]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn scalar_distinct_checks_cardinality_after_quotient(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2),(3)").unwrap();
        db.execute("INSERT INTO b VALUES (1,7),(1,7),(2,NULL),(2,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT o.k,(SELECT DISTINCT i.v FROM b AS i WHERE i.k=o.k) AS v FROM a AS o ORDER BY o.k").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(7)],vec![Value::Integer(2),Value::Null],vec![Value::Integer(3),Value::Null]]);
        db.execute("INSERT INTO b VALUES (1,NULL)").unwrap();
        assert!(db.execute("SELECT (SELECT DISTINCT i.v FROM b AS i WHERE i.k=o.k) FROM a AS o").is_err());
        assert_eq!(db.catalog.len(),2);
    }

    #[test]
    fn plain_correlation_scan_does_not_materialize_inner_result(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2)").unwrap();
        db.execute("INSERT INTO b VALUES (1,7),(1,8),(3,9),(3,10),(NULL,4)").unwrap();
        db.limits.max_result_rows=2;
        let ResultSet::Rows{rows,..}=db.execute("SELECT o.k,(SELECT COUNT(*) FROM b AS i WHERE i.k=o.k) AS n,(SELECT SUM(i.v) FROM b AS i WHERE i.k=o.k) AS s FROM a AS o ORDER BY o.k").unwrap()else{panic!("rows");};
        let i=Value::Integer;
        assert_eq!(rows,vec![vec![i(1),i(2),i(15)],vec![i(2),i(0),Value::Null]]);
        assert_eq!(db.catalog.len(),2);
    }

    #[test]
    fn exact_mixed_correlation_keys_do_not_round_to_double(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,j INTEGER)").unwrap();
        db.execute("CREATE TABLE b(k DECIMAL(20,2),j BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (9007199254740992,1),(9007199254740993,1),(9007199254740993,2),(NULL,1)").unwrap();
        db.execute("INSERT INTO b VALUES (9007199254740992.00,1),(9007199254740993.00,1),(9007199254740993.00,1),(9007199254740993.01,2)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT o.k,o.j,(SELECT COUNT(*) FROM b AS i WHERE i.k=o.k AND i.j=o.j) AS n FROM a AS o ORDER BY o.k NULLS LAST,o.j").unwrap()else{panic!("rows");};
        let i=Value::Integer;
        assert_eq!(rows,vec![vec![i(9007199254740992),i(1),i(1)],vec![i(9007199254740993),i(1),i(2)],vec![i(9007199254740993),i(2),i(0)],vec![Value::Null,i(1),i(0)]]);
    }
    #[test]
    fn same_type_temporal_parameter_keys(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k DATE)").unwrap();
        db.execute("CREATE TABLE b(k DATE,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES ('2026-01-01'),('2026-01-02'),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES ('2026-01-01',3),('2026-01-01',4),(NULL,8)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT (SELECT COUNT(i.v) FROM b AS i WHERE i.k=o.k) AS n FROM a AS o ORDER BY o.k NULLS LAST").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2)],vec![Value::Integer(0)],vec![Value::Integer(0)]]);
    }

}


#[cfg(test)]
mod grouping_extension_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn computed_distinct_rollup_and_empty_grand_total(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(g BIGINT,x BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,1,2),(1,2,1),(2,3,4),(2,NULL,3)").unwrap();
        let i=Value::Integer;let n=Value::Null;
        assert_eq!(rows(&mut db,"SELECT g,SUM(x+y) AS s,COUNT(DISTINCT x+y) AS d FROM t GROUP BY ROLLUP(g) ORDER BY g NULLS LAST"),
            vec![vec![i(1),i(6),Value::Count(1)],vec![i(2),i(7),Value::Count(1)],vec![n.clone(),i(13),Value::Count(2)]]);
        assert_eq!(rows(&mut db,"SELECT g,SUM(x+y) AS s,COUNT(DISTINCT x+y) AS d FROM t WHERE g=99 GROUP BY ROLLUP(g)"),
            vec![vec![n.clone(),n,Value::Count(0)]]);
    }
    #[test]
    fn distinct_grouping_sets_after_having_before_slice(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(g BIGINT,x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,5),(1,5),(2,7)").unwrap();
        assert_eq!(rows(&mut db,"SELECT DISTINCT g FROM t GROUP BY GROUPING SETS ((g),(g),()) HAVING COUNT(*)>0 ORDER BY g NULLS LAST LIMIT 2 OFFSET 1"),
            vec![vec![Value::Integer(2)],vec![Value::Null]]);
        assert_eq!(rows(&mut db,"SELECT DISTINCT COUNT(*) AS n FROM t GROUP BY GROUPING SETS ((),())"),
            vec![vec![Value::Count(3)]]);
        assert_eq!(db.catalog.len(),1);
    }
}


#[cfg(test)]
mod correlation_mark_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn membership_truth_table(){
        let empty=HashSet::new();
        let null=HashSet::from([Value::Null]);
        let one=HashSet::from([Value::Integer(1)]);
        let mixed=HashSet::from([Value::Integer(1),Value::Null]);
        for neg in [false,true]{
            assert_eq!(membership_mark(Some(&empty),&Value::Null,&Value::Null,neg),Value::Boolean(neg));
            assert_eq!(membership_mark(None,&Value::Integer(2),&Value::Null,neg),Value::Boolean(neg));
            assert_eq!(membership_mark(Some(&one),&Value::Null,&Value::Null,neg),Value::Null);
            assert_eq!(membership_mark(Some(&null),&Value::Integer(2),&Value::Null,neg),Value::Null);
            assert_eq!(membership_mark(Some(&mixed),&Value::Integer(1),&Value::Null,neg),Value::Boolean(!neg));
            assert_eq!(membership_mark(Some(&mixed),&Value::Integer(2),&Value::Null,neg),Value::Null);
            assert_eq!(membership_mark(Some(&one),&Value::Integer(2),&Value::Null,neg),Value::Boolean(neg));
        }
    }
    #[test]
    fn projected_exists_and_not_exists_preserve_outer_bag(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,active BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1),(2,1),(3,2),(4,NULL),(5,3)").unwrap();
        db.execute("INSERT INTO b VALUES (1,1),(1,1),(2,0),(NULL,1)").unwrap();
        let sql="SELECT o.id,EXISTS(SELECT 1 FROM b AS i WHERE i.k=o.k AND i.active=1) AS present,NOT EXISTS(SELECT 1 FROM b AS i WHERE i.k=o.k AND i.active=1) AS absent FROM a AS o ORDER BY o.id";
        let expected=(1..=5).map(|i|vec![Value::Integer(i),Value::Boolean(i<=2),Value::Boolean(i>2)]).collect::<Vec<_>>();
        assert_eq!(rows(&mut db,sql),expected);
        db.execute(&format!("CREATE TABLE out AS {sql}")).unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt,LogicalType::Boolean,LogicalType::Boolean][..]));
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn correlated_in_and_not_in_null_and_empty_semantics(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1,7),(2,1,8),(3,1,NULL),(4,2,8),(5,3,NULL),(6,NULL,7),(7,1,7)").unwrap();
        db.execute("INSERT INTO b VALUES (1,7),(1,7),(1,NULL),(2,7),(NULL,7)").unwrap();
        let sql="SELECT o.id,o.x IN (SELECT i.v FROM b AS i WHERE i.k=o.k) AS m,o.x NOT IN (SELECT i.v FROM b AS i WHERE i.k=o.k) AS n FROM a AS o ORDER BY o.id";
        let b=Value::Boolean;let z=Value::Null;let i=Value::Integer;
        assert_eq!(rows(&mut db,sql),vec![vec![i(1),b(true),b(false)],vec![i(2),z.clone(),z.clone()],
            vec![i(3),z.clone(),z],vec![i(4),b(false),b(true)],vec![i(5),b(false),b(true)],
            vec![i(6),b(false),b(true)],vec![i(7),b(true),b(false)]]);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod correlation_mark_filter_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn membership_filter_and_boolean_composition(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1,7),(2,1,8),(3,1,NULL),(4,2,8),(5,3,NULL),(6,NULL,7)").unwrap();
        db.execute("INSERT INTO b VALUES (1,7),(1,NULL),(2,7)").unwrap();
        let pred="o.x IN (SELECT i.v FROM b AS i WHERE i.k=o.k)";
        let anti="o.x NOT IN (SELECT i.v FROM b AS i WHERE i.k=o.k)";
        let ids=|v:&[i128]|v.iter().map(|&x|vec![Value::Integer(x)]).collect::<Vec<_>>();
        assert_eq!(rows(&mut db,&format!("SELECT o.id FROM a AS o WHERE {pred} ORDER BY o.id")),ids(&[1]));
        assert_eq!(rows(&mut db,&format!("SELECT o.id FROM a AS o WHERE {anti} ORDER BY o.id")),ids(&[4,5,6]));
        assert_eq!(rows(&mut db,&format!("SELECT o.id FROM a AS o WHERE ({pred} OR o.id=2) ORDER BY o.id")),ids(&[1,2]));
        assert_eq!(rows(&mut db,&format!("SELECT o.id FROM a AS o WHERE NOT ({pred}) ORDER BY o.id")),ids(&[4,5,6]));
        assert_eq!(rows(&mut db,&format!("SELECT COUNT(*) FROM a AS o WHERE {anti}")),vec![vec![Value::Count(3)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn multiple_exists_and_star_do_not_expose_marks(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT)").unwrap();
        db.execute("CREATE TABLE c(k BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1),(2,2),(3,3),(4,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1),(2)").unwrap();
        db.execute("INSERT INTO c VALUES (2),(3)").unwrap();
        let p="EXISTS(SELECT 1 FROM b AS i WHERE i.k=o.k)";
        let q="EXISTS(SELECT 1 FROM c AS j WHERE j.k=o.k)";
        let sql=format!("SELECT * FROM a AS o WHERE {p} AND NOT {q} ORDER BY id");
        let ResultSet::Rows{columns,rows:r}=db.execute(&sql).unwrap()else{panic!("rows");};
        assert_eq!(columns,vec!["id","k"]);
        assert_eq!(r,vec![vec![Value::Integer(1),Value::Integer(1)]]);
        assert_eq!(rows(&mut db,&format!("SELECT id FROM a AS o WHERE {p} OR {q} ORDER BY id")),
            (1..=3).map(|i|vec![Value::Integer(i)]).collect::<Vec<_>>());
        db.execute(&format!("CREATE TABLE out AS {sql}")).unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt,LogicalType::BigInt][..]));
        assert_eq!(db.catalog.len(),4);
    }
}


#[cfg(test)]
mod correlation_numeric_mark_and_single_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn exact_mixed_membership_preserves_large_integer_identity(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k INTEGER,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v DECIMAL(20,2))").unwrap();
        db.execute("INSERT INTO a VALUES (1,1,9007199254740992),(2,1,9007199254740993),(3,2,9007199254740993),(4,1,NULL),(5,3,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,9007199254740993.00),(1,9007199254740993.01),(2,NULL)").unwrap();
        let p="o.x IN (SELECT i.v FROM b AS i WHERE i.k=o.k)";
        let b=Value::Boolean;let n=Value::Null;let i=Value::Integer;
        assert_eq!(rows(&mut db,&format!("SELECT o.id,{p} AS m FROM a AS o ORDER BY o.id")),
            vec![vec![i(1),b(false)],vec![i(2),b(true)],vec![i(3),n.clone()],vec![i(4),n],vec![i(5),b(false)]]);
        assert_eq!(rows(&mut db,&format!("SELECT o.id FROM a AS o WHERE {p} ORDER BY o.id")),vec![vec![i(2)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn scalar_limit_one_preserves_empty_result_and_unbounded_error(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(1),(2),(3),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,7),(1,7),(2,NULL)").unwrap();
        let i=Value::Integer;let z=Value::Null;
        let sql="SELECT o.k,(SELECT i.v FROM b AS i WHERE i.k=o.k LIMIT 1) AS v FROM a AS o ORDER BY o.k NULLS LAST";
        assert_eq!(rows(&mut db,sql),vec![vec![i(1),i(7)],vec![i(1),i(7)],vec![i(2),z.clone()],vec![i(3),z.clone()],vec![z.clone(),z]]);
        assert!(db.execute("SELECT (SELECT i.v FROM b AS i WHERE i.k=o.k) FROM a AS o").is_err());
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod quantified_correlation_port_tests{
    use super::*;
    use crate::predicate::Compare;
    #[test]
    fn extrema_against_three_valued_fold(){
        use Compare::*;
        let domain=[Value::Null,Value::Integer(-1),Value::Integer(0),Value::Integer(1)];
        for mask in 0..16{
            let mut state=QuantifiedMark::default();
            let mut rhs=Vec::new();
            for (i,v) in domain.iter().enumerate(){if mask&(1<<i)!=0{state.observe(v.clone());rhs.push(v);}}
            for lhs in &domain{
                for (cmp,all) in [(Eq,true),(Ne,false),(Lt,true),(Lt,false),(Le,true),(Le,false),
                    (Gt,true),(Gt,false),(Ge,true),(Ge,false)]{
                    let mut unknown=false;let mut result=all;
                    for v in &rhs{
                        if lhs==&Value::Null||**v==Value::Null{unknown=true;continue;}
                        let c=super::super::compare_values(lhs,v,false,false);
                        let b=match cmp{Eq=>c==Ordering::Equal,Ne=>c!=Ordering::Equal,Lt=>c==Ordering::Less,
                            Le=>c!=Ordering::Greater,Gt=>c==Ordering::Greater,Ge=>c!=Ordering::Less};
                        if b!=all{result=b;break;}
                    }
                    let expected=if result==all&&unknown{Value::Null}else{Value::Boolean(result)};
                    assert_eq!(state.evaluate(lhs,cmp,all),expected);
                }
            }
        }
    }
    #[test]
    fn correlated_quantifiers_in_projection_and_filter(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1,3),(2,1,1),(3,2,4),(4,3,NULL),(5,1,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,2),(1,4),(1,NULL),(2,4),(2,4)").unwrap();
        let sub="(SELECT i.v FROM b AS i WHERE i.k=o.k)";
        let sql=format!("SELECT o.id,o.x > ANY {sub} AS a,o.x < ALL {sub} AS b,o.x = ALL {sub} AS c,o.x <> ANY {sub} AS d FROM a AS o ORDER BY o.id");
        let ResultSet::Rows{rows,..}=db.execute(&sql).unwrap()else{panic!("rows");};
        let i=Value::Integer;let b=Value::Boolean;let n=Value::Null;
        assert_eq!(rows,vec![vec![i(1),b(true),b(false),b(false),b(true)],
            vec![i(2),n.clone(),n.clone(),b(false),b(true)],vec![i(3),b(false),b(false),b(true),b(false)],
            vec![i(4),b(false),b(true),b(true),b(false)],vec![i(5),n.clone(),n.clone(),n.clone(),n]]);
        let ResultSet::Rows{rows,..}=db.execute(&format!("SELECT o.id FROM a AS o WHERE o.x > ANY {sub} ORDER BY o.id")).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![i(1)]]);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod ordered_single_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn correlated_top_one_uses_hidden_sort_columns_and_null_order(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT,score BIGINT,active BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1),(2,1),(3,2),(4,3),(5,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,10,4,1),(1,20,7,1),(1,30,7,1),(1,99,100,0),(2,50,NULL,1),(2,60,1,1)").unwrap();
        let sql="SELECT o.id,(SELECT i.v FROM b AS i WHERE i.k=o.k AND i.active=1 ORDER BY i.score DESC NULLS LAST,i.v DESC LIMIT 1) AS best FROM a AS o ORDER BY o.id";
        let i=Value::Integer;let z=Value::Null;
        assert_eq!(rows(&mut db,sql),vec![vec![i(1),i(30)],vec![i(2),i(30)],vec![i(3),i(60)],vec![i(4),z.clone()],vec![i(5),z]]);
        db.execute(&format!("CREATE TABLE out AS {sql}")).unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt,LogicalType::BigInt][..]));
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn direct_scan_top_one_by_alias_position_and_null_first(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2),(3)").unwrap();
        db.execute("INSERT INTO b VALUES (1,8),(1,2),(2,4),(2,NULL)").unwrap();
        let i=Value::Integer;let z=Value::Null;
        assert_eq!(rows(&mut db,"SELECT o.k,(SELECT i.v AS x FROM b AS i WHERE i.k=o.k ORDER BY x ASC NULLS FIRST LIMIT 1) AS best FROM a AS o ORDER BY o.k"),
            vec![vec![i(1),i(2)],vec![i(2),z.clone()],vec![i(3),z]]);
        assert_eq!(rows(&mut db,"SELECT o.k,(SELECT i.v FROM b AS i WHERE i.k=o.k ORDER BY 1 DESC NULLS LAST LIMIT 1) AS best FROM a AS o ORDER BY o.k"),
            vec![vec![i(1),i(8)],vec![i(2),i(4)],vec![i(3),Value::Null]]);
    }
}


#[cfg(test)]
mod projected_range_exists_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn equality_partition_with_range_exists_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT,active BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1,3),(2,1,5),(3,2,2),(4,1,NULL),(5,NULL,1),(6,3,0),(7,1,3)").unwrap();
        db.execute("INSERT INTO b VALUES (1,2,1),(1,4,1),(1,99,0),(1,NULL,1),(2,NULL,1),(NULL,8,1)").unwrap();
        let p="EXISTS(SELECT 1 FROM b AS i WHERE i.k=o.k AND i.v>o.x AND i.active=1)";
        let sql=format!("SELECT o.id,{p} AS m,NOT {p} AS n FROM a AS o ORDER BY o.id");
        let expected=(1..=7).map(|i|{
            let matched=i==1||i==7;
            vec![Value::Integer(i),Value::Boolean(matched),Value::Boolean(!matched)]
        }).collect::<Vec<_>>();
        assert_eq!(rows(&mut db,&sql),expected);
        assert_eq!(rows(&mut db,&format!("SELECT o.id FROM a AS o WHERE {p} OR o.id=2 ORDER BY o.id")),
            [1,2,7].into_iter().map(|i|vec![Value::Integer(i)]).collect::<Vec<_>>());
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn global_range_exists_and_not_equal(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2),(3),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (2),(NULL)").unwrap();
        let b=Value::Boolean;let i=Value::Integer;
        let sql="SELECT o.x,EXISTS(SELECT 1 FROM b AS i WHERE o.x<i.v) AS less,EXISTS(SELECT 1 FROM b AS i WHERE o.x<>i.v) AS different FROM a AS o ORDER BY o.x NULLS LAST";
        assert_eq!(rows(&mut db,sql),vec![vec![i(1),b(true),b(true)],vec![i(2),b(false),b(false)],
            vec![i(3),b(false),b(true)],vec![Value::Null,b(false),b(false)]]);
        db.execute("DELETE FROM b").unwrap();
        assert_eq!(rows(&mut db,sql),vec![vec![i(1),b(false),b(false)],vec![i(2),b(false),b(false)],
            vec![i(3),b(false),b(false)],vec![Value::Null,b(false),b(false)]]);
    }
}


#[cfg(test)]
mod offset_single_port_tests{
    use super::*;
    #[test]
    fn bounded_prefix_is_local_to_parameter_class(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v BIGINT,score BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(1),(2),(3),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,10,3),(1,20,9),(1,30,7),(1,40,NULL),(2,50,5)").unwrap();
        let i=Value::Integer;let z=Value::Null;
        let sql="SELECT o.k,(SELECT i.v FROM b AS i WHERE i.k=o.k ORDER BY i.score DESC NULLS LAST LIMIT 1 OFFSET 1) AS v FROM a AS o ORDER BY o.k NULLS LAST";
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![i(1),i(30)],vec![i(1),i(30)],vec![i(2),z.clone()],vec![i(3),z.clone()],vec![z.clone(),z]]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT o.k,(SELECT i.v FROM b AS i WHERE i.k=o.k LIMIT 1 OFFSET 1) AS v FROM a AS o ORDER BY o.k NULLS LAST").unwrap()else{panic!("rows");};
        assert_eq!(rows[0][1],i(20));assert_eq!(rows[1][1],i(20));assert_eq!(rows[2][1],Value::Null);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod mixed_quantified_exact_port_tests{
    use super::*;
    #[test]
    fn exact_mixed_quantifiers_and_range_exists(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,v DECIMAL(20,2))").unwrap();
        db.execute("INSERT INTO a VALUES (1,1,9007199254740992),(2,1,9007199254740993),(3,2,9007199254740993),(4,3,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,9007199254740993.00),(1,9007199254740993.01),(2,9007199254740993.00),(2,NULL)").unwrap();
        let sub="(SELECT i.v FROM b AS i WHERE i.k=o.k)";
        let sql=format!("SELECT o.id,o.x < ANY {sub} AS m,o.x = ALL {sub} AS a,EXISTS(SELECT 1 FROM b AS i WHERE i.k=o.k AND i.v>o.x) AS e FROM a AS o ORDER BY o.id");
        let ResultSet::Rows{rows,..}=db.execute(&sql).unwrap()else{panic!("rows");};
        let i=Value::Integer;let b=Value::Boolean;
        assert_eq!(rows,vec![vec![i(1),b(true),b(false),b(true)],vec![i(2),b(true),b(false),b(true)],
            vec![i(3),Value::Null,Value::Null,b(false)],vec![i(4),b(false),b(true),b(false)]]);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod multi_reference_recursive_port_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn multiple_anchors_and_two_frontier_occurrences(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(x BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1)").unwrap();
        db.execute("INSERT INTO b VALUES (2)").unwrap();
        let sql="WITH RECURSIVE t(x) AS (SELECT x FROM a UNION ALL SELECT x FROM b UNION SELECT CAST(l.x+r.x AS BIGINT) FROM t l JOIN t r ON l.x=r.x WHERE l.x<8) SELECT x FROM t ORDER BY x";
        assert_eq!(rows(&mut db,sql),[1,2,4,8].into_iter().map(|n|vec![Value::Integer(n)]).collect::<Vec<_>>());
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn duplicate_frontier_occurrences_preserve_union_all_bag(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed(x BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1),(1)").unwrap();
        let sql="WITH RECURSIVE t(x) AS (SELECT x FROM seed UNION ALL SELECT CAST(l.x+r.x AS BIGINT) FROM t l JOIN t r ON l.x=r.x WHERE l.x<2) SELECT x,COUNT(*) FROM t GROUP BY x ORDER BY x";
        assert_eq!(rows(&mut db,sql),vec![vec![Value::Integer(1),Value::Count(2)],vec![Value::Integer(2),Value::Count(4)]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn recursive_using_binding_and_empty_anchor(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed(k BIGINT)").unwrap();
        db.execute("CREATE TABLE edge(k BIGINT,n BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1)").unwrap();
        db.execute("INSERT INTO edge VALUES (1,2),(2,3)").unwrap();
        let sql="WITH RECURSIVE t(k) AS (SELECT k FROM seed UNION SELECT n FROM t JOIN edge USING(k)) SELECT k FROM t ORDER BY k";
        assert_eq!(rows(&mut db,sql),[1,2,3].into_iter().map(|n|vec![Value::Integer(n)]).collect::<Vec<_>>());
        db.execute("DELETE FROM seed").unwrap();
        assert!(rows(&mut db,sql).is_empty());
        let bad="WITH RECURSIVE t(k) AS (SELECT k FROM seed UNION SELECT n FROM t JOIN edge USING(missing)) SELECT k FROM t";
        assert!(db.execute(bad).is_err());
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod derived_recursive_reference_port_tests{
    use super::*;
    #[test]
    fn recursive_frontier_inside_derived_relation(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed(x BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1)").unwrap();
        let sql="WITH RECURSIVE t(x) AS (SELECT x FROM seed UNION ALL SELECT CAST(d.x+1 AS BIGINT) FROM (SELECT * FROM t) d WHERE d.x<4) SELECT x FROM t ORDER BY x";
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        assert_eq!(rows,[1,2,3,4].into_iter().map(|n|vec![Value::Integer(n)]).collect::<Vec<_>>());
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn nested_anchor_self_reference_is_rejected_without_catalog_damage(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (9)").unwrap();
        let sql="WITH RECURSIVE t(x) AS (SELECT x FROM (SELECT * FROM t) d UNION ALL SELECT CAST(x+1 AS BIGINT) FROM t WHERE x<3) SELECT x FROM t";
        assert!(db.execute(sql).is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(9)]]);
        assert_eq!(db.catalog.len(),1);
    }
}


#[cfg(test)]
mod recursive_domain_embedding_tests{
    use super::*;
    #[test]
    fn exact_integer_into_decimal_anchor_and_declared_narrowing_guard(){
        let ty=crate::numeric::DecimalType::new(21,2).unwrap();
        let anchor=[LogicalType::Decimal(ty)];
        let candidate=[LogicalType::BigInt];
        let values=vec![vec![Value::Integer(9007199254740993)],vec![Value::Integer(-7)],vec![Value::Null]];
        let rows=normalize_recursive_candidates(values,&anchor,&candidate).unwrap();
        assert_eq!(rows,vec![
            vec![Value::Decimal(crate::numeric::Decimal::from_scaled(ty,900719925474099300).unwrap())],
            vec![Value::Decimal(crate::numeric::Decimal::from_scaled(ty,-700).unwrap())],
            vec![Value::Null],
        ]);
        assert!(check_recursive_domains(&candidate,&anchor).is_err());
        assert!(check_recursive_domains(&[LogicalType::Float],&[LogicalType::Double]).is_err());
        assert!(check_recursive_domains(&[LogicalType::Double],&candidate).is_err());
        assert!(check_recursive_domains(&[],&candidate).is_err());
    }
    #[test]
    fn recursive_decimal_anchor_admits_integer_candidate_and_deduplicates(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed(x DECIMAL(21,2))").unwrap();
        db.execute("CREATE TABLE edge(a DECIMAL(21,2),b BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1.00)").unwrap();
        db.execute("INSERT INTO edge VALUES (1.00,2),(2.00,3),(3.00,1)").unwrap();
        let sql="WITH RECURSIVE t(x) AS (SELECT x FROM seed UNION SELECT e.b FROM t JOIN edge e ON t.x=e.a) SELECT x FROM t ORDER BY x";
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        let ty=crate::numeric::DecimalType::new(21,2).unwrap();
        assert_eq!(rows,[100,200,300].into_iter().map(|n|vec![Value::Decimal(crate::numeric::Decimal::from_scaled(ty,n).unwrap())]).collect::<Vec<_>>());
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod recursive_typed_sum_port_tests{
    use super::*;
    #[test]
    fn decimal_payload_accumulates_exactly_across_epochs(){
        let input=crate::numeric::DecimalType::new(20,2).unwrap();
        let target=crate::numeric::DecimalType::new(38,2).unwrap();
        let types=[LogicalType::BigInt,LogicalType::Decimal(input)];
        let r=|n|vec![Value::Integer(1),Value::Decimal(crate::numeric::Decimal::from_scaled(input,n).unwrap())];
        let out=|n|vec![Value::Integer(1),Value::Decimal(crate::numeric::Decimal::from_scaled(target,n).unwrap())];
        let mut state=RecursionState::new(Some(vec![0]),false,10,3);
        state.keyed.as_mut().unwrap().payload=vec![(1,Agg::Sum)];
        assert_eq!(state.admit(vec![r(900719925474099300),r(1)],&types).unwrap(),vec![out(900719925474099301)]);
        assert_eq!(state.admit(vec![r(-1)],&types).unwrap(),vec![out(900719925474099300)]);
        assert!(state.admit(vec![vec![Value::Integer(1),Value::Null]],&types).unwrap().is_empty());
        assert_eq!(state.rows,vec![out(900719925474099300)]);
    }
    #[test]
    fn floating_payload_uses_shared_sum_and_preserves_null(){
        let types=[LogicalType::BigInt,LogicalType::Double];
        let r=|v|vec![Value::Integer(1),v];
        let mut state=RecursionState::new(Some(vec![0]),false,10,2);
        state.keyed.as_mut().unwrap().payload=vec![(1,Agg::Sum)];
        assert_eq!(state.admit(vec![r(Value::Null)],&types).unwrap(),vec![r(Value::Null)]);
        assert_eq!(state.admit(vec![r(Value::float(1.5)),r(Value::float(2.25))],&types).unwrap(),vec![r(Value::float(3.75))]);
        assert_eq!(state.admit(vec![r(Value::float(-0.75))],&types).unwrap(),vec![r(Value::float(3.0))]);
    }
    #[test]
    fn decimal_payload_overflow_does_not_wrap(){
        let t=crate::numeric::DecimalType::new(38,0).unwrap();
        let types=[LogicalType::BigInt,LogicalType::Decimal(t)];
        let row=|v|vec![Value::Integer(1),Value::Decimal(crate::numeric::Decimal::from_scaled(t,v).unwrap())];
        let mut state=RecursionState::new(Some(vec![0]),true,10,3);
        state.keyed.as_mut().unwrap().payload=vec![(1,Agg::Sum)];
        state.admit(vec![row(10i128.pow(38)-1)],&types).unwrap();
        assert!(state.admit(vec![row(1)],&types).is_err());
    }
}


#[cfg(test)]
mod recursive_subquery_reference_port_tests{
    use super::*;
    #[test]
    fn references_in_scalar_and_quantified_queries_are_counted(){
        let db=Database::default();
        let q=parse_subquery(&db,"SELECT (SELECT MAX(x) FROM recurring.t) AS v FROM t WHERE x IN (SELECT x FROM recurring.t)").unwrap();
        assert_eq!(references(&db,&q,"t",0).unwrap(),1);
        assert_eq!(references(&db,&q,&sql::recurring_name("t"),0).unwrap(),2);
        let q=parse_subquery(&db,"SELECT x FROM seed WHERE NOT EXISTS (SELECT x FROM t)").unwrap();
        assert_eq!(references(&db,&q,"t",0).unwrap(),1);
    }
    #[test]
    fn anchor_subquery_self_reference_cannot_read_shadowed_catalog(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(x BIGINT)").unwrap();
        db.execute("CREATE TABLE seed(x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (9)").unwrap();
        db.execute("INSERT INTO seed VALUES (1)").unwrap();
        let sql="WITH RECURSIVE t(x) AS (SELECT x FROM seed WHERE EXISTS (SELECT x FROM t) UNION ALL SELECT CAST(x+1 AS BIGINT) FROM t WHERE x<3) SELECT x FROM t";
        assert!(db.execute(sql).is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(9)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn recurring_snapshot_is_available_inside_exists(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed(x BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1)").unwrap();
        let sql="WITH RECURSIVE t(x) AS (SELECT x FROM seed UNION ALL SELECT CAST(x+1 AS BIGINT) FROM t WHERE x<3 AND EXISTS (SELECT x FROM recurring.t)) SELECT x FROM t ORDER BY x";
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1)],vec![Value::Integer(2)],vec![Value::Integer(3)]]);
        assert_eq!(db.catalog.len(),1);
    }
}


#[cfg(test)]
mod shared_scalar_unit_tests{
    use super::*;
    #[test]
    fn large_values_bag_reuses_one_statement_local_unit(){
        let mut db=Database::default();
        let data=(0..1024).map(|i|format!("({})",i%16)).collect::<Vec<_>>().join(",");
        let query=parse_subquery(&db,&format!("VALUES {data}")).unwrap();
        db.with_ctes(query,|db,s|{
            let table=&s.relations[0].table;
            assert_eq!(db.catalog.len(),1);
            assert!(s.set_ops.iter().all(|(_,q)|q.relations[0].table==*table));
            let ResultSet::Rows{rows,..}=db.select(s)?else{panic!("rows");};
            assert_eq!(rows.len(),1024);
            assert_eq!(rows[1023],vec![Value::Integer(15)]);
            Ok(())
        }).unwrap();
        assert!(db.catalog.is_empty());
    }
    #[test]
    fn scalar_unit_reuse_does_not_merge_user_ranges(){
        let mut db=Database::default();
        let q=parse_subquery(&db,"VALUES (8),(9) UNION ALL SELECT range FROM range(3)").unwrap();
        db.with_ctes(q,|db,s|{
            assert_eq!(db.catalog.len(),2);
            let ResultSet::Rows{rows,..}=db.select(s)?else{panic!("rows");};
            assert_eq!(rows,vec![8,9,0,1,2].into_iter().map(|n|vec![Value::Integer(n)]).collect::<Vec<_>>());
            Ok(())
        }).unwrap();
        assert!(db.catalog.is_empty());
    }
}


#[cfg(test)]
mod recursive_interval_identity_tests{
    use super::*;
    fn interval(months:i32,days:i32)->Value{
        Value::Interval(crate::temporal::Interval{months,days,micros:0})
    }
    #[test]
    fn union_equivalent_intervals_terminate_without_rewriting_payload(){
        let types=[LogicalType::Interval];
        let mut s=RecursionState::new(None,false,10,2);
        assert_eq!(s.admit(vec![vec![interval(1,0)]],&types).unwrap(),vec![vec![interval(1,0)]]);
        assert!(s.admit(vec![vec![interval(0,30)]],&types).unwrap().is_empty());
        assert_eq!(s.rows,vec![vec![interval(1,0)]]);
        let mut all=RecursionState::new(None,true,10,2);
        all.admit(vec![vec![interval(1,0)],vec![interval(0,30)]],&types).unwrap();
        assert_eq!(all.rows.len(),2);
    }
    #[test]
    fn keyed_intervals_share_slot_but_preserve_last_raw_payload(){
        let types=[LogicalType::Interval,LogicalType::BigInt];
        let mut s=RecursionState::new(Some(vec![0]),false,10,3);
        s.admit(vec![vec![interval(1,0),Value::Integer(1)]],&types).unwrap();
        let delta=s.admit(vec![vec![interval(0,30),Value::Integer(2)]],&types).unwrap();
        assert_eq!(s.rows,vec![vec![interval(0,30),Value::Integer(2)]]);
        assert_eq!(delta,s.rows);
        assert_eq!(s.dirty,vec![0]);
    }
    #[test]
    fn recursive_interval_union_reaches_equivalent_anchor(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x INTERVAL)").unwrap();
        db.execute("INSERT INTO a VALUES ('1 month')").unwrap();
        let sql="WITH RECURSIVE t(x) AS (TABLE a UNION SELECT CAST('30 days' AS INTERVAL) FROM t) TABLE t";
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![interval(1,0)]]);
        assert_eq!(db.catalog.len(),1);
    }
}


#[cfg(test)]
mod normalized_temporal_correlation_tests{
    use super::*;
    #[test]
    fn mixed_temporal_delimiters_and_quantified_marks(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k DATE,t TIMESTAMP_S)").unwrap();
        db.execute("CREATE TABLE b(k TIMESTAMP_MS,t TIMESTAMP_MS)").unwrap();
        db.execute("INSERT INTO a VALUES (1,'1970-01-01','1970-01-01 00:00:00'),(2,'1970-01-01','1970-01-01 00:00:01'),(3,'1970-01-02',NULL),(4,NULL,'1970-01-01 00:00:00')").unwrap();
        db.execute("INSERT INTO b VALUES ('1970-01-01 00:00:00','1970-01-01 00:00:00.000'),('1970-01-01 00:00:00','1970-01-01 00:00:00.500'),('1970-01-01 00:00:00',NULL)").unwrap();
        let sub="(SELECT i.t FROM b AS i WHERE i.k=o.k)";
        let q=format!("SELECT o.id,o.t IN {sub} AS m,o.t < ANY {sub} AS a,EXISTS(SELECT 1 FROM b AS i WHERE i.k=o.k AND i.t>o.t) AS e,(SELECT COUNT(*) FROM b AS i WHERE i.k=o.k) AS n FROM a AS o ORDER BY o.id");
        let ResultSet::Rows{rows,..}=db.execute(&q).unwrap()else{panic!("rows");};
        let i=Value::Integer;let b=Value::Boolean;
        assert_eq!(rows,vec![vec![i(1),b(true),b(true),b(true),i(3)],
            vec![i(2),Value::Null,Value::Null,b(false),i(3)],
            vec![i(3),b(false),b(false),b(false),i(0)],
            vec![i(4),b(false),b(false),b(false),i(0)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn interval_delimiter_and_membership_use_normalized_identity(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,k INTERVAL,x INTERVAL)").unwrap();
        db.execute("CREATE TABLE b(k INTERVAL,x INTERVAL)").unwrap();
        db.execute("INSERT INTO a VALUES (1,'1 month','2 days'),(2,'30 days','48 hours'),(3,'1 day','2 days')").unwrap();
        db.execute("INSERT INTO b VALUES ('720 hours','48 hours')").unwrap();
        let q="SELECT o.id,o.x IN (SELECT i.x FROM b AS i WHERE i.k=o.k) AS m,EXISTS(SELECT 1 FROM b AS i WHERE i.k=o.k) AS e FROM a AS o ORDER BY o.id";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Boolean(true),Value::Boolean(true)],
            vec![Value::Integer(2),Value::Boolean(true),Value::Boolean(true)],
            vec![Value::Integer(3),Value::Boolean(false),Value::Boolean(false)]]);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod using_chain_port_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->(Vec<String>,Vec<Vec<Value>>){
        let ResultSet::Rows{columns,rows}=db.execute(q).unwrap()else{panic!("rows");};(columns,rows)
    }
    #[test]
    fn full_using_prefix_merges_key_before_next_join(){
        let mut db=Database::default();
        for sql in ["CREATE TABLE a(k BIGINT,x BIGINT)","CREATE TABLE b(k BIGINT,y BIGINT)","CREATE TABLE c(k BIGINT,z BIGINT)",
            "INSERT INTO a VALUES (1,10),(2,20),(NULL,90)","INSERT INTO b VALUES (2,200),(3,300)",
            "INSERT INTO c VALUES (3,3000),(4,4000)"]{db.execute(sql).unwrap();}
        let i=Value::Integer;let z=Value::Null;
        let (names,out)=rows(&mut db,"SELECT * FROM a FULL JOIN b USING(k) FULL JOIN c USING(k) ORDER BY k NULLS LAST");
        assert_eq!(names,vec!["k","x","y","z"]);
        assert_eq!(out,vec![vec![i(1),i(10),z.clone(),z.clone()],vec![i(2),i(20),i(200),z.clone()],
            vec![i(3),z.clone(),i(300),i(3000)],vec![i(4),z.clone(),z.clone(),i(4000)],vec![z.clone(),i(90),z.clone(),z.clone()]]);
        assert_eq!(rows(&mut db,"SELECT k,a.k,b.k,c.k FROM a FULL JOIN b USING(k) LEFT JOIN c USING(k) WHERE k=3").1,
            vec![vec![i(3),z,i(3),i(3)]]);
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn natural_resolves_prefix_schema_and_semi_does_not_expose_right(){
        let mut db=Database::default();
        for sql in ["CREATE TABLE a(k BIGINT,x BIGINT)","CREATE TABLE b(k BIGINT,y BIGINT)","CREATE TABLE c(k BIGINT,y BIGINT,z BIGINT)",
            "INSERT INTO a VALUES (1,10),(2,20)","INSERT INTO b VALUES (1,30),(1,40),(2,50)",
            "INSERT INTO c VALUES (1,40,400),(2,99,900)"]{db.execute(sql).unwrap();}
        let i=Value::Integer;
        let (names,out)=rows(&mut db,"SELECT * FROM a JOIN b USING(k) NATURAL JOIN c");
        assert_eq!(names,vec!["k","x","y","z"]);assert_eq!(out,vec![vec![i(1),i(10),i(40),i(400)]]);
        let (names,out)=rows(&mut db,"SELECT * FROM a SEMI JOIN b USING(k) ANTI JOIN c USING(k)");assert_eq!(names,vec!["k","x"]);assert!(out.is_empty());
        assert!(db.execute("SELECT b.y FROM a SEMI JOIN b USING(k) JOIN c USING(k)").is_err());
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn mixed_on_and_using_bind_merged_prefix_and_preserve_ambiguity(){
        let mut db=Database::default();
        for sql in ["CREATE TABLE a(k BIGINT,x BIGINT)","CREATE TABLE b(k BIGINT,y BIGINT)","CREATE TABLE c(j BIGINT,z BIGINT)",
            "INSERT INTO a VALUES (1,10)","INSERT INTO b VALUES (2,20)","INSERT INTO c VALUES (2,200),(3,300)"]{db.execute(sql).unwrap();}
        assert_eq!(rows(&mut db,"SELECT k,c.z FROM a FULL JOIN b USING(k) JOIN c ON k=c.j OR a.x=999").1,vec![vec![Value::Integer(2),Value::Integer(200)]]);
        assert!(db.execute("SELECT k FROM a JOIN b ON a.k=b.k JOIN c USING(k)").is_err());
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn right_using_primary_type_and_ctas_consumer(){
        let mut db=Database::default();
        for sql in ["CREATE TABLE a(k INTEGER)","CREATE TABLE b(k BIGINT)","CREATE TABLE c(k BIGINT)",
            "INSERT INTO a VALUES (1)","INSERT INTO b VALUES (2)","INSERT INTO c VALUES (2)"]{db.execute(sql).unwrap();}
        db.execute("CREATE TABLE out AS SELECT k FROM a RIGHT JOIN b USING(k) JOIN c USING(k)").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt][..]));
        assert_eq!(rows(&mut db,"TABLE out").1,vec![vec![Value::Integer(2)]]);
        assert_eq!(db.catalog.len(),4);
    }
}


#[cfg(test)]
mod using_chain_scope_tests{
    use super::*;
    #[test]
    fn using_chain_as_right_set_operand_is_lowered_in_scope(){
        let mut db=Database::default();
        for sql in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT)","CREATE TABLE c(k BIGINT)","CREATE TABLE seed(k BIGINT)",
            "INSERT INTO a VALUES (1),(2)","INSERT INTO b VALUES (2),(3)","INSERT INTO c VALUES (2),(2)","INSERT INTO seed VALUES (9)"]{
            db.execute(sql).unwrap();
        }
        let q="SELECT k FROM seed UNION ALL SELECT k FROM a JOIN b USING(k) JOIN c USING(k) ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2)],vec![Value::Integer(2)],vec![Value::Integer(9)]]);
        assert_eq!(db.catalog.len(),4);
    }
    #[test]
    fn later_natural_binding_failure_restores_all_private_prefixes(){
        let mut db=Database::default();
        for sql in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT)","CREATE TABLE c(z BIGINT)",
            "INSERT INTO a VALUES (1)","INSERT INTO b VALUES (1)","INSERT INTO c VALUES (1)"]{db.execute(sql).unwrap();}
        assert!(db.execute("SELECT * FROM a JOIN b USING(k) NATURAL JOIN c").is_err());
        assert_eq!(db.catalog.len(),3);
        assert!(db.catalog.keys().all(|n|!n.starts_with('\0')));
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM a JOIN b USING(k) JOIN c ON k=z").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Count(1)]]);
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn full_chain_grouping_uses_one_visible_key_with_bag_counts(){
        let mut db=Database::default();
        for sql in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT)","CREATE TABLE c(k BIGINT)",
            "INSERT INTO a VALUES (1),(1),(NULL)","INSERT INTO b VALUES (1),(2)","INSERT INTO c VALUES (2),(2),(NULL)"]{db.execute(sql).unwrap();}
        let ResultSet::Rows{rows,..}=db.execute("SELECT k,COUNT(*) FROM a FULL JOIN b USING(k) FULL JOIN c USING(k) GROUP BY k ORDER BY k NULLS LAST").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Count(2)],vec![Value::Integer(2),Value::Count(2)],vec![Value::Null,Value::Count(2)]]);
        assert_eq!(db.catalog.len(),3);
    }
}


#[cfg(test)]
mod derived_lateral_port_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn scalar_lateral_preserves_duplicates_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (2),(2),(NULL)").unwrap();
        assert_eq!(rows(&mut db,"SELECT a.x,d.y FROM a CROSS JOIN LATERAL (SELECT a.x+1 AS y) d ORDER BY 1 NULLS LAST"),
            vec![vec![Value::Integer(2),Value::Integer(3)],vec![Value::Integer(2),Value::Integer(3)],vec![Value::Null,Value::Null]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn left_lateral_top_one_is_parameter_local(){
        let mut db=Database::default();
        for sql in ["CREATE TABLE a(id BIGINT,k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1,1),(2,2),(3,3),(4,NULL)",
            "INSERT INTO b VALUES (1,10),(1,20),(2,30)"]{db.execute(sql).unwrap();}
        let q="SELECT a.id,d.v FROM a LEFT JOIN LATERAL (SELECT b.v FROM b WHERE b.k=a.k ORDER BY b.v DESC LIMIT 1) d ON TRUE ORDER BY a.id";
        assert_eq!(rows(&mut db,q),vec![vec![Value::Integer(1),Value::Integer(20)],vec![Value::Integer(2),Value::Integer(30)],
            vec![Value::Integer(3),Value::Null],vec![Value::Integer(4),Value::Null]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn lateral_aggregate_empty_schema_and_cleanup(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT)").unwrap();
        db.execute("INSERT INTO b VALUES (1),(1)").unwrap();
        let q="SELECT a.k,d.n FROM a LEFT JOIN LATERAL (SELECT COUNT(*) AS n FROM b WHERE b.k=a.k) d ON TRUE ORDER BY a.k";
        assert!(rows(&mut db,q).is_empty());
        db.execute("INSERT INTO a VALUES (1),(2)").unwrap();
        assert_eq!(rows(&mut db,q),vec![vec![Value::Integer(1),Value::Integer(2)],vec![Value::Integer(2),Value::Integer(0)]]);
        assert!(db.execute("SELECT * FROM a CROSS JOIN LATERAL (SELECT a.absent AS x) d").is_err());
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod lateral_on_scope_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn left_on_is_applied_after_parameter_local_limit(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT,cutoff BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1,15),(2,40),(3,0)","INSERT INTO b VALUES (1,10),(1,20),(2,30)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a LEFT JOIN LATERAL (SELECT b.v FROM b WHERE b.k=a.k ORDER BY b.v DESC LIMIT 1) d ON d.v>a.cutoff ORDER BY a.k";
        assert_eq!(rows(&mut db,q),vec![vec![Value::Integer(1),Value::Integer(20)],vec![Value::Integer(2),Value::Null],vec![Value::Integer(3),Value::Null]]);
        let q="SELECT a.k,d.v FROM a LEFT JOIN LATERAL (SELECT b.v FROM b WHERE b.k=a.k ORDER BY b.v DESC LIMIT 1) d ON d.v<a.cutoff ORDER BY a.k";
        assert_eq!(rows(&mut db,q),vec![vec![Value::Integer(1),Value::Null],vec![Value::Integer(2),Value::Integer(30)],vec![Value::Integer(3),Value::Null]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn local_columns_shadow_outer_unqualified_names(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT)","INSERT INTO a VALUES (2)",
            "INSERT INTO b VALUES (1),(2),(3)"]{db.execute(q).unwrap();}
        let q="SELECT d.v FROM a CROSS JOIN LATERAL (SELECT k AS v FROM b WHERE k<a.k) d";
        assert_eq!(rows(&mut db,q),vec![vec![Value::Integer(1)]]);
        assert_eq!(rows(&mut db,"SELECT d.v FROM a CROSS JOIN LATERAL (SELECT a.k AS v) d"),vec![vec![Value::Integer(2)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn dependent_on_boolean_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2),(NULL)").unwrap();
        db.execute("CREATE TABLE out AS SELECT a.k,d.v FROM a LEFT JOIN LATERAL (SELECT a.k+1 AS v) d ON d.v=2 OR a.k IS NULL").unwrap();
        assert_eq!(rows(&mut db,"TABLE out ORDER BY k NULLS LAST"),vec![vec![Value::Integer(1),Value::Integer(2)],vec![Value::Integer(2),Value::Null],vec![Value::Null,Value::Null]]);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod lateral_support_quotient_tests{
    use super::*;
    #[test]
    fn support_tracks_local_shadowing_order_and_unknown_calls(){
        let db=Database::default();
        let outer=vec!["k".into(),"id".into(),"threshold".into()];
        let local=vec!["k".into(),"v".into()];
        let q=parse_subquery(&db,"SELECT v AS result FROM b WHERE k=a.k AND v>a.threshold ORDER BY result LIMIT 1").unwrap();
        assert_eq!(Database::lateral_support(&q,"a",&outer,&[local]),Some(vec![0,2]));
        let q=parse_subquery(&db,"SELECT a.k+1 AS v").unwrap();
        assert_eq!(Database::lateral_support(&q,"a",&outer,&[Vec::new()]),Some(vec![0]));
        let q=parse_subquery(&db,"SELECT random() AS v").unwrap();
        assert_eq!(Database::lateral_support(&q,"a",&outer,&[Vec::new()]),None);
    }
    #[test]
    fn quotient_preserves_outer_bag_and_post_invocation_filter(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(id BIGINT,k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1,1),(2,1),(3,2),(4,NULL)",
            "INSERT INTO b VALUES (1,5),(1,8),(2,9)"]{db.execute(q).unwrap();}
        let q="SELECT a.id,d.v FROM a LEFT JOIN LATERAL (SELECT b.v FROM b WHERE b.k=a.k ORDER BY b.v DESC LIMIT 1) d ON d.v>a.id ORDER BY a.id";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(8)],vec![Value::Integer(2),Value::Integer(8)],
            vec![Value::Integer(3),Value::Integer(9)],vec![Value::Integer(4),Value::Null]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn repeated_parameter_rows_can_exceed_original_invocation_limit(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("INSERT INTO a SELECT CAST(7 AS BIGINT) FROM range(4097)").unwrap();
        let q="SELECT COUNT(*) FROM a CROSS JOIN LATERAL (SELECT a.k+1 AS v) d";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Count(4097)]]);
        assert_eq!(db.catalog.len(),1);
    }
}


#[cfg(test)]
mod lateral_parameter_projection_tests{
    use super::*;
    #[test]
    fn zero_support_reuses_constant_bag_and_keeps_outer_columns(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(id BIGINT,unused VARCHAR)","CREATE TABLE b(v BIGINT)",
            "INSERT INTO a VALUES (1,'a'),(2,'b'),(3,NULL)","INSERT INTO b VALUES (4),(4),(5)"]{db.execute(q).unwrap();}
        let q="SELECT a.id,a.unused,d.v FROM a CROSS JOIN LATERAL (SELECT v FROM b ORDER BY v LIMIT 2) d ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        let expected=[(1,Value::Text("a".into())),(2,Value::Text("b".into())),(3,Value::Null)].into_iter()
            .flat_map(|(id,v)|vec![vec![Value::Integer(id),v.clone(),Value::Integer(4)],vec![Value::Integer(id),v,Value::Integer(4)]])
            .collect::<Vec<_>>();
        assert_eq!(rows,expected);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn projection_admits_wide_inputs_when_only_one_parameter_is_used(){
        let mut db=Database::default();
        let columns=(0..130).map(|i|format!("c{i} BIGINT")).collect::<Vec<_>>().join(",");
        let values=(0..130).map(|i|i.to_string()).collect::<Vec<_>>().join(",");
        db.execute(&format!("CREATE TABLE a({columns})")).unwrap();
        db.execute(&format!("CREATE TABLE b({columns})")).unwrap();
        db.execute(&format!("INSERT INTO a VALUES ({values})")).unwrap();
        db.execute(&format!("INSERT INTO b VALUES ({values})")).unwrap();
        // Inspect the dependent stage with a narrow consumer, without
        // requiring a physical 260-column materialization of the
        // original outer and inner inputs.
        let q="SELECT a.c129,d.v FROM a CROSS JOIN LATERAL (SELECT b.c0 AS v FROM b WHERE b.c1=a.c1) d";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(129),Value::Integer(0)]]);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod dependent_overlay_tests{
    use super::*;
    #[test]
    fn singleton_overlay_reuses_local_encodings_and_dictionary(){
        let mut db=Database::default();
        for q in ["CREATE TABLE b(k BIGINT,v VARCHAR)","CREATE TABLE p(x BIGINT,y BIGINT)",
            "INSERT INTO b SELECT range,'payload' FROM range(64)","INSERT INTO p VALUES (17,NULL)"]{db.execute(q).unwrap();}
        let q=parse_subquery(&db,"SELECT * FROM b CROSS JOIN p").unwrap();
        let names=vec!["k".into(),"v".into(),"x".into(),"y".into()];
        let types=vec![LogicalType::BigInt,LogicalType::Varchar,LogicalType::BigInt,LogicalType::BigInt];
        let mut cells=0;
        let e=db.dependent_overlay(&q,&names,&types,&mut cells).unwrap().unwrap();
        assert_eq!(e.rows,64);
        let a=db.catalog["b"].table.block_at(0).unwrap();
        let z=e.table.block_at(0).unwrap();
        assert_eq!(a.column(0).unwrap().encoding(),z.column(0).unwrap().encoding());
        assert_eq!(z.column(2).unwrap().encoding(),crate::predicate::Encoding::Constant);
        assert_eq!(z.column(2).unwrap().get(63),Some(17));
        assert_eq!(z.column(3).unwrap().get(63),None);
        assert_eq!(super::super::wide_select::read_value_at(&z,LogicalType::Varchar,&e.dictionary,1,63),Value::Text("payload".into()));
        assert!(cells<64*4);
    }
    #[test]
    fn empty_parameter_has_empty_typed_overlay_and_text_is_rebased(){
        let mut db=Database::default();
        for q in ["CREATE TABLE b(k BIGINT)","CREATE TABLE p(x BIGINT)","CREATE TABLE t(x VARCHAR)",
            "INSERT INTO b VALUES (1),(2)","INSERT INTO t VALUES ('a')"]{db.execute(q).unwrap();}
        let names=vec!["k".into(),"x".into()];
        let q=parse_subquery(&db,"SELECT * FROM b CROSS JOIN p").unwrap();
        let e=db.dependent_overlay(&q,&names,&[LogicalType::BigInt;2],&mut 0).unwrap().unwrap();
        assert_eq!(e.rows,0);assert_eq!(e.table.column_count(),2);
        let q=parse_subquery(&db,"SELECT * FROM b CROSS JOIN t").unwrap();
        let e=db.dependent_overlay(&q,&names,&[LogicalType::BigInt,LogicalType::Varchar],&mut 0).unwrap().unwrap();
        assert_eq!(e.rows,2);
        let b=e.table.block_at(0).unwrap();
        assert_eq!(super::super::wide_select::read_value_at(&b,LogicalType::Varchar,&e.dictionary,1,1),Value::Text("a".into()));
    }
    #[test]
    fn dependent_overlay_preserves_inner_local_limit_and_empty_count(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,v VARCHAR)",
            "INSERT INTO a VALUES (1),(3)","INSERT INTO b VALUES (1,'a'),(1,'b'),(2,'c')"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a LEFT JOIN LATERAL (SELECT b.v FROM b WHERE b.k=a.k ORDER BY b.v DESC LIMIT 1) d ON TRUE ORDER BY a.k";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("b".into())],vec![Value::Integer(3),Value::Null]]);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod dependent_dictionary_overlay_tests{
    use super::*;
    #[test]
    fn equal_source_ids_do_not_conflate_different_logical_values(){
        let mut db=Database::default();
        for q in ["CREATE TABLE b(t VARCHAR,x BIGINT[])","CREATE TABLE p(t VARCHAR,x BIGINT[])",
            "INSERT INTO b VALUES ('local',[1,NULL]),('parameter',[2,3])",
            "INSERT INTO p VALUES ('parameter',[2,3])"]{db.execute(q).unwrap();}
        let q=parse_subquery(&db,"SELECT * FROM b CROSS JOIN p").unwrap();
        let names=vec!["lt".into(),"lx".into(),"pt".into(),"px".into()];
        let types=[LogicalType::Varchar,LogicalType::BigIntList,LogicalType::Varchar,LogicalType::BigIntList];
        let e=db.dependent_overlay(&q,&names,&types,&mut 0).unwrap().unwrap();
        let block=e.table.block_at(0).unwrap();
        let read=|col,row|super::super::wide_select::read_value_at(&block,types[col],&e.dictionary,col,row);
        assert_eq!(read(0,0),Value::Text("local".into()));
        assert_eq!(read(2,0),Value::Text("parameter".into()));
        assert_eq!(read(1,0),Value::BigIntList(vec![Some(1),None].into()));
        assert_eq!(read(3,0),Value::BigIntList(vec![Some(2),Some(3)].into()));
        assert_eq!(e.dictionary.len(),2);assert_eq!(e.dictionary.blob_len(),2);
    }
    #[test]
    fn text_parameter_lateral_preserves_local_filter_and_null_extension(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(id BIGINT,k VARCHAR)","CREATE TABLE b(k VARCHAR,v BIGINT)",
            "INSERT INTO a VALUES (1,'b'),(2,'a'),(3,NULL),(4,'missing')",
            "INSERT INTO b VALUES ('a',2),('b',4),('b',5)"]{db.execute(q).unwrap();}
        let q="SELECT a.id,d.v FROM a LEFT JOIN LATERAL (SELECT b.v FROM b WHERE b.k=a.k ORDER BY b.v DESC LIMIT 1) d ON TRUE ORDER BY a.id";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(5)],vec![Value::Integer(2),Value::Integer(2)],
            vec![Value::Integer(3),Value::Null],vec![Value::Integer(4),Value::Null]]);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod derived_lateral_chain_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn chained_lateral_references_original_and_prior_derived_columns(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (2),(2),(NULL)").unwrap();
        let q="SELECT a.k,d.v,e.w FROM a CROSS JOIN LATERAL (SELECT a.k+1 AS v) d CROSS JOIN LATERAL (SELECT d.v+a.k AS w) e ORDER BY 1 NULLS LAST";
        assert_eq!(rows(&mut db,q),vec![vec![Value::Integer(2),Value::Integer(3),Value::Integer(5)];2]
            .into_iter().chain([vec![Value::Null,Value::Null,Value::Null]]).collect::<Vec<_>>());
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn chain_retains_null_extended_prefix_and_stage_local_limits(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(2),(3)","INSERT INTO b VALUES (1,5),(1,8),(2,9)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v,e.w FROM a LEFT JOIN LATERAL (SELECT b.v FROM b WHERE b.k=a.k ORDER BY b.v DESC LIMIT 1) d ON d.v<9 CROSS JOIN LATERAL (SELECT d.v+1 AS w) e ORDER BY 1";
        assert_eq!(rows(&mut db,q),vec![vec![Value::Integer(1),Value::Integer(8),Value::Integer(9)],
            vec![Value::Integer(2),Value::Null,Value::Null],vec![Value::Integer(3),Value::Null,Value::Null]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn ordinary_stage_and_lateral_chain_ctas_and_error_cleanup(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT)","INSERT INTO a VALUES (1),(2)",
            "INSERT INTO b VALUES (1),(1)"]{db.execute(q).unwrap();}
        db.execute("CREATE TABLE out AS SELECT a.k,d.v FROM a LEFT JOIN b ON a.k=b.k CROSS JOIN LATERAL (SELECT b.k+a.k AS v) d").unwrap();
        assert_eq!(rows(&mut db,"TABLE out ORDER BY 1"),vec![vec![Value::Integer(1),Value::Integer(2)],
            vec![Value::Integer(1),Value::Integer(2)],vec![Value::Integer(2),Value::Null]]);
        assert!(db.execute("SELECT * FROM a JOIN b ON a.k=b.k CROSS JOIN LATERAL (SELECT k+1 AS v) d").is_err());
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn empty_prefix_still_binds_chain_schema(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE out AS SELECT e.w FROM a CROSS JOIN LATERAL (SELECT a.k+1 AS v) d CROSS JOIN LATERAL (SELECT d.v+1 AS w) e").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt][..]));
        assert!(rows(&mut db,"TABLE out").is_empty());
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod lateral_chain_analytical_scope_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn later_parameter_scope_supports_window_and_qualify(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(2),(3)","INSERT INTO b VALUES (2,10),(2,20),(3,30)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,e.v,e.rn FROM a CROSS JOIN LATERAL (SELECT a.k+1 AS k) d LEFT JOIN LATERAL (SELECT b.v AS v,ROW_NUMBER() OVER (PARTITION BY b.k ORDER BY b.v DESC) AS rn FROM b WHERE b.k=d.k QUALIFY rn=1) e ON TRUE ORDER BY a.k";
        let result=rows(&mut db,q);
        assert_eq!(result.len(),3);
        assert_eq!(&result[0][..2],&[Value::Integer(1),Value::Integer(20)]);
        assert_eq!(&result[1][..2],&[Value::Integer(2),Value::Integer(30)]);
        assert_eq!(result[2],vec![Value::Integer(3),Value::Null,Value::Null]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn later_parameter_scope_supports_having_and_grouping(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(2),(3)","INSERT INTO b VALUES (2,10),(2,20),(3,30)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,e.n FROM a CROSS JOIN LATERAL (SELECT a.k+1 AS k) d LEFT JOIN LATERAL (SELECT COUNT(*) AS n FROM b WHERE b.k=d.k GROUP BY b.k HAVING COUNT(*)>1) e ON TRUE ORDER BY a.k";
        let result=rows(&mut db,q);
        assert_eq!(result,vec![vec![Value::Integer(1),Value::Integer(2)],vec![Value::Integer(2),Value::Null],vec![Value::Integer(3),Value::Null]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn semi_stage_hides_right_columns_from_later_parameters(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT)",
            "INSERT INTO a VALUES (1),(2)","INSERT INTO b VALUES (1),(1)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a SEMI JOIN b ON a.k=b.k CROSS JOIN LATERAL (SELECT a.k+1 AS v) d";
        assert_eq!(rows(&mut db,q),vec![vec![Value::Integer(1),Value::Integer(2)]]);
        assert!(db.execute("SELECT * FROM a SEMI JOIN b ON a.k=b.k CROSS JOIN LATERAL (SELECT b.k AS v) d").is_err());
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod lateral_multi_inner_tests{
    use super::*;
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn local_join_then_parameter_filter_and_top_one(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,j BIGINT)","CREATE TABLE c(j BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(2),(3)","INSERT INTO b VALUES (1,10),(1,20),(2,30)",
            "INSERT INTO c VALUES (10,5),(20,9),(30,7)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a LEFT JOIN LATERAL (SELECT c.v FROM b JOIN c ON b.j=c.j WHERE b.k=a.k ORDER BY c.v DESC LIMIT 1) d ON TRUE ORDER BY a.k";
        assert_eq!(rows(&mut db,q),vec![vec![Value::Integer(1),Value::Integer(9)],vec![Value::Integer(2),Value::Integer(7)],vec![Value::Integer(3),Value::Null]]);
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn local_outer_join_and_shadowing_preserve_nulls(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT,v BIGINT)","CREATE TABLE b(k BIGINT,j BIGINT)","CREATE TABLE c(j BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1,100),(2,200)","INSERT INTO b VALUES (1,10),(2,20)","INSERT INTO c VALUES (10,7)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (SELECT v FROM b LEFT JOIN c ON b.j=c.j WHERE b.k=a.k) d ORDER BY a.k";
        assert_eq!(rows(&mut db,q),vec![vec![Value::Integer(1),Value::Integer(7)],vec![Value::Integer(2),Value::Null]]);
        assert!(db.execute("SELECT * FROM a CROSS JOIN LATERAL (SELECT j FROM b JOIN c ON b.j=c.j) d").is_err());
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn later_stage_with_multiple_local_inputs(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,j BIGINT)","CREATE TABLE c(j BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(2)","INSERT INTO b VALUES (2,10),(3,20)","INSERT INTO c VALUES (10,7),(20,9)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,e.v FROM a CROSS JOIN LATERAL (SELECT a.k+1 AS k) d CROSS JOIN LATERAL (SELECT c.v FROM b JOIN c ON b.j=c.j WHERE b.k=d.k) e ORDER BY a.k";
        assert_eq!(rows(&mut db,q),vec![vec![Value::Integer(1),Value::Integer(7)],vec![Value::Integer(2),Value::Integer(9)]]);
        assert_eq!(db.catalog.len(),3);
    }
}


#[cfg(test)]
mod dependent_local_prefix_tests{
    use super::*;
    #[test]
    fn local_prefix_preserves_left_join_bag_and_original_names(){
        let mut db=Database::default();
        for q in ["CREATE TABLE b(k BIGINT,j BIGINT)","CREATE TABLE c(j BIGINT,v BIGINT)",
            "INSERT INTO b VALUES (1,10),(2,20)","INSERT INTO c VALUES (10,7),(10,8)"]{db.execute(q).unwrap();}
        let q=parse_subquery(&db,"SELECT c.v FROM b LEFT JOIN c ON b.j=c.j").unwrap();
        let e=db.dependent_local_prefix(&q,&mut 0).unwrap().unwrap();
        assert_eq!(e.rows,3);
        assert_eq!(e.names,vec!["_using_0_0","_using_0_1","_using_1_0","_using_1_1"]);
        assert_eq!(db.catalog.len(),2);
        let q=parse_subquery(&db,"SELECT c.v FROM b JOIN c ON b.j=c.j OR b.k=2").unwrap();
        let e=db.dependent_local_prefix(&q,&mut 0).unwrap().unwrap();
        assert_eq!(e.rows,4);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn shared_prefix_with_multiple_parameter_classes_and_duplicate_outer_rows(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,j BIGINT)","CREATE TABLE c(j BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(1),(2),(3)","INSERT INTO b VALUES (1,10),(2,20)",
            "INSERT INTO c VALUES (10,7),(10,8)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.n FROM a CROSS JOIN LATERAL (SELECT COUNT(c.v) AS n FROM b LEFT JOIN c ON b.j=c.j WHERE b.k=a.k) d ORDER BY a.k";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2)],vec![Value::Integer(1),Value::Integer(2)],
            vec![Value::Integer(2),Value::Integer(0)],vec![Value::Integer(3),Value::Integer(0)]]);
        assert_eq!(db.catalog.len(),3);
    }
}


#[cfg(test)]
mod deterministic_local_on_tests{
    use super::*;
    #[test]
    fn computed_and_boolean_local_on_share_prefix(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,j BIGINT)","CREATE TABLE c(j BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(1),(2),(3)","INSERT INTO b VALUES (1,9),(2,20)",
            "INSERT INTO c VALUES (10,7),(10,8)"]{db.execute(q).unwrap();}
        let inner=parse_subquery(&db,"SELECT COUNT(c.v) AS n FROM b LEFT JOIN c ON b.j+1=c.j OR b.j IS NULL WHERE b.k=a.k").unwrap();
        let schemas=vec![vec!["k".into(),"j".into()],vec!["j".into(),"v".into()]];
        assert_eq!(Database::lateral_support(&inner,"a",&["k".into()],&schemas),Some(vec![0]));
        let e=db.dependent_local_prefix(&inner,&mut 0).unwrap().unwrap();
        assert_eq!(e.rows,3);
        let q="SELECT a.k,d.n FROM a CROSS JOIN LATERAL (SELECT COUNT(c.v) AS n FROM b LEFT JOIN c ON b.j+1=c.j OR b.j IS NULL WHERE b.k=a.k) d ORDER BY a.k";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2)],vec![Value::Integer(1),Value::Integer(2)],
            vec![Value::Integer(2),Value::Integer(0)],vec![Value::Integer(3),Value::Integer(0)]]);
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn stage_scope_rejects_outer_and_hidden_inputs(){
        let db=Database::default();
        let schemas=vec![vec!["k".into()],vec!["k".into()],vec!["k".into()]];
        let good=parse_subquery(&db,"SELECT b.k FROM b SEMI JOIN c ON b.k=c.k LEFT JOIN d ON b.k=d.k OR d.k IS NULL").unwrap();
        assert!(Database::local_on_is_deterministic(&good,&schemas));
        let hidden=parse_subquery(&db,"SELECT b.k FROM b SEMI JOIN c ON b.k=c.k LEFT JOIN d ON c.k=d.k OR d.k IS NULL").unwrap();
        assert!(!Database::local_on_is_deterministic(&hidden,&schemas));
        let mut outer=good.clone();
        outer.join_predicates.push((2,sql::Scalar::Column(sql::Name{qualifier:Some("a".into()),column:"k".into()})));
        assert!(!Database::local_on_is_deterministic(&outer,&schemas));
        assert_eq!(Database::lateral_support(&outer,"a",&["k".into()],&schemas),Some(vec![0]));
    }
}


#[cfg(test)]
mod grouped_lateral_support_tests{
    use super::*;
    #[test]
    fn hidden_having_aggregate_adds_its_outer_parameter_to_support(){
        let db=Database::default();
        let outer=vec!["k".into(),"threshold".into(),"unused".into()];
        let schemas=vec![vec!["k".into(),"v".into()]];
        let q=parse_subquery(&db,"SELECT b.k,COUNT(*) AS n FROM b WHERE b.k=a.k GROUP BY b.k HAVING SUM(a.threshold)>0").unwrap();
        assert_eq!(Database::lateral_support(&q,"a",&outer,&schemas),Some(vec![0,1]));
        let q=parse_subquery(&db,"SELECT a.k AS k, a.threshold IS NULL AS missing FROM b").unwrap();
        assert_eq!(Database::lateral_support(&q,"a",&outer,&schemas),Some(vec![0,1]));
    }
    #[test]
    fn grouped_lateral_preserves_parameter_specific_having_and_outer_duplicates(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT,threshold BIGINT,unused BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1,1,7),(1,1,8),(1,-1,9),(2,1,0)","INSERT INTO b VALUES (1,10),(1,20),(2,30)"]{db.execute(q).unwrap();}
        let q="SELECT a.unused,d.n FROM a LEFT JOIN LATERAL (SELECT b.k,COUNT(*) AS n FROM b WHERE b.k=a.k GROUP BY b.k HAVING SUM(a.threshold)>0) d ON TRUE ORDER BY a.unused";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(0),Value::Count(1)],vec![Value::Integer(7),Value::Count(2)],
            vec![Value::Integer(8),Value::Count(2)],vec![Value::Integer(9),Value::Null]]);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod dependent_on_parameter_tests{
    use super::*;
    #[test]
    fn correlated_on_is_evaluated_before_local_null_extension(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(t BIGINT)","CREATE TABLE b(k BIGINT)","CREATE TABLE c(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (5),(10),(NULL)","INSERT INTO b VALUES (1),(2)",
            "INSERT INTO c VALUES (1,7),(1,11),(2,3)"]{db.execute(q).unwrap();}
        let q="SELECT a.t,d.n FROM a CROSS JOIN LATERAL (SELECT COUNT(c.v) AS n FROM b LEFT JOIN c ON b.k=c.k AND c.v>a.t) d ORDER BY 1 NULLS LAST";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(5),Value::Integer(2)],vec![Value::Integer(10),Value::Integer(1)],
            vec![Value::Null,Value::Integer(0)]]);
        let q="SELECT a.t,d.n FROM a CROSS JOIN LATERAL (SELECT COUNT(*) AS n FROM b FULL JOIN c ON b.k=c.k AND c.v>a.t) d ORDER BY 1 NULLS LAST";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(5),Value::Integer(4)],vec![Value::Integer(10),Value::Integer(4)],
            vec![Value::Null,Value::Integer(5)]]);
        assert_eq!(db.catalog.len(),3);
        assert!(db.execute("SELECT b.k FROM b JOIN c ON c.v>missing.t").is_err());
    }
    #[test]
    fn dependent_on_null_and_decimal_constants_keep_declared_domain(){
        let db=Database::default();
        let mut q=parse_subquery(&db,"SELECT b.k FROM b JOIN c ON c.v>a.t").unwrap();
        let t=LogicalType::Decimal(crate::numeric::DecimalType::new(8,2).unwrap());
        Database::bind_dependent_on(&mut q,"a",&["t".into()],&[t],None).unwrap();
        let sql::Scalar::ListCall(_,args)=&q.join_predicates[0].1 else{panic!("comparison");};
        assert!(matches!(&args[1],sql::Scalar::Cast(v,ty,false) if *ty==t&&matches!(v.as_ref(),sql::Scalar::Literal(None))));
    }
}


#[cfg(test)]
mod dependent_on_quotient_tests{
    use super::*;
    #[test]
    fn only_observed_outer_on_coordinates_form_parameter_classes(){
        let db=Database::default();
        let q=parse_subquery(&db,"SELECT COUNT(*) FROM b FULL JOIN c ON b.k=c.k AND c.v>a.t").unwrap();
        let schemas=vec![vec!["k".into()],vec!["k".into(),"v".into()]];
        assert_eq!(Database::lateral_support(&q,"a",&["unused".into(),"t".into()],&schemas),Some(vec![1]));
        assert!(!Database::local_on_is_deterministic(&q,&schemas));
        assert_eq!(Database::lateral_support(&q,"a",&["unused".into()],&schemas),None);
    }
    #[test]
    fn duplicate_outer_classes_above_original_invocation_limit(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(t BIGINT)","CREATE TABLE b(k BIGINT)","CREATE TABLE c(k BIGINT,v BIGINT)",
            "INSERT INTO a SELECT 5 FROM range(4100)",
            "INSERT INTO b VALUES (1),(2)","INSERT INTO c VALUES (1,7),(1,11),(2,3)"]{db.execute(q).unwrap();}
        let q="SELECT COUNT(*) FROM a CROSS JOIN LATERAL (SELECT COUNT(c.v) AS n FROM b LEFT JOIN c ON b.k=c.k AND c.v>a.t) d WHERE d.n=2";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Count(4100)]]);
        assert_eq!(db.catalog.len(),3);
    }
}


#[cfg(test)]
mod chained_dependent_on_tests{
    use super::*;
    #[test]
    fn later_lateral_on_can_reference_original_and_prior_derived_parameters(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(t BIGINT)","CREATE TABLE b(k BIGINT)","CREATE TABLE c(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (5),(10),(NULL)","INSERT INTO b VALUES (1),(2)",
            "INSERT INTO c VALUES (1,7),(1,11),(2,3)"]{db.execute(q).unwrap();}
        let q="SELECT a.t,p.u,d.n FROM a CROSS JOIN LATERAL (SELECT a.t+1 AS u) p CROSS JOIN LATERAL (SELECT COUNT(c.v) AS n FROM b LEFT JOIN c ON b.k=c.k AND c.v>a.t AND c.v>p.u) d ORDER BY 1 NULLS LAST";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(5),Value::Integer(6),Value::Integer(2)],
            vec![Value::Integer(10),Value::Integer(11),Value::Integer(0)],
            vec![Value::Null,Value::Null,Value::Integer(0)]]);
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn chained_on_remap_respects_local_semi_scope(){
        let mut db=Database::default();
        for q in ["CREATE TABLE b(k BIGINT)","CREATE TABLE c(k BIGINT)","CREATE TABLE d(k BIGINT)"]{db.execute(q).unwrap();}
        let prefix=sql::Relation{table:"\0.prefix".into(),alias:"\0.prefix".into(),json_source:None,series_source:None,unnest_source:None,ppr_source:None,derived:None};
        let aliases=vec!["a".into()];let schemas=vec![vec!["k".into()]];
        let mut q=parse_subquery(&db,"SELECT b.k FROM b SEMI JOIN c ON b.k=c.k OR c.k=a.k LEFT JOIN d ON b.k=d.k").unwrap();
        db.remap_lateral_inner(&mut q,&prefix,&aliases,&schemas,&[true]).unwrap();
        assert_eq!(Database::lateral_support(&q,"\0.prefix",&["_using_0_0".into()],&[vec!["k".into()],vec!["k".into()],vec!["k".into()]]),Some(vec![0]));
        let mut q=parse_subquery(&db,"SELECT b.k FROM b SEMI JOIN c ON b.k=c.k LEFT JOIN d ON c.k=d.k OR d.k=a.k").unwrap();
        assert!(db.remap_lateral_inner(&mut q,&prefix,&aliases,&schemas,&[true]).is_err());
    }
}


#[cfg(test)]
mod temporal_dependent_on_tests{
    use super::*;
    #[test]
    fn mixed_temporal_and_interval_constants_use_logical_comparison(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(t DATE,x INTERVAL)","CREATE TABLE b(k BIGINT)","CREATE TABLE c(k BIGINT,t TIMESTAMP_MS,x INTERVAL)",
            "INSERT INTO a VALUES ('1970-01-01','1 month'),('1970-01-02','26 days'),(NULL,NULL)",
            "INSERT INTO b VALUES (1),(2)",
            "INSERT INTO c VALUES (1,'1970-01-01 00:00:00.001','30 days'),(2,'1970-01-02 00:00:00.001','1 month -4 days')"]{db.execute(q).unwrap();}
        let q="SELECT d.n FROM a CROSS JOIN LATERAL (SELECT COUNT(c.k) AS n FROM b LEFT JOIN c ON b.k=c.k AND c.t>a.t AND c.x=a.x) d ORDER BY a.t NULLS LAST";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1)],vec![Value::Integer(1)],vec![Value::Integer(0)]]);
        assert_eq!(db.catalog.len(),3);
    }
}


#[cfg(test)]
mod nested_lateral_local_input_tests{
    use super::*;
    #[test]
    fn local_derived_input_keeps_alias_and_parameter_specific_limit(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(1),(2),(3)","INSERT INTO b VALUES (1,7),(1,9),(2,3)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a LEFT JOIN LATERAL (SELECT q.v FROM (SELECT k,v FROM b WHERE v>3) q WHERE q.k=a.k ORDER BY q.v DESC LIMIT 1) d ON TRUE ORDER BY a.k";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        let i=Value::Integer;let z=Value::Null;
        assert_eq!(rows,vec![vec![i(1),i(9)],vec![i(1),i(9)],vec![i(2),z.clone()],vec![i(3),z]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn nested_lateral_binds_immediate_local_alias_and_preserves_star_schema(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(2),(3)","INSERT INTO b VALUES (1,7),(1,9),(2,3)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.u FROM a LEFT JOIN LATERAL (SELECT p.u FROM b CROSS JOIN LATERAL (SELECT b.v+1 AS u) p WHERE b.k=a.k ORDER BY p.u DESC LIMIT 1) d ON TRUE ORDER BY a.k";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(10)],vec![Value::Integer(2),Value::Integer(4)],vec![Value::Integer(3),Value::Null]]);
        let q="SELECT d.k,d.v,d.u FROM a CROSS JOIN LATERAL (SELECT * FROM b CROSS JOIN LATERAL (SELECT b.v+1 AS u) p WHERE b.k=a.k) d ORDER BY 1,2";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(7),Value::Integer(8)],
            vec![Value::Integer(1),Value::Integer(9),Value::Integer(10)],vec![Value::Integer(2),Value::Integer(3),Value::Integer(4)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn nested_local_failure_releases_private_entries(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT)","INSERT INTO a VALUES (1)","INSERT INTO b VALUES (1)"]{db.execute(q).unwrap();}
        assert!(db.execute("SELECT d.x FROM a CROSS JOIN LATERAL (SELECT p.x FROM (SELECT k FROM b) q CROSS JOIN LATERAL (SELECT missing.k AS x) p) d").is_err());
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod compound_dependent_tests{
    use super::*;
    #[test]
    fn union_all_and_intersect_are_parameter_local(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(1),(2),(3)","INSERT INTO b VALUES (1,7),(1,9),(2,3)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (SELECT b.v AS v FROM b WHERE b.k=a.k UNION ALL SELECT a.k AS v ORDER BY v DESC LIMIT 1) d ORDER BY a.k";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(9)],vec![Value::Integer(1),Value::Integer(9)],
            vec![Value::Integer(2),Value::Integer(3)],vec![Value::Integer(3),Value::Integer(3)]]);
        let q="SELECT a.k,d.v FROM a LEFT JOIN LATERAL (SELECT a.k AS v INTERSECT SELECT b.k AS v FROM b WHERE b.k=a.k) d ON TRUE ORDER BY a.k";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(1)],vec![Value::Integer(1),Value::Integer(1)],
            vec![Value::Integer(2),Value::Integer(2)],vec![Value::Integer(3),Value::Null]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn branch_dependencies_are_unioned_and_compound_order_is_output_bound(){
        let mut db=Database::default();
        db.execute("CREATE TABLE b(k BIGINT)").unwrap();
        let q=parse_subquery(&db,"SELECT a.x AS x UNION ALL BY NAME SELECT a.y AS y FROM b ORDER BY y NULLS LAST").unwrap();
        let (_,_,support)=db.compound_dependent_layout(&q,"a",&["x".into(),"unused".into(),"y".into()]).unwrap();
        assert_eq!(support,Some(vec![0,2]));
        db.execute("CREATE TABLE a(x BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,2)").unwrap();
        db.execute("INSERT INTO b VALUES (9)").unwrap();
        let q="SELECT d.x,d.y FROM a CROSS JOIN LATERAL (SELECT a.x AS x UNION ALL BY NAME SELECT a.y AS y FROM b ORDER BY y NULLS LAST) d";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows.len(),2);
        assert!(rows.contains(&vec![Value::Integer(1),Value::Null]));
        assert!(rows.contains(&vec![Value::Null,Value::Integer(2)]));
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn empty_outer_compound_binds_common_schema(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("CREATE TABLE out AS SELECT d.v FROM a CROSS JOIN LATERAL (SELECT a.x AS v UNION ALL SELECT CAST(a.x AS DECIMAL(21,2)) AS v) d").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::Decimal(crate::numeric::DecimalType::new(21,2).unwrap())][..]));
        assert_eq!(db.catalog["out"].rows,0);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod local_cte_dependent_tests{
    use super::*;
    #[test]
    fn local_ctes_shadow_and_restore_base_table_for_each_invocation(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(2),(3)","INSERT INTO b VALUES (1,7),(1,9),(2,3)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a LEFT JOIN LATERAL (WITH a AS (SELECT k,v FROM b), q AS (SELECT k,v FROM a WHERE v>3) SELECT q.v FROM q WHERE q.k=a.k ORDER BY q.v DESC LIMIT 1) d ON TRUE ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(9)],vec![Value::Integer(2),Value::Null],vec![Value::Integer(3),Value::Null]]);
        assert_eq!(db.column_types("a"),Some(&[LogicalType::BigInt][..]));
        assert_eq!(db.catalog["a"].rows,3);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn cte_failure_restores_shadowed_catalog_entries(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT)","INSERT INTO a VALUES (1)","INSERT INTO b VALUES (9)"]{db.execute(q).unwrap();}
        let q="SELECT d.v FROM a CROSS JOIN LATERAL (WITH b AS (SELECT k+1 AS k FROM a), q AS (SELECT missing FROM b) SELECT q.missing AS v FROM q) d";
        assert!(db.execute(q).is_err());
        let ResultSet::Rows{rows,..}=db.execute("TABLE b").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(9)]]);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod chained_compound_and_deferred_tests{
    use super::*;
    #[test]
    fn later_compound_lateral_binds_previous_derived_and_base_aliases(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","INSERT INTO a VALUES (1),(2)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (SELECT a.k+10 AS u) p CROSS JOIN LATERAL (SELECT a.k AS v UNION ALL SELECT p.u AS v ORDER BY v DESC LIMIT 1) d ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(11)],vec![Value::Integer(2),Value::Integer(12)]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn deferred_local_schema_keeps_qualified_names_until_invocation(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(2)","INSERT INTO b VALUES (1,7),(2,9)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (SELECT a.k+1 AS u) p CROSS JOIN LATERAL (WITH x AS (SELECT k,v FROM b) SELECT x.v+p.u AS v FROM x WHERE x.k=a.k) d ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(9)],vec![Value::Integer(2),Value::Integer(12)]]);
        assert_eq!(db.catalog.len(),2);
        let q="SELECT d.v FROM a CROSS JOIN LATERAL (SELECT a.k+1 AS u) p CROSS JOIN LATERAL (SELECT q.v AS v FROM (SELECT k,v FROM b) q WHERE q.k=a.k) d ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(7)],vec![Value::Integer(9)]]);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod captured_cte_definition_tests{
    use super::*;
    #[test]
    fn correlated_cte_definition_filters_and_projects_outer_parameter(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(2),(3)","INSERT INTO b VALUES (1,7),(1,9),(2,3)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a LEFT JOIN LATERAL (WITH x AS (SELECT b.v+a.k AS v FROM b WHERE b.k=a.k), y AS (SELECT MAX(v) AS v FROM x) SELECT y.v FROM y) d ON TRUE ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(10)],vec![Value::Integer(2),Value::Integer(5)],
            vec![Value::Integer(3),Value::Null]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn scalar_and_compound_cte_capture_keep_parameter_identity(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2)").unwrap();
        let q="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (WITH x AS (SELECT a.k AS v UNION ALL SELECT a.k+10 AS v) SELECT MAX(x.v) AS v FROM x) d ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(11)],vec![Value::Integer(2),Value::Integer(12)]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn explicit_capture_respects_local_alias_and_failed_definition_restores_catalog(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT)","INSERT INTO a VALUES (1)","INSERT INTO b VALUES (9)"]{db.execute(q).unwrap();}
        let q=parse_subquery(&db,"SELECT a.k FROM b a").unwrap();
        assert!(!Database::qualified_parameter_capture(&q,"a"));
        let q=parse_subquery(&db,"SELECT b.k FROM b WHERE b.k=a.k").unwrap();
        assert!(Database::qualified_parameter_capture(&q,"a"));
        assert!(db.execute("SELECT d.v FROM a CROSS JOIN LATERAL (WITH b AS (SELECT a.k AS k), q AS (SELECT a.missing AS v FROM b) SELECT q.v FROM q) d").is_err());
        let ResultSet::Rows{rows,..}=db.execute("TABLE b").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(9)]]);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod ancestor_lateral_capture_tests{
    use super::*;
    #[test]
    fn nested_lateral_reads_immediate_and_enclosing_parameters(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(2),(3)","INSERT INTO b VALUES (1,7),(1,9),(2,3)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.u FROM a LEFT JOIN LATERAL (SELECT p.u FROM b CROSS JOIN LATERAL (SELECT b.v+a.k AS u) p WHERE b.k=a.k ORDER BY p.u DESC LIMIT 1) d ON TRUE ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(10)],vec![Value::Integer(2),Value::Integer(5)],vec![Value::Integer(3),Value::Null]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn immediate_scope_wins_over_same_named_ancestor_column(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT)",
            "INSERT INTO a VALUES (1)","INSERT INTO b VALUES (9)"]{db.execute(q).unwrap();}
        let q="SELECT d.u FROM a CROSS JOIN LATERAL (SELECT p.u FROM b CROSS JOIN LATERAL (SELECT k+a.k AS u) p) d";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(10)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn empty_outer_capture_binds_without_leaking_parameter_columns(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("CREATE TABLE b(v BIGINT)").unwrap();
        db.execute("CREATE TABLE out AS SELECT d.v,d.u FROM a CROSS JOIN LATERAL (SELECT * FROM b CROSS JOIN LATERAL (SELECT b.v+a.k AS u) p) d").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt,LogicalType::BigInt][..]));
        assert_eq!(db.catalog["out"].rows,0);
        assert_eq!(db.catalog.len(),3);
    }
}


#[cfg(test)]
mod chained_captured_cte_tests{
    use super::*;
    #[test]
    fn later_cte_definitions_bind_prior_aliases_and_prior_local_ctes(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(2)","INSERT INTO b VALUES (1,7),(2,9)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (SELECT a.k+1 AS u) p CROSS JOIN LATERAL (WITH x AS (SELECT b.v AS v FROM b WHERE b.k=a.k), y AS (SELECT x.v+p.u AS v FROM x) SELECT y.v FROM y) d ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(9)],vec![Value::Integer(2),Value::Integer(12)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn ancestor_capture_in_nested_cte_definition(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(v BIGINT)",
            "INSERT INTO a VALUES (1),(2)","INSERT INTO b VALUES (9)"]{db.execute(q).unwrap();}
        let q="SELECT d.u FROM a CROSS JOIN LATERAL (SELECT p.u FROM b CROSS JOIN LATERAL (WITH x AS (SELECT a.k+b.v AS u) SELECT x.u FROM x) p) d ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(10)],vec![Value::Integer(11)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn local_definition_alias_does_not_capture_outer_same_name(){
        let db=Database::default();
        let q=parse_subquery(&db,"WITH x AS (SELECT a.k FROM b a) SELECT x.k FROM x").unwrap();
        assert!(!Database::lexical_parameter_capture(&q,"a"));
        let q=parse_subquery(&db,"WITH x AS (SELECT a.k AS k) SELECT x.k FROM x").unwrap();
        assert!(Database::lexical_parameter_capture(&q,"a"));
    }
}


#[cfg(test)]
mod captured_ordinary_derived_tests{
    use super::*;
    #[test]
    fn ordinary_derived_select_captures_enclosing_parameter_before_filter_and_limit(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(2),(3)","INSERT INTO b VALUES (1,7),(1,9),(2,3)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a LEFT JOIN LATERAL (SELECT q.v FROM (SELECT b.v+a.k AS v FROM b WHERE b.k=a.k ORDER BY v DESC LIMIT 1) q) d ON TRUE ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(10)],vec![Value::Integer(2),Value::Integer(5)],
            vec![Value::Integer(3),Value::Null]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn captured_derived_compound_respects_column_aliases_and_bag(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(2)").unwrap();
        let q="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (SELECT q.v FROM (SELECT a.k AS x UNION ALL SELECT a.k AS x) q(v)) d ORDER BY 1,2";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(1)],vec![Value::Integer(1),Value::Integer(1)],
            vec![Value::Integer(2),Value::Integer(2)],vec![Value::Integer(2),Value::Integer(2)]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn failed_captured_derived_binding_releases_parameter_and_consumer_scope(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1)").unwrap();
        assert!(db.execute("SELECT d.v FROM a CROSS JOIN LATERAL (SELECT q.v FROM (SELECT a.missing AS v) q) d").is_err());
        assert_eq!(db.catalog.len(),1);
    }
}


#[cfg(test)]
mod captured_recursive_cte_tests{
    use super::*;
    #[test]
    fn recursive_frontier_uses_fixed_outer_limit_and_preserves_outer_bag(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","INSERT INTO a VALUES (1),(3),(3),(NULL)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.n FROM a CROSS JOIN LATERAL (WITH RECURSIVE seq(n) AS (SELECT CAST(1 AS BIGINT) AS n UNION ALL SELECT CAST(seq.n+1 AS BIGINT) FROM seq WHERE seq.n<a.k) SELECT COUNT(*) AS n FROM seq) d ORDER BY 1 NULLS LAST";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(1)],vec![Value::Integer(3),Value::Integer(3)],
            vec![Value::Integer(3),Value::Integer(3)],vec![Value::Null,Value::Integer(1)]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn captured_anchor_and_empty_recursive_probe(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE seed(n BIGINT)","INSERT INTO a VALUES (2),(4)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.n FROM a CROSS JOIN LATERAL (WITH RECURSIVE seq(n) AS (SELECT seed.n FROM seed WHERE seed.n=a.k UNION ALL SELECT CAST(seq.n+1 AS BIGINT) FROM seq WHERE seq.n<a.k) SELECT COUNT(*) AS n FROM seq) d ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2),Value::Integer(0)],vec![Value::Integer(4),Value::Integer(0)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn chained_recursive_capture_and_failure_restore_catalog(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE seq(n BIGINT)","INSERT INTO a VALUES (1),(2)","INSERT INTO seq VALUES (99)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.n FROM a CROSS JOIN LATERAL (SELECT a.k+1 AS u) p CROSS JOIN LATERAL (WITH RECURSIVE seq(n) AS (SELECT CAST(1 AS BIGINT) AS n UNION ALL SELECT CAST(seq.n+1 AS BIGINT) FROM seq WHERE seq.n<p.u) SELECT COUNT(*) AS n FROM seq) d ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2)],vec![Value::Integer(2),Value::Integer(3)]]);
        assert!(db.execute("SELECT d.n FROM a CROSS JOIN LATERAL (WITH RECURSIVE seq(n) AS (SELECT CAST(1 AS BIGINT) AS n UNION ALL SELECT CAST(seq.n+1 AS BIGINT) FROM seq WHERE seq.n<a.missing) SELECT COUNT(*) AS n FROM seq) d").is_err());
        let ResultSet::Rows{rows,..}=db.execute("TABLE seq").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(99)]]);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod captured_compound_scope_tests{
    use super::*;
    #[test]
    fn captured_and_shadowed_branches_keep_separate_lexical_scopes(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT)",
            "INSERT INTO a VALUES (1),(2)","INSERT INTO b VALUES (9)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (WITH x AS (SELECT a.k AS v UNION ALL SELECT a.k AS v FROM b a) SELECT x.v FROM x) d ORDER BY 1,2";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(1)],vec![Value::Integer(1),Value::Integer(9)],
            vec![Value::Integer(2),Value::Integer(2)],vec![Value::Integer(2),Value::Integer(9)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn recursive_multi_anchor_capture_preserves_independent_seed(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE seed(n BIGINT)",
            "INSERT INTO a VALUES (2),(4)","INSERT INTO seed VALUES (9)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.n FROM a CROSS JOIN LATERAL (WITH RECURSIVE seq(n) AS (SELECT a.k AS n UNION ALL SELECT seed.n FROM seed UNION ALL SELECT CAST(seq.n+1 AS BIGINT) FROM seq WHERE seq.n<a.k) SELECT seq.n FROM seq) d ORDER BY 1,2";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2),Value::Integer(2)],vec![Value::Integer(2),Value::Integer(9)],
            vec![Value::Integer(4),Value::Integer(4)],vec![Value::Integer(4),Value::Integer(9)]]);
        assert_eq!(db.catalog.len(),2);
    }
}


#[cfg(test)]
mod nested_captured_with_tests{
    use super::*;
    #[test]
    fn captured_nested_definition_uses_lexical_parameter_in_child_only(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(2)","INSERT INTO b VALUES (1,7),(2,9)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (WITH x AS (WITH y AS (SELECT b.v+a.k AS v FROM b WHERE b.k=a.k) SELECT y.v FROM y) SELECT x.v FROM x) d ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(8)],vec![Value::Integer(2),Value::Integer(11)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn local_with_is_visible_in_all_direct_set_operands(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","INSERT INTO a VALUES (1),(2)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (WITH x AS (SELECT a.k+10 AS v) SELECT x.v FROM x UNION ALL SELECT x.v+1 AS v FROM x ORDER BY v DESC LIMIT 1) d ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(12)],vec![Value::Integer(2),Value::Integer(13)]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn nested_captured_definition_failure_restores_every_shadow(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE x(v BIGINT)","CREATE TABLE y(v BIGINT)",
            "INSERT INTO a VALUES (1)","INSERT INTO x VALUES (77)","INSERT INTO y VALUES (88)"]{db.execute(q).unwrap();}
        let q="SELECT d.v FROM a CROSS JOIN LATERAL (WITH x AS (WITH y AS (SELECT a.k AS v), z AS (SELECT a.missing AS v FROM y) SELECT z.v FROM z) SELECT x.v FROM x) d";
        assert!(db.execute(q).is_err());
        for (table,v) in [("x",77),("y",88)]{
            let ResultSet::Rows{rows,..}=db.execute(&format!("TABLE {table}")).unwrap()else{panic!("rows");};
            assert_eq!(rows,vec![vec![Value::Integer(v)]]);
        }
        assert_eq!(db.catalog.len(),3);
    }
}


#[cfg(test)]
mod captured_grouped_set_operand_tests{
    use super::*;
    #[test]
    fn grouped_right_operand_retains_parameter_local_order_and_limit(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT,v BIGINT)",
            "INSERT INTO a VALUES (1),(2),(3)","INSERT INTO b VALUES (1,7),(1,9),(2,8)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (SELECT a.k AS v UNION ALL (SELECT b.v AS v FROM b WHERE b.k=a.k ORDER BY b.v DESC LIMIT 1)) d ORDER BY 1,2";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(1)],vec![Value::Integer(1),Value::Integer(9)],
            vec![Value::Integer(2),Value::Integer(2)],vec![Value::Integer(2),Value::Integer(8)],vec![Value::Integer(3),Value::Integer(3)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn grouped_operand_keeps_duplicate_headings_positionally(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1)").unwrap();
        let q="SELECT d.x,d.y FROM a CROSS JOIN LATERAL (SELECT a.k AS v,a.k+1 AS v UNION ALL (SELECT a.k+2 AS v,a.k+3 AS v LIMIT 1)) d(x,y) ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2)],vec![Value::Integer(3),Value::Integer(4)]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn capture_inside_parentheses_is_detected_in_local_cte_definition(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (2),(4)").unwrap();
        let q="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (WITH x AS (SELECT CAST(0 AS BIGINT) AS v UNION ALL (SELECT a.k AS v)) SELECT MAX(x.v) AS v FROM x) d ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2),Value::Integer(2)],vec![Value::Integer(4),Value::Integer(4)]]);
        assert_eq!(db.catalog.len(),1);
    }
}


#[cfg(test)]
mod immutable_ancestor_outer_join_tests{
    use super::*;
    #[test]
    fn full_local_stage_restores_ancestor_before_next_lateral(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT)","CREATE TABLE c(k BIGINT)",
            "INSERT INTO a VALUES (10),(20)","INSERT INTO b VALUES (1)","INSERT INTO c VALUES (2)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.u FROM a CROSS JOIN LATERAL (SELECT p.u FROM b FULL JOIN c ON b.k=c.k CROSS JOIN LATERAL (SELECT a.k+COALESCE(c.k,b.k) AS u) p) d ORDER BY 1,2";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(10),Value::Integer(11)],vec![Value::Integer(10),Value::Integer(12)],
            vec![Value::Integer(20),Value::Integer(21)],vec![Value::Integer(20),Value::Integer(22)]]);
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn right_local_stage_with_empty_left_and_nullable_environment(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT)","CREATE TABLE c(k BIGINT)",
            "INSERT INTO a VALUES (10),(NULL)","INSERT INTO c VALUES (2)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.u,d.old FROM a CROSS JOIN LATERAL (SELECT p.u,b.k AS old FROM b RIGHT JOIN c ON b.k=c.k CROSS JOIN LATERAL (SELECT a.k+c.k AS u) p) d ORDER BY 1 NULLS LAST";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(10),Value::Integer(12),Value::Null],
            vec![Value::Null,Value::Null,Value::Null]]);
        assert_eq!(db.catalog.len(),3);
    }
    #[test]
    fn empty_outer_right_stage_binds_but_never_creates_parameter_rows(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","CREATE TABLE b(k BIGINT)","CREATE TABLE c(k BIGINT)","INSERT INTO c VALUES (2)"]{db.execute(q).unwrap();}
        db.execute("CREATE TABLE out AS SELECT d.u FROM a CROSS JOIN LATERAL (SELECT p.u FROM b RIGHT JOIN c ON b.k=c.k CROSS JOIN LATERAL (SELECT CAST(a.k+c.k AS BIGINT) AS u) p) d").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt][..]));
        assert_eq!(db.catalog["out"].rows,0);
        assert_eq!(db.catalog.len(),4);
    }
}


#[cfg(test)]
mod captured_series_input_tests{
    use super::*;
    #[test]
    fn captured_range_preserves_ordinality_and_outer_null_extension(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","INSERT INTO a VALUES (3),(0),(NULL)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v,d.o FROM a LEFT JOIN LATERAL (SELECT r.v,r.o FROM range(a.k) WITH ORDINALITY AS r(v,o)) d ON TRUE ORDER BY 1 NULLS LAST,2";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        let i=Value::Integer;let z=Value::Null;
        assert_eq!(rows,vec![vec![i(0),z.clone(),z.clone()],vec![i(3),i(0),i(1)],vec![i(3),i(1),i(2)],vec![i(3),i(2),i(3)],
            vec![z.clone(),z.clone(),z]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn captured_series_in_cte_and_compound_branch(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","INSERT INTO a VALUES (2),(4)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (WITH x AS (SELECT r.v FROM generate_series(0,a.k,2) AS r(v)) SELECT MAX(x.v) AS v FROM x UNION ALL SELECT a.k AS v) d ORDER BY 1,2";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2),Value::Integer(2)],vec![Value::Integer(2),Value::Integer(2)],
            vec![Value::Integer(4),Value::Integer(4)],vec![Value::Integer(4),Value::Integer(4)]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn invalid_series_parameter_restores_scope(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","INSERT INTO a VALUES (0)"]{db.execute(q).unwrap();}
        assert!(db.execute("SELECT d.v FROM a CROSS JOIN LATERAL (SELECT r.v FROM range(0,10,a.k) AS r(v)) d").is_err());
        assert_eq!(db.catalog.len(),1);
    }
}


#[cfg(test)]
mod dependent_series_quotient_tests{
    use super::*;
    #[test]
    fn series_arguments_are_part_of_support_even_when_not_projected(){
        let db=Database::default();
        let q=parse_subquery(&db,"SELECT r.v+a.bias AS v FROM range(a.k) AS r(v)").unwrap();
        assert_eq!(Database::dependent_series_support(&q,"a",&["k".into(),"unused".into(),"bias".into()]),Some(vec![0,2]));
        let q=parse_subquery(&db,"SELECT COUNT(*) AS n FROM range(a.k) AS r(v)").unwrap();
        assert_eq!(Database::dependent_series_support(&q,"a",&["unused".into(),"k".into()]),Some(vec![1]));
    }
    #[test]
    fn repeated_series_parameter_class_exceeds_row_invocation_limit(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","INSERT INTO a SELECT 2 FROM range(4100)"]{db.execute(q).unwrap();}
        let q="SELECT COUNT(*) FROM a CROSS JOIN LATERAL (SELECT r.v FROM range(a.k) AS r(v)) d";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Count(8200)]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn later_series_uses_previous_lateral_output_as_argument(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","INSERT INTO a VALUES (1),(2)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (SELECT a.k+1 AS u) p CROSS JOIN LATERAL (SELECT r.v FROM range(p.u) AS r(v)) d ORDER BY 1,2";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(0)],vec![Value::Integer(1),Value::Integer(1)],
            vec![Value::Integer(2),Value::Integer(0)],vec![Value::Integer(2),Value::Integer(1)],vec![Value::Integer(2),Value::Integer(2)]]);
        assert_eq!(db.catalog.len(),1);
    }
}


#[cfg(test)]
mod captured_expansion_source_tests{
    use super::*;
    #[test]
    fn captured_unnest_preserves_null_elements_and_ordinality(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT,x BIGINT[])","INSERT INTO a VALUES (1,[7,NULL,9]),(2,[]),(3,NULL)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v,d.o FROM a LEFT JOIN LATERAL (SELECT u.v,u.o FROM unnest(a.x) WITH ORDINALITY AS u(v,o)) d ON TRUE ORDER BY 1,3";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        let i=Value::Integer;let z=Value::Null;
        assert_eq!(rows,vec![vec![i(1),i(7),i(1)],vec![i(1),z.clone(),i(2)],vec![i(1),i(9),i(3)],
            vec![i(2),z.clone(),z.clone()],vec![i(3),z.clone(),z]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn captured_json_document_and_path_in_cte(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,j VARCHAR,p VARCHAR)").unwrap();
        db.execute(r#"INSERT INTO a VALUES (1,'{"a":[1,2]}','$.a'),(2,'{"a":[]}','$.a'),(3,NULL,'$')"#).unwrap();
        let q="SELECT a.k,d.n FROM a CROSS JOIN LATERAL (WITH x AS (SELECT e.key FROM json_each(a.j,a.p) AS e) SELECT COUNT(*) AS n FROM x) d ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2)],vec![Value::Integer(2),Value::Integer(0)],
            vec![Value::Integer(3),Value::Integer(0)]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn captured_invalid_json_restores_private_scope(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(j VARCHAR)").unwrap();
        db.execute("INSERT INTO a VALUES ('invalid')").unwrap();
        assert!(db.execute("SELECT d.k FROM a CROSS JOIN LATERAL (SELECT e.key AS k FROM json_each(a.j) AS e) d").is_err());
        assert_eq!(db.catalog.len(),1);
    }
}


#[cfg(test)]
mod captured_expansion_quotient_tests{
    use super::*;
    #[test]
    fn json_support_includes_document_path_and_projected_parameter(){
        let db=Database::default();
        let q=parse_subquery(&db,"SELECT a.k AS k,COUNT(*) AS n FROM json_each(a.j,a.p) AS e GROUP BY a.k").unwrap();
        let names=vec!["j".into(),"unused".into(),"p".into(),"k".into()];
        let types=vec![LogicalType::Varchar,LogicalType::BigInt,LogicalType::Varchar,LogicalType::BigInt];
        assert_eq!(Database::dependent_expansion_support(&q,"a",&names,&types),Some(vec![0,2,3]));
        let q=parse_subquery(&db,"SELECT COUNT(*) FROM json_each(a.j,a.p) AS e").unwrap();
        assert_eq!(Database::dependent_expansion_support(&q,"a",&names,&types),Some(vec![0,2]));
        let bad=vec![LogicalType::Varchar,LogicalType::BigInt,LogicalType::BigInt,LogicalType::BigInt];
        assert_eq!(Database::dependent_expansion_support(&q,"a",&names,&bad),None);
    }
    #[test]
    fn repeated_json_parameters_preserve_bag_multiplicity(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(j VARCHAR)").unwrap();
        db.execute("INSERT INTO a SELECT '[7,9]' FROM range(4100)").unwrap();
        let q="SELECT COUNT(*) FROM a CROSS JOIN LATERAL (SELECT e.key FROM json_each(a.j) AS e) d";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Count(8200)]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn json_path_changes_parameter_class(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,j VARCHAR,p VARCHAR)").unwrap();
        db.execute(r#"INSERT INTO a VALUES (1,'{"a":[1,2],"b":[3]}','$.a'),(2,'{"a":[1,2],"b":[3]}','$.b'),(3,'{"a":[1,2],"b":[3]}','$.a')"#).unwrap();
        let q="SELECT a.k,d.n FROM a CROSS JOIN LATERAL (SELECT COUNT(*) AS n FROM json_each(a.j,a.p) AS e) d ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2)],vec![Value::Integer(2),Value::Integer(1)],
            vec![Value::Integer(3),Value::Integer(2)]]);
        assert_eq!(db.catalog.len(),1);
    }
}


#[cfg(test)]
mod sole_dependent_function_binding_tests{
    use super::*;
    #[test]
    fn sole_range_argument_binds_before_same_named_output(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","INSERT INTO a VALUES (2),(3)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.k FROM a CROSS JOIN LATERAL (SELECT r.k FROM range(k) AS r(k)) d ORDER BY 1,2";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        let i=Value::Integer;
        assert_eq!(rows,vec![vec![i(2),i(0)],vec![i(2),i(1)],vec![i(3),i(0)],vec![i(3),i(1)],vec![i(3),i(2)]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn chained_unqualified_argument_resolves_only_visible_prefix(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","INSERT INTO a VALUES (1),(2)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (SELECT a.k+1 AS u) p CROSS JOIN LATERAL (SELECT r.v FROM range(u) AS r(v)) d ORDER BY 1,2";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        let i=Value::Integer;
        assert_eq!(rows,vec![vec![i(1),i(0)],vec![i(1),i(1)],vec![i(2),i(0)],vec![i(2),i(1)],vec![i(2),i(2)]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn unqualified_json_capture_in_local_definition(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(j VARCHAR)").unwrap();
        db.execute("INSERT INTO a VALUES ('[1,2]')").unwrap();
        let q="SELECT d.n FROM a CROSS JOIN LATERAL (WITH x AS (SELECT e.key FROM json_each(j) AS e) SELECT COUNT(*) AS n FROM x) d";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2)]]);
        assert_eq!(db.catalog.len(),1);
    }
}


#[cfg(test)]
mod computed_dependent_unnest_tests{
    use super::*;
    #[test]
    fn computed_list_argument_uses_enclosing_coordinates(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","INSERT INTO a VALUES (2),(4),(NULL)"]{db.execute(q).unwrap();}
        let q="SELECT a.k,d.v,d.o FROM a CROSS JOIN LATERAL (SELECT u.v,u.o FROM unnest(list_value(a.k,a.k+1)) WITH ORDINALITY AS u(v,o)) d ORDER BY 1 NULLS LAST,3";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        let i=Value::Integer;let z=Value::Null;
        assert_eq!(rows,vec![vec![i(2),i(2),i(1)],vec![i(2),i(3),i(2)],vec![i(4),i(4),i(1)],vec![i(4),i(5),i(2)],
            vec![z.clone(),z.clone(),i(1)],vec![z.clone(),z,i(2)]]);
        assert_eq!(db.catalog.len(),1);
    }
    #[test]
    fn computed_argument_in_nested_cte_and_empty_outer_binds_type(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT)").unwrap();
        let q="CREATE TABLE out AS SELECT d.v FROM a CROSS JOIN LATERAL (WITH x AS (SELECT u.v FROM unnest(list_value(a.k,a.k+1)) AS u(v)) SELECT x.v FROM x) d";
        db.execute(q).unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt][..]));
        assert_eq!(db.catalog["out"].rows,0);
        db.execute("INSERT INTO a VALUES (2)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT d.v FROM a CROSS JOIN LATERAL (WITH x AS (SELECT u.v FROM unnest(list_value(a.k,a.k+1)) AS u(v)) SELECT x.v FROM x) d ORDER BY 1").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2)],vec![Value::Integer(3)]]);
        assert_eq!(db.catalog.len(),2);
    }
    #[test]
    fn computed_argument_in_later_stage_uses_prefix_not_output_alias(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","INSERT INTO a VALUES (2)"]{db.execute(q).unwrap();}
        let q="SELECT d.v FROM a CROSS JOIN LATERAL (SELECT a.k+1 AS p) b CROSS JOIN LATERAL (SELECT u.v FROM unnest(list_value(a.k,b.p)) AS u(v)) d ORDER BY 1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2)],vec![Value::Integer(3)]]);
        assert_eq!(db.catalog.len(),1);
        assert!(db.execute("SELECT d.v FROM a CROSS JOIN LATERAL (SELECT u.v FROM unnest(list_value(a.k,missing.k)) AS u(v)) d").is_err());
        assert_eq!(db.catalog.len(),1);
    }
}


#[cfg(test)]
mod computed_expansion_support_tests{
    use super::*;
    #[test]
    fn list_constructor_support_includes_all_arguments_and_consumer_columns(){
        let db=Database::default();
        let q=parse_subquery(&db,"SELECT u.v+a.bias AS v FROM unnest(list_value(a.k,a.k+1)) AS u(v)").unwrap();
        let names=vec!["k".into(),"unused".into(),"bias".into()];
        let types=vec![LogicalType::BigInt;3];
        assert_eq!(Database::dependent_expansion_support(&q,"a",&names,&types),Some(vec![0,2]));
        let q=parse_subquery(&db,"SELECT u.v FROM unnest(list_value(a.k,missing.k)) AS u(v)").unwrap();
        assert_eq!(Database::dependent_expansion_support(&q,"a",&names,&types),None);
    }
    #[test]
    fn repeated_computed_list_parameters_preserve_bag(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","INSERT INTO a SELECT 2 FROM range(4100)"]{db.execute(q).unwrap();}
        let q="SELECT COUNT(*) FROM a CROSS JOIN LATERAL (SELECT u.v FROM unnest(list_value(a.k,a.k+1)) AS u(v)) d";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Count(8200)]]);
        assert_eq!(db.catalog.len(),1);
    }
}


#[cfg(test)]
mod chained_function_definition_capture_tests{
    use super::*;
    #[test]
    fn lexical_capture_includes_only_source_arguments(){
        let db=Database::default();
        for sql in [
            "WITH x AS (SELECT u.v FROM unnest(list_value(a.k,a.k+1)) AS u(v)) SELECT x.v FROM x",
            "WITH x AS (SELECT r.v FROM range(a.k) AS r(v)) SELECT x.v FROM x",
            "WITH x AS (SELECT e.key FROM json_each(a.j) AS e) SELECT x.key FROM x",
        ]{
            let q=parse_subquery(&db,sql).unwrap();
            assert!(Database::lexical_parameter_capture(&q,"a"));
            assert!(!Database::lexical_parameter_capture(&q,"unknown"));
        }
    }
    #[test]
    fn later_cte_function_argument_rewrites_prior_aliases(){
        let mut db=Database::default();
        for q in ["CREATE TABLE a(k BIGINT)","INSERT INTO a VALUES (2),(4)"]{db.execute(q).unwrap();}
        let sql="SELECT a.k,d.v FROM a CROSS JOIN LATERAL (SELECT a.k+1 AS u) p CROSS JOIN LATERAL (WITH x AS (SELECT r.v FROM unnest(list_value(a.k,p.u)) AS r(v)) SELECT x.v FROM x) d ORDER BY 1,2";
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        let i=Value::Integer;
        assert_eq!(rows,vec![vec![i(2),i(2)],vec![i(2),i(3)],vec![i(4),i(4)],vec![i(4),i(5)]]);
        assert_eq!(db.catalog.len(),1);
    }
}
