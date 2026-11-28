//! Native SQL session with explicit columnar snapshot checkpoints. One catalog, one execution engine.
//! Deliberately limited SQL subset; unsupported syntax is rejected.
use crate::optimizer::{ColumnRef,PreparedCountPlan,RelationSpec};
use crate::predicate::{Atom,CacheLimit,Column,Predicate,PredicateBlock};
use crate::query::{Aggregate,AggregateValue,QueryError,Table,BLOCK_ROWS};
use crate::sql::{self,Agg,Condition,Item,Name,Select,Statement};
use std::collections::{BTreeMap,BTreeSet};

pub(crate) mod storage;
mod journal;
mod mutation;
pub use journal::DurableDatabase;

#[derive(Debug)]
pub enum DatabaseError {Sql(String),Query(QueryError),Io(std::io::Error)}
impl From<std::io::Error> for DatabaseError{fn from(e:std::io::Error)->Self{Self::Io(e)}}
impl From<QueryError> for DatabaseError{fn from(e:QueryError)->Self{Self::Query(e)}}
fn error(s:impl Into<String>)->DatabaseError{DatabaseError::Sql(s.into())}
#[derive(Clone,Debug,PartialEq,Eq)]
pub enum Value {Null,Integer(i128),Count(u128)}
impl From<Option<i64>> for Value{
    fn from(v:Option<i64>)->Self{v.map_or(Self::Null,|x|Self::Integer(x as i128))}
}
impl From<AggregateValue> for Value{
    fn from(v:AggregateValue)->Self{match v{
        AggregateValue::Count(n)=>Self::Count(n),
        AggregateValue::Integer(n)=>n.map_or(Self::Null,Self::Integer),
    }}
}
#[derive(Debug)]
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
struct Entry{names:Vec<String>,table:Table,rows:usize}
pub struct Database{catalog:BTreeMap<String,Entry>,limits:Limits,transaction:Option<BTreeMap<String,Entry>>}
fn cache_limit()->CacheLimit{CacheLimit{entries:8,bitmap_bytes:4096}}
impl Default for Database{fn default()->Self{Self::new(Limits::default())}}
impl Database{
    pub fn new(limits:Limits)->Self{Self{catalog:BTreeMap::new(),limits,transaction:None}}
    pub fn in_transaction(&self)->bool{self.transaction.is_some()}

    // A snapshot of catalog metadata, disk directories and shared
    // immutable column buffers. Predicate caches are not copied.
    fn begin(&mut self)->Result<(),DatabaseError>{
        if self.in_transaction(){return Err(error("transaction already active"));}
        let mut backup=BTreeMap::new();
        for (name,entry) in &self.catalog {
            backup.insert(name.clone(),Entry{
                names:entry.names.clone(),rows:entry.rows,
                table:entry.table.query_view(cache_limit())?,
            });
        }
        self.transaction=Some(backup);
        Ok(())
    }
    fn commit(&mut self)->Result<(),DatabaseError>{
        self.transaction.take().ok_or_else(||error("no active transaction"))?;
        Ok(())
    }
    fn rollback(&mut self)->Result<(),DatabaseError>{
        self.catalog=self.transaction.take().ok_or_else(||error("no active transaction"))?;
        Ok(())
    }
    pub fn execute(&mut self,statement:&str)->Result<ResultSet,DatabaseError>{
        self.execute_statement(sql::parse(statement).map_err(DatabaseError::Sql)?)
    }
    fn execute_statement(&mut self,statement:Statement)->Result<ResultSet,DatabaseError>{
        match statement {
            Statement::Begin=>{self.begin()?;Ok(ResultSet::Affected(0))}
            Statement::Commit=>{self.commit()?;Ok(ResultSet::Affected(0))}
            Statement::Rollback=>{self.rollback()?;Ok(ResultSet::Affected(0))}
            Statement::Create(name,columns)=>{
                if self.catalog.contains_key(&name){return Err(error("table already exists"));}
                if self.catalog.len()>=self.limits.max_tables || columns.len()>256{
                    return Err(error("catalog or schema limit"));}
                if columns.iter().collect::<BTreeSet<_>>().len()!=columns.len(){
                    return Err(error("duplicate column"));}
                let table=Table::new(columns.len(),Vec::new())?;
                self.catalog.insert(name,Entry{names:columns,table,rows:0});
                Ok(ResultSet::Affected(0))
            }
            Statement::Drop(name)=>{
                self.catalog.remove(&name).ok_or_else(||error("unknown table"))?;
                Ok(ResultSet::Affected(0))
            }
            Statement::Insert(name,rows)=>{
                let entry=self.catalog.get_mut(&name).ok_or_else(||error("unknown table"))?;
                let count=entry.rows.checked_add(rows.len()).ok_or_else(||error("row count overflow"))?;
                if count>self.limits.max_table_rows{return Err(error("table row limit"));}
                if rows.iter().any(|r|r.len()!=entry.names.len()){return Err(error("INSERT column count mismatch"));}
                // Stage complete native blocks before changing the catalog.
                let mut blocks=Vec::new();
                for chunk in rows.chunks(BLOCK_ROWS){
                    let columns=(0..entry.names.len()).map(|i|{
                        let values:Vec<Option<i64>>=chunk.iter().map(|r|r[i]).collect();
                        if values.len()>1 {
                            if let (Some(a),Some(b))=(values[0],values[1]){
                                if let Some(step)=b.checked_sub(a){
                                    if values.iter().enumerate().all(|(j,&v)|{
                                        let expected=(a as i128)+(step as i128)*(j as i128);
                                        i64::try_from(expected).ok().is_some_and(|x|v==Some(x))
                                    }){
                                        if let Ok(column)=Column::affine(a,step,values.len()){return column;}
                                    }
                                }
                            }
                        }
                        Column::from_nullable(values)
                    }).collect();
                    blocks.push(PredicateBlock::from_columns(chunk.len(),columns,cache_limit())
                        .map_err(QueryError::from)?);
                }
                entry.table.blocks.extend(blocks);entry.rows=count;
                Ok(ResultSet::Affected(rows.len()))
            }
            Statement::Update(name,assignments,filter)=>self.mutate(&name,Some(assignments),filter.as_ref()),
            Statement::Delete(name,filter)=>self.mutate(&name,None,filter.as_ref()),
            Statement::Select(s)=>self.select(s),
        }
    }
    fn select(&mut self,s:Select)->Result<ResultSet,DatabaseError>{
        let mut aliases=BTreeSet::new();
        let mut schemas=Vec::new();
        for r in &s.relations{
            if !aliases.insert(r.alias.as_str()){return Err(error("duplicate relation alias"));}
            schemas.push(self.catalog.get(&r.table).ok_or_else(||error(format!("unknown table {}",r.table)))?.names.clone());
        }
        let bind=|n:&Name|->Result<ColumnRef,DatabaseError>{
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
        fn local(c:&Condition,bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>)
            ->Result<(usize,Predicate),DatabaseError>{
            Ok(match c{
                Condition::Compare(n,op,value)=>{let r=bind(n)?;
                    (r.relation,Predicate::Atom(Atom::Compare{column:r.column,op:*op,value:*value}))}
                Condition::IsNull(n)=>{let r=bind(n)?;
                    (r.relation,Predicate::Atom(Atom::IsNull{column:r.column}))}
                Condition::Not(a)=>{let(i,p)=local(a,bind)?;(i,Predicate::Not(Box::new(p)))}
                Condition::And(a,b)|Condition::Or(a,b)=>{
                    let(i,p)=local(a,bind)?;let(j,q)=local(b,bind)?;
                    if i!=j{return Err(error("cross-relation Boolean subtree is unsupported"));}
                    (i,if matches!(c,Condition::And(..)){Predicate::And(Box::new(p),Box::new(q))}
                        else{Predicate::Or(Box::new(p),Box::new(q))})
                }
            })
        }
        let mut filters:Vec<Option<Predicate>>=vec![None;s.relations.len()];
        // Split only top-level conjunctions; OR and NOT remain intact.
        let mut pending:Vec<&Condition>=s.filter.iter().collect();
        while let Some(c)=pending.pop(){
            if let Condition::And(a,b)=c{pending.push(b);pending.push(a);continue;}
            let(i,p)=local(c,&bind)?;
            filters[i]=Some(match filters[i].take(){
                Some(old)=>Predicate::And(Box::new(old),Box::new(p)),None=>p,
            });
        }
        if s.relations.len()>1{
            if !s.groups.is_empty() || s.items.len()!=1 ||
                !matches!(s.items.first(),Some(Item::Aggregate(Agg::Count,None))){
                return Err(error("multi-table SELECT currently supports COUNT(*) only"));}
            let equalities=s.equalities.iter().map(|(a,b)|Ok((bind(a)?,bind(b)?)))
                .collect::<Result<Vec<_>,DatabaseError>>()?;
            let specs:Vec<_>=schemas.iter().zip(&filters).map(|(cols,p)|
                RelationSpec{width:cols.len(),predicate:p.as_ref()}).collect();
            let plan=PreparedCountPlan::compile(&specs,&equalities,self.limits.max_factor_rows)?;
            // Each logical relation occurrence owns its own block wrappers
            // and predicate caches; immutable column buffers can be shared.
            // This also permits self joins without aliasing mutable tables.
            let mut tables=Vec::new();
            for r in &s.relations{
                let source=&self.catalog[&r.table].table;
                tables.push(source.query_view(cache_limit())?);
            }
            let mut refs:Vec<_>=tables.iter_mut().collect();
            let count=plan.execute(&mut refs)?;
            return Ok(ResultSet::Rows{columns:vec!["count(*)".into()],rows:vec![vec![Value::Count(count)]]});
        }
        let group:Vec<usize>=s.groups.iter().map(|n|bind(n).map(|c|c.column)).collect::<Result<_,_>>()?;
        let aggregate=s.items.iter().any(|i|matches!(i,Item::Aggregate(..))) || !group.is_empty();
        let mut headings=Vec::new();let mut projection=Vec::new();
        let mut operations=Vec::new();let mut output=Vec::new();
        // output: (is grouping key, slot) for aggregate queries.
        for item in &s.items{
            match item{
                Item::Star=>{
                    if aggregate{return Err(error("star in aggregate projection"));}
                    projection.extend(0..schemas[0].len());headings.extend(schemas[0].iter().cloned());
                }
                Item::Column(n)=>{
                    let c=bind(n)?.column;headings.push(n.column.clone());
                    if aggregate{
                        let slot=group.iter().position(|&x|x==c).ok_or_else(||error("column must appear in GROUP BY"))?;
                        output.push((true,slot));
                    }else{projection.push(c);}
                }
                Item::Aggregate(a,n)=>{
                    let c=n.as_ref().map(|n|bind(n).map(|c|c.column)).transpose()?;
                    let op=match(*a,c){
                        (Agg::Count,None)=>Aggregate::CountRows,(Agg::Count,Some(c))=>Aggregate::Count(c),
                        (Agg::Sum,Some(c))=>Aggregate::Sum(c),(Agg::Min,Some(c))=>Aggregate::Min(c),
                        (Agg::Max,Some(c))=>Aggregate::Max(c),_=>return Err(error("missing aggregate column")),
                    };
                    let label=match a{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Min=>"min",Agg::Max=>"max"};
                    headings.push(format!("{label}({})",n.as_ref().map_or("*",|n|n.column.as_str())));
                    output.push((false,operations.len()));operations.push(op);
                }
            }
        }
        let table=&mut self.catalog.get_mut(&s.relations[0].table).expect("bound table").table;
        let mut rows=Vec::new();
        if aggregate{
            for g in table.group_by(filters[0].as_ref(),&group,&operations,
                self.limits.max_groups.min(self.limits.max_result_rows))?{
                rows.push(output.iter().map(|&(key,i)|if key{Value::from(g.keys[i])}
                    else{Value::from(g.values[i])}).collect());
            }
        }else{
            let limit=self.limits.max_result_rows;
            table.scan(filters[0].as_ref(),&projection,|batch|{
                if batch.selection().selected_count()>limit.saturating_sub(rows.len()){
                    return Err(QueryError::JoinOutputLimit);}
                for r in batch.selection().rows(){
                    rows.push((0..batch.column_count()).map(|i|
                        Value::from(batch.column(i).expect("bound column").get(r))).collect());
                }Ok(())
            })?;
        }
        Ok(ResultSet::Rows{columns:headings,rows})
    }
}
