//! Native, statement-atomic MERGE with original-snapshot matching.
//! Matching is independent of constraints. An exact shared-dictionary
//! equikey directory accelerates necessary equalities; residual ON
//! and WHEN predicates use the existing typed scalar evaluator.
use super::*;
use super::mutation::MutationTrace;
use super::typed_arithmetic::JoinExpression;
use crate::sql::{MergeAction,MergeMatch,MergeSource,MergeSpec,Scalar,ReturnItem};
use crate::predicate::Compare;
use crate::database::mvcc::row_merge::{translate_row,extend_ranges};
type Row=Vec<Option<i64>>;
const MAX_CELLS:usize=8_388_608;
const MAX_WORK:usize=64*1024*1024;
fn charge(work:&mut usize,n:usize)->Result<(),DatabaseError>{
    *work=work.checked_sub(n).ok_or_else(||error("MERGE work limit"))?;Ok(())
}
fn make_block(rows:&[Row],width:usize)->Result<PredicateBlock,DatabaseError>{
    super::conflict::block(rows,width)
}
fn row_at(block:&PredicateBlock,row:usize)->Row{
    (0..block.column_count()).map(|i|block.column(i).expect("bound column").get(row)).collect()
}
fn eval(program:&JoinExpression,block:&PredicateBlock,dictionary:&mut Dictionary,work:&mut usize)
    ->Result<Vec<Column>,DatabaseError>{
    let mut used=0;let columns=program.eval(block,None,block.row_count(),&mut used,dictionary)?;
    charge(work,used)?;
    if columns.len()!=wide::width(&[program.ty()])||
        columns.iter().any(|column|column.len()!=block.row_count()){
        return Err(error("MERGE expression result shape"));
    }
    Ok(columns)
}
fn truth(program:&JoinExpression,block:&PredicateBlock,dictionary:&mut Dictionary,work:&mut usize)
    ->Result<Vec<bool>,DatabaseError>{
    let columns=eval(program,block,dictionary,work)?;
    let [column]=columns.as_slice()else{return Err(error("MERGE predicate result width"));};
    Ok((0..block.row_count()).map(|i|column.get(i)==Some(1)).collect())
}

struct Scope<'a>{target:&'a Entry,source:&'a Entry,target_alias:&'a str,source_alias:&'a str,types:Vec<LogicalType>}
impl Scope<'_>{
    fn resolve(&self,name:&Name,kind:MergeMatch)->Result<ColumnRef,DatabaseError>{
        let mut found=None;
        for (entry,alias,offset,visible) in [
            (self.target,self.target_alias,0,kind!=MergeMatch::MissingTarget),
            (self.source,self.source_alias,self.target.types.len(),kind!=MergeMatch::MissingSource),
        ]{
            if !visible||name.qualifier.as_ref().is_some_and(|q|q!=alias){continue;}
            if let Some(i)=entry.names.iter().position(|v|v==&name.column){
                if found.is_some(){return Err(error("ambiguous MERGE column"));}
                found=Some(ColumnRef{relation:0,column:offset+i});
            }
        }
        found.ok_or_else(||error(format!("unknown MERGE column {}",name.column)))
    }
    fn guard(&self,e:&Scalar,kind:MergeMatch)->Result<JoinExpression,DatabaseError>{
        JoinExpression::bind_mutation_guard(e,&self.types,&|n|self.resolve(n,kind))
    }
    fn assignment(&self,e:Option<&Scalar>,column:usize,kind:MergeMatch)->Result<Assignment,DatabaseError>{
        let ty=self.target.types[column];let start=wide::start(&self.target.types,column);
        let width=wide::width(&[ty]);
        let source=if let Some(e)=e{
            if let Scalar::Column(name)=e{
                let c=self.resolve(name,kind)?.column;
                if self.types[c]==ty{
                    return Ok(Assignment{start,width,source:Input::Copy(wide::start(&self.types,c))});
                }
            }
            Input::Expression(JoinExpression::bind_mutation_assignment(e,&self.types,&|n|self.resolve(n,kind),ty)?)
        }else{Input::Default(self.target.defaults[start..start+width].to_vec())};
        Ok(Assignment{start,width,source})
    }
    // Necessary equijoin atoms only, never beneath OR/NOT. Shared
    // canonical lanes certify equality for the admitted scalar types.
    fn equikeys(&self,e:&Scalar,out:&mut Vec<(usize,usize)>)->Result<(),DatabaseError>{
        match e{
            Scalar::Logic(true,a,b)=>{self.equikeys(a,out)?;self.equikeys(b,out)?;}
            Scalar::ListCall(crate::list::Function::Comparison(Compare::Eq),args)=>{
                if let [Scalar::Column(a),Scalar::Column(b)]=args.as_slice(){
                    let a=self.resolve(a,MergeMatch::Matched)?.column;
                    let b=self.resolve(b,MergeMatch::Matched)?.column;
                    let split=self.target.types.len();
                    let (a,b)=if a<split&&b>=split{(a,b-split)}else if b<split&&a>=split{(b,a-split)}else{return Ok(());};
                    let ty=self.target.types[a];
                    if ty==self.source.types[b]&&!matches!(ty,LogicalType::Interval|LogicalType::TimeTz)&&
                        !ty.is_nested()&&!ty.is_map()&&!ty.is_sequence()&&
                        !matches!(ty,LogicalType::Blob|LogicalType::BitString){
                        let ta=wide::start(&self.target.types,a);let sb=wide::start(&self.source.types,b);
                        for lane in 0..wide::width(&[ty]){out.push((ta+lane,sb+lane));}
                    }
                }
            }
            _=>{}
        }
        Ok(())
    }
}
enum Input{Copy(usize),Default(Row),Expression(JoinExpression)}
struct Assignment{start:usize,width:usize,source:Input}
enum Action{Update(Vec<Assignment>),Delete,Insert(Vec<Assignment>),Nothing}
struct Clause{kind:MergeMatch,guard:Option<JoinExpression>,action:Action}
fn bind_clauses(scope:&Scope<'_>,clauses:Vec<sql::MergeWhen>)->Result<Vec<Clause>,DatabaseError>{
    let mut result=Vec::new();
    let mut unconditional=Vec::new();
    let target=scope.target;
    let lookup=|name:&str|target.names.iter().position(|c|c==name).ok_or_else(||error("unknown MERGE target column"));
    let source_column=|i:usize|Scalar::Column(Name{qualifier:Some(scope.source_alias.to_owned()),column:scope.source.names[i].clone()});
    for clause in clauses{
        let kind=clause.kind;
        if unconditional.contains(&kind){return Err(error("unreachable MERGE WHEN clause"));}
        if clause.guard.is_none(){unconditional.push(kind);}
        let guard=clause.guard.as_ref().map(|e|scope.guard(e,kind)).transpose()?;
        let action=match clause.action{
            MergeAction::Nothing=>Action::Nothing,
            MergeAction::Delete=>Action::Delete,
            MergeAction::Update(assignments)=>{
                let assignments=if let Some(a)=assignments{a}else{
                    if kind==MergeMatch::MissingSource||target.names.len()!=scope.source.names.len(){
                        return Err(error("implicit MERGE UPDATE requires matching source width"));
                    }
                    target.names.iter().enumerate().map(|(i,name)|(name.clone(),Some(source_column(i)))).collect()
                };
                let mut seen=BTreeSet::new();let mut plan=Vec::new();
                for (name,e) in assignments{
                    let i=lookup(&name)?;
                    if !seen.insert(i){return Err(error("duplicate MERGE assignment"));}
                    plan.push(scope.assignment(e.as_ref(),i,kind)?);
                }
                Action::Update(plan)
            }
            MergeAction::Insert{columns,values,by_name}=>{
                let mut plan=Vec::new();let mut seen=BTreeSet::new();
                let pairs=if by_name{
                    scope.source.names.iter().enumerate().map(|(i,name)|Ok((lookup(name)?,Some(source_column(i)))))
                        .collect::<Result<Vec<_>,DatabaseError>>()?
                }else if let Some(values)=values{
                    let targets=if let Some(columns)=columns{
                        columns.iter().map(|n|lookup(n)).collect::<Result<Vec<_>,_>>()?
                    }else{(0..target.names.len()).collect()};
                    if targets.len()!=values.len(){return Err(error("MERGE INSERT width mismatch"));}
                    targets.into_iter().zip(values).collect()
                }else{
                    if scope.source.names.len()!=target.names.len(){return Err(error("implicit MERGE INSERT width mismatch"));}
                    (0..target.names.len()).map(|i|(i,Some(source_column(i)))).collect()
                };
                for (i,e) in pairs{
                    if !seen.insert(i){return Err(error("duplicate MERGE INSERT column"));}
                    plan.push(scope.assignment(e.as_ref(),i,kind)?);
                }
                Action::Insert(plan)
            }
        };
        result.push(Clause{kind,guard,action});
    }
    Ok(result)
}
fn pair_block(target:Option<&Row>,source:Option<&Row>,tw:usize,sw:usize)->Result<PredicateBlock,DatabaseError>{
    let columns=(0..tw).map(|i|Column::constant(target.and_then(|r|r[i]),1))
        .chain((0..sw).map(|i|Column::constant(source.and_then(|r|r[i]),1))).collect();
    Ok(PredicateBlock::from_columns(1,columns,cache_limit()).map_err(QueryError::from)?)
}
fn choose<'a>(clauses:&'a [Clause],kind:MergeMatch,block:&PredicateBlock,
    dictionary:&mut Dictionary,work:&mut usize)->Result<Option<&'a Action>,DatabaseError>{
    for clause in clauses.iter().filter(|c|c.kind==kind){
        if let Some(guard)=&clause.guard{
            if !truth(guard,block,dictionary,work)?[0]{continue;}
        }
        return Ok(Some(&clause.action));
    }
    Ok(None)
}
fn assign(row:&mut Row,plan:&[Assignment],block:&PredicateBlock,dictionary:&mut Dictionary,work:&mut usize)
    ->Result<(),DatabaseError>{
    for a in plan{
        match &a.source{
            Input::Copy(start)=>for j in 0..a.width{row[a.start+j]=block.column(*start+j).expect("bound MERGE input").get(0);},
            Input::Default(values)=>row[a.start..a.start+a.width].copy_from_slice(values),
            Input::Expression(expression)=>{
                let columns=eval(expression,block,dictionary,work)?;
                for j in 0..a.width{row[a.start+j]=columns[j].get(0);}
            }
        }
    }
    Ok(())
}
pub(super) fn select_source(db:&mut Database,source:MergeSource)->Result<Entry,DatabaseError>{
    match source{
        MergeSource::Table(name)=>super::mvcc::copy_entry(db.catalog.get(&name).ok_or_else(||error("unknown MERGE source table"))?),
        MergeSource::Query(query)=>{
            let Statement::Select(select)=sql::parse_with_types(&query,&db.type_aliases).map_err(DatabaseError::Sql)?
                else{return Err(error("MERGE source requires a query"));};
            let (types,result)=db.select_typed(select)?;
            let ResultSet::Rows{columns,rows}=result else{return Err(error("MERGE query requires rows"));};
            let width=wide::width(&types);
            if columns.len()!=types.len()||width==0||width>256||rows.len()>db.limits.max_table_rows||
                rows.len().saturating_mul(width)>MAX_CELLS||
                columns.iter().collect::<BTreeSet<_>>().len()!=columns.len(){
                return Err(error("MERGE source schema or cell limit"));
            }
            let mut dictionary=Dictionary::default();let n=rows.len();let mut blocks=Vec::new();
            let mut chunk=Vec::new();
            for row in rows{
                if row.len()!=types.len(){return Err(error("MERGE query row width"));}
                let mut lanes=Vec::with_capacity(width);
                for (value,ty) in row.into_iter().zip(&types){
                    let sql::InsertCell::Value(value)=super::insert_input_from_value(value)?else{unreachable!()};
                    lanes.extend(dictionary.encode(*ty,value).map_err(DatabaseError::Sql)?);
                }
                chunk.push(lanes);
                if chunk.len()==BLOCK_ROWS{blocks.push(make_block(&chunk,width)?);chunk.clear();}
            }
            if !chunk.is_empty(){blocks.push(make_block(&chunk,width)?);}
            let logical_width=types.len();
            Ok(Entry{names:columns,types,table:Table::new(width,blocks)?,rows:n,dictionary,
                defaults:vec![None;width],not_null:vec![false;logical_width],checks:Vec::new(),keys:Vec::new(),foreign:Vec::new()})
        }
    }
}
struct MergeOutput{
    inner:returning::Output,actions:Vec<&'static str>,fields:Vec<(usize,String)>,
    data_fields:usize,limit:usize,active:bool,count:usize,
}
impl MergeOutput{
    fn bind(entry:&Entry,table:&str,alias:&str,items:Option<Vec<ReturnItem>>,limit:usize)->Result<Self,DatabaseError>{
        let active=items.is_some();let mut fields=Vec::new();let mut data=Vec::new();let mut width=0;
        for item in items.unwrap_or_default(){
            match item{
                ReturnItem::Star=>{width+=entry.names.len();data.push(ReturnItem::Star);}
                ReturnItem::Column(mut name,heading)=>{
                    if name.qualifier.is_none()&&name.column=="merge_action"{
                        fields.push((width,heading.unwrap_or_else(||"merge_action".into())));width+=1;continue;
                    }
                    if name.qualifier.as_deref()==Some(alias){name.qualifier=Some(sql::object_leaf(table).to_owned());}
                    width+=1;data.push(ReturnItem::Column(name,heading));
                }
            }
        }
        if width>256{return Err(error("MERGE RETURNING projection limit"));}
        let limit=limit.min(MAX_CELLS/width.max(1));
        let data_fields=width-fields.len();
        let inner=returning::Output::bind(entry,table,if data.is_empty(){None}else{Some(data)},limit)?;
        Ok(Self{inner,actions:Vec::new(),fields,data_fields,limit,active,count:0})
    }
    fn push(&mut self,action:&'static str,row:&Row,dictionary:&Dictionary)->Result<(),DatabaseError>{
        if self.active{
            if self.count>=self.limit{return Err(QueryError::JoinOutputLimit.into());}
            self.inner.push(dictionary,|i|row[i])?;
            if !self.fields.is_empty(){self.actions.push(action);}
        }
        self.count+=1;Ok(())
    }
    fn finish(self)->ResultSet{
        if !self.active{return ResultSet::Affected(self.count);}
        let (mut columns,mut rows)=if self.data_fields==0{
            (Vec::new(),vec![Vec::new();self.count])
        }else{
            let ResultSet::Rows{columns,rows}=self.inner.finish(self.count)else{unreachable!()};(columns,rows)
        };
        for (i,heading) in self.fields{
            columns.insert(i,heading);
            for (row,action) in rows.iter_mut().zip(&self.actions){row.insert(i,Value::Text((*action).into()));}
        }
        ResultSet::Rows{columns,rows}
    }
}
fn validate_block(block:&mut PredicateBlock,required:&[usize],checks:&[crate::predicate::FilterProgram])->Result<(),DatabaseError>{
    if required.iter().any(|&i|!block.column(i).is_some_and(super::all_valid)){return Err(error("NOT NULL constraint violation"));}
    super::validate_check_block(checks,block)
}
impl Database{
    pub(super) fn execute_merge(&mut self,name:String,mut spec:MergeSpec,returning:Option<Vec<ReturnItem>>)
        ->Result<(ResultSet,MutationTrace,usize),DatabaseError>{
        // Materialize the source once, before obtaining the target's
        // immutable view. Self-merges therefore also read original data.
        if !self.catalog.contains_key(&name){return Err(error("unknown MERGE target"));}
        let source=select_source(self,std::mem::replace(&mut spec.source,MergeSource::Table(String::new())))?;
        self.execute_merge_materialized(name,spec,source,returning)
    }

    /// The caller can bind a session-local read source before removing
    /// its catalog overlay. Only the persistent target enters mutation
    /// validation, stable row tracking and WAL publication.
    pub(super) fn execute_merge_materialized(&mut self,name:String,spec:MergeSpec,source:Entry,
        returning:Option<Vec<ReturnItem>>)->Result<(ResultSet,MutationTrace,usize),DatabaseError>{
        let target=self.catalog.get(&name).ok_or_else(||error("unknown MERGE target"))?;
        if spec.target_alias==spec.source_alias{return Err(error("duplicate MERGE relation alias"));}
        let tw=target.table.column_count();let sw=source.table.column_count();
        if source.rows.saturating_mul(sw)>MAX_CELLS{return Err(error("MERGE source cell limit"));}
        let mut dictionary=target.dictionary.clone();let mut work=MAX_WORK;
        let scope=Scope{target,source:&source,target_alias:&spec.target_alias,source_alias:&spec.source_alias,
            types:target.types.iter().chain(&source.types).copied().collect()};
        let on=scope.guard(&spec.on,MergeMatch::Matched)?;
        let mut keys=Vec::new();scope.equikeys(&spec.on,&mut keys)?;keys.sort_unstable();keys.dedup();
        let clauses=bind_clauses(&scope,spec.clauses)?;
        let mut source_rows=Vec::with_capacity(source.rows);
        for id in 0..source.table.block_count(){
            let block=source.table.block_at(id)?;
            charge(&mut work,block.row_count().saturating_mul(sw))?;
            for i in 0..block.row_count(){source_rows.push(translate_row(&block,i,&source.types,&source.dictionary,&mut dictionary)?);}
        }
        if source_rows.len()!=source.rows{return Err(error("MERGE source row count"));}
        let mut directory=BTreeMap::<Vec<i64>,Vec<usize>>::new();
        if !keys.is_empty(){
            for (i,row) in source_rows.iter().enumerate(){
                if let Some(key)=keys.iter().map(|&(_,s)|row[s]).collect::<Option<Vec<_>>>(){
                    directory.entry(key).or_default().push(i);
                }
            }
        }
        let mut matched_source=vec![false;source_rows.len()];
        let mut edits=BTreeMap::<usize,Option<Row>>::new();let mut inserts=Vec::new();
        let mut output=MergeOutput::bind(target,&name,&spec.target_alias,returning,self.limits.max_result_rows)?;
        let mut offset=0usize;
        for id in 0..target.table.block_count(){
            let block=target.table.block_at(id)?;
            for i in 0..block.row_count(){
                charge(&mut work,tw)?;
                let row=row_at(&block,i);let pos=offset+i;
                let key=keys.iter().map(|&(t,_)|row[t]).collect::<Option<Vec<_>>>();
                let candidates=if keys.is_empty(){None}else{
                    Some(key.as_ref().and_then(|key|directory.get(key)).map(Vec::as_slice).unwrap_or(&[]))
                };
                let mut matched=false;let mut selected=false;
                let mut run=|candidate:usize|->Result<(),DatabaseError>{
                    charge(&mut work,tw.saturating_add(sw).max(1))?;
                    let paired=pair_block(Some(&row),Some(&source_rows[candidate]),tw,sw)?;
                    if !truth(&on,&paired,&mut dictionary,&mut work)?[0]{return Ok(());}
                    matched=true;matched_source[candidate]=true;
                    let Some(action)=choose(&clauses,MergeMatch::Matched,&paired,&mut dictionary,&mut work)?else{return Ok(());};
                    match action{
                        Action::Nothing=>{},
                        Action::Delete|Action::Update(_)=>{
                            if selected{return Err(error("MERGE target row matches multiple modifying source rows"));}
                            selected=true;
                            match action{
                                Action::Delete=>{output.push("DELETE",&row,&dictionary)?;edits.insert(pos,None);}
                                Action::Update(plan)=>{
                                    let mut next=row.clone();assign(&mut next,plan,&paired,&mut dictionary,&mut work)?;
                                    output.push("UPDATE",&next,&dictionary)?;edits.insert(pos,Some(next));
                                }
                                _=>unreachable!(),
                            }
                        }
                        Action::Insert(_)=>return Err(error("invalid matched MERGE INSERT")),
                    }
                    Ok(())
                };
                if let Some(candidates)=candidates{for &candidate in candidates{run(candidate)?;}}
                else{for candidate in 0..source_rows.len(){run(candidate)?;}}
                drop(run);
                if !matched{
                    let paired=pair_block(Some(&row),None,tw,sw)?;
                    if let Some(action)=choose(&clauses,MergeMatch::MissingSource,&paired,&mut dictionary,&mut work)?{
                        match action{
                            Action::Nothing=>{},
                            Action::Delete=>{output.push("DELETE",&row,&dictionary)?;edits.insert(pos,None);}
                            Action::Update(plan)=>{
                                let mut next=row.clone();assign(&mut next,plan,&paired,&mut dictionary,&mut work)?;
                                output.push("UPDATE",&next,&dictionary)?;edits.insert(pos,Some(next));
                            }
                            Action::Insert(_)=>return Err(error("invalid missing-source MERGE INSERT")),
                        }
                    }
                }
                if edits.len().saturating_mul(tw)>MAX_CELLS{return Err(error("MERGE staged edit cell limit"));}
            }
            offset=offset.checked_add(block.row_count()).ok_or(QueryError::Overflow)?;
        }
        if offset!=target.rows{return Err(error("MERGE target row count"));}
        for (i,row) in source_rows.iter().enumerate(){
            if matched_source[i]{continue;}
            charge(&mut work,tw.saturating_add(sw).max(1))?;
            let paired=pair_block(None,Some(row),tw,sw)?;
            if let Some(action)=choose(&clauses,MergeMatch::MissingTarget,&paired,&mut dictionary,&mut work)?{
                match action{
                    Action::Nothing=>{},
                    Action::Insert(plan)=>{
                        let mut next=target.defaults.clone();assign(&mut next,plan,&paired,&mut dictionary,&mut work)?;
                        if (edits.len()+inserts.len()+1).saturating_mul(tw)>MAX_CELLS{return Err(error("MERGE staged edit cell limit"));}
                        output.push("INSERT",&next,&dictionary)?;inserts.push(next);
                    }
                    _=>return Err(error("invalid missing-target MERGE action")),
                }
            }
        }
        let inserted=inserts.len();
        let mut trace=MutationTrace{selected:edits.keys().copied().collect(),order:Vec::new()};
        if edits.is_empty()&&inserts.is_empty(){
            trace.order.extend(0..target.rows);return Ok((output.finish(),trace,0));
        }
        let deleted=edits.values().filter(|v|v.is_none()).count();
        let count=target.rows.checked_sub(deleted).and_then(|n|n.checked_add(inserted)).ok_or(QueryError::Overflow)?;
        if count>self.limits.max_table_rows{return Err(error("MERGE table row limit"));}
        let required=super::required_lanes(&target.types,&target.not_null);
        let checks=super::compile_checks(&target.checks,&target.names,&target.types,&dictionary,None)?;
        let mut kept=Vec::new();let mut ranges=vec![None;tw];let mut resident=Vec::new();
        let mut dirty=Vec::new();let mut disk_order=Vec::new();let mut resident_order=Vec::new();
        let disk_count=target.table.disk_count();let mut offset=0usize;
        for id in 0..target.table.block_count(){
            let old=target.table.block_at(id)?;let n=old.row_count();let end=offset+n;
            if edits.range(offset..end).next().is_none(){
                if id<disk_count{
                    kept.push(id);extend_ranges(&target.table,id,&mut ranges)?;disk_order.extend(offset..end);
                }else{
                    let columns=(0..tw).map(|i|old.column(i).expect("bound column").clone()).collect();
                    resident.push(PredicateBlock::from_columns(n,columns,cache_limit()).map_err(QueryError::from)?);
                    resident_order.extend(offset..end);
                }
            }else{
                let keep=(offset..end).filter(|p|edits.get(p)!=Some(&None)).collect::<Vec<_>>();
                if !keep.is_empty(){
                    let take=keep.iter().map(|p|p-offset).collect::<Vec<_>>();
                    let mut columns=Vec::with_capacity(tw);
                    charge(&mut work,n.saturating_mul(tw))?;
                    for lane in 0..tw{
                        let old_col=old.column(lane).expect("bound MERGE column");
                        let value=|p:usize|edits.get(&p).and_then(|r|r.as_ref())
                            .map_or_else(||old_col.get(p-offset),|row|row[lane]);
                        let unchanged=keep.iter().all(|&p|value(p)==old_col.get(p-offset));
                        let column=if unchanged{
                            if keep.len()==n{old_col.clone()}else{old_col.take(&take).map_err(QueryError::from)?}
                        }else{crate::representation::choose(keep.iter().map(|&p|value(p)).collect())};
                        columns.push(column);
                    }
                    let mut block=PredicateBlock::from_columns(keep.len(),columns,cache_limit()).map_err(QueryError::from)?;
                    validate_block(&mut block,&required,&checks)?;
                    dirty.push(resident.len());resident.push(block);resident_order.extend(keep);
                }
            }
            offset=end;
        }
        for chunk in inserts.chunks(BLOCK_ROWS){
            let mut block=make_block(chunk,tw)?;validate_block(&mut block,&required,&checks)?;
            dirty.push(resident.len());resident.push(block);
        }
        let disk=target.table.disk_blocks().map(|d|d.subset(&kept,ranges)).transpose()?;
        let mut table=Table::with_base(tw,disk,resident)?;table.inherit_index_cache(&target.table);
        let dirty=dirty.into_iter().map(|i|table.disk_count()+i).collect::<BTreeSet<_>>();
        super::validate_statement_keys(&table,&[],&target.types,&target.keys,Some(&dirty),self.in_transaction())?;
        disk_order.extend(resident_order);trace.order=disk_order;
        if table.logical_rows()!=count||trace.order.len()+inserted!=count{return Err(error("MERGE physical row count"));}
        let entry=Entry{names:target.names.clone(),types:target.types.clone(),rows:count,dictionary,
            defaults:target.defaults.clone(),not_null:target.not_null.clone(),checks:target.checks.clone(),
            keys:target.keys.clone(),foreign:target.foreign.clone(),table};
        let old=self.catalog.insert(name.clone(),entry).expect("bound MERGE target");
        if let Err(e)=super::foreign::validate_catalog(&self.catalog){self.catalog.insert(name,old);return Err(e);}
        Ok((output.finish(),trace,inserted))
    }
}
