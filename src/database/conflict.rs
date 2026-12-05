//! Exact native conflict resolution with optional row locations.
//! The existing constraint validators remain the final authority.
use super::{cache_limit,error,key_lanes,DatabaseError,Entry,ResultSet};
use crate::predicate::PredicateBlock;
use crate::query::{QueryError,Table,BLOCK_ROWS};
use crate::sql::{ConflictAction,UpsertValue};
use crate::text::Dictionary;
use std::collections::{BTreeMap,BTreeSet};

const MAX_CELLS:usize=8_388_608;
const MAX_WORK:usize=64*1024*1024;
type Row=Vec<Option<i64>>;
type Tuple=Vec<i64>;
fn charge(work:&mut usize,n:usize)->Result<(),DatabaseError>{
    *work=work.checked_sub(n).ok_or_else(||error("conflict verification work limit"))?;Ok(())
}
// Physical lanes retain the existing range/affine fast path. Computed
// keys use the exact same bound expression DAG as UNIQUE validation.
pub(super) struct Arbiter{
    lanes:Vec<usize>,
    program:Option<crate::expression::ExpressionProgram>,
}
impl Arbiter{
    fn bind(entry:&Entry,key:&super::KeyConstraint)->Result<Self,DatabaseError>{
        if key.expressions.is_some(){
            let (lanes,program)=super::expression_index::compile(&entry.types,key)?;
            Ok(Self{lanes,program:Some(program)})
        }else{Ok(Self{lanes:key_lanes(&entry.types,key),program:None})}
    }
    fn width(&self)->usize{self.program.as_ref().map_or(self.lanes.len(),|p|p.output_count())}
    fn input_keys(&self,rows:&[Row],width:usize,work:&mut usize)->Result<Vec<Option<Tuple>>,DatabaseError>{
        charge(work,rows.len().saturating_mul(self.width()))?;
        if let Some(program)=&self.program{
            let mut keys=Vec::with_capacity(rows.len());
            for chunk in rows.chunks(BLOCK_ROWS){
                charge(work,chunk.len().saturating_mul(width))?;
                let block=block(chunk,width)?;
                let columns=super::expression_index::evaluate(&block,&self.lanes,program,work)?;
                for row in 0..chunk.len(){keys.push(columns.iter().map(|column|column.get(row)).collect());}
            }
            Ok(keys)
        }else{Ok(rows.iter().map(|row|tuple(row,&self.lanes)).collect())}
    }
    fn hits(&self,entry:&Entry,candidates:&BTreeSet<Tuple>,locate:bool,work:&mut usize)
        ->Result<BTreeMap<Tuple,Option<(usize,usize)>>,DatabaseError>{
        let Some(program)=&self.program else{return old_hits(entry,&self.lanes,candidates,locate,work);};
        let mut hits=BTreeMap::new();
        for id in 0..entry.table.block_count(){
            if hits.len()==candidates.len(){break;}
            let block=entry.table.block_at(id)?;
            let columns=super::expression_index::evaluate(&block,&self.lanes,program,work)?;
            charge(work,block.row_count().saturating_mul(self.width()))?;
            for row in 0..block.row_count(){
                if let Some(key)=columns.iter().map(|column|column.get(row)).collect::<Option<Tuple>>(){
                    if candidates.contains(&key){hits.insert(key,Some((id,row)));}
                }
            }
        }
        Ok(hits)
    }
}
pub(super) fn targets(entry:&Entry,action:&ConflictAction)->Result<Vec<Arbiter>,DatabaseError>{
    let target=match action{
        ConflictAction::Error=>return Ok(Vec::new()),
        ConflictAction::Ignore(target)|ConflictAction::Update(target,..)=>target.as_ref(),
        ConflictAction::Replace=>None,
    };
    let immediate=entry.keys.iter().filter(|key|key.unique&&!key.deferred).collect::<Vec<_>>();
    if immediate.is_empty(){return Err(error("ON CONFLICT requires an immediate UNIQUE or PRIMARY KEY"));}
    if let Some(sources)=target{
        let signature=super::expression_index::target_signature(sources,&entry.names)?;
        for key in immediate{
            if super::expression_index::key_signature(key)?==signature{
                return Ok(vec![Arbiter::bind(entry,key)?]);
            }
        }
        return Err(error("conflict target is not a unique key"));
    }
    // Redundant identical unique definitions describe the same
    // arbiter and do not make an otherwise unambiguous update fail.
    let mut distinct=BTreeMap::new();
    for key in immediate{distinct.entry(super::expression_index::key_signature(key)?).or_insert(key);}
    if action.updates()&&distinct.len()!=1{return Err(error("UPSERT requires an explicit conflict target for multiple keys"));}
    distinct.into_values().map(|key|Arbiter::bind(entry,key)).collect()
}
pub(super) fn block(rows:&[Row],width:usize)->Result<PredicateBlock,DatabaseError>{
    let columns=(0..width).map(|i|crate::representation::choose(rows.iter().map(|r|r[i]).collect())).collect();
    Ok(PredicateBlock::from_columns(rows.len(),columns,cache_limit()).map_err(QueryError::from)?)
}
fn tuple(row:&Row,lanes:&[usize])->Option<Tuple>{
    lanes.iter().map(|&i|row[i]).collect()
}
/// Collect only proposed non-NULL tuples. Probe old support without
/// building an old-row index; every retained hit is an exact conflict.
fn old_hits(entry:&Entry,lanes:&[usize],candidates:&BTreeSet<Tuple>,locate:bool,work:&mut usize)
    ->Result<BTreeMap<Tuple,Option<(usize,usize)>>,DatabaseError>
{
    let mut hits=BTreeMap::new();
    if candidates.is_empty(){return Ok(hits);}
    let mut ranges=vec![(i64::MAX,i64::MIN);lanes.len()];
    for k in candidates{
        for (r,&v) in ranges.iter_mut().zip(k){r.0=r.0.min(v);r.1=r.1.max(v);}
    }
    let excludes=|i:usize,range:Option<(i64,i64)>|range.map_or(true,|(lo,hi)|hi<ranges[i].0||lo>ranges[i].1);
    for id in 0..entry.table.block_count(){
        if hits.len()==candidates.len(){break;}
        charge(work,lanes.len())?;
        if let Some((summary,rows))=entry.table.disk_blocks().and_then(|d|d.summary(id).zip(d.page_rows(id))){
            if lanes.iter().enumerate().any(|(i,&c)|excludes(i,summary[c].range)){continue;}
            if !locate&&lanes.len()==1&&candidates.len()<=rows{
                let s=summary[lanes[0]];
                if let Some(step)=s.stride.filter(|&s|s!=0&&!summary[lanes[0]].has_null){
                    let (lo,hi)=s.range.expect("nonempty range");
                    charge(work,candidates.len())?;
                    for k in candidates{
                        if k[0]>=lo&&k[0]<=hi&&(k[0] as i128-lo as i128).rem_euclid(step as i128)==0{
                            hits.insert(k.clone(),None);
                        }
                    }
                    continue;
                }
            }
        }
        let block=entry.table.block_at(id)?;
        let columns=lanes.iter().map(|&i|block.column(i).expect("bound conflict lane")).collect::<Vec<_>>();
        if columns.iter().enumerate().any(|(i,c)|excludes(i,c.range())){continue;}
        // Any all-valid nonconstant affine lane determines the row.
        if candidates.len()<=block.row_count(){
            if let Some((i,(base,step)))=columns.iter().enumerate().find_map(|(i,c)|
                c.affine_parameters().filter(|&(_,s)|s!=0&&c.validity_words().is_none()).map(|p|(i,p))){
                charge(work,candidates.len().saturating_mul(lanes.len()))?;
                for k in candidates{
                    if hits.contains_key(k){continue;}
                    let delta=k[i] as i128-base as i128;let step=step as i128;
                    if delta%step!=0{continue;}
                    let Ok(row)=usize::try_from(delta/step)else{continue;};
                    if row<block.row_count()&&columns.iter().zip(k).all(|(c,&v)|c.get(row)==Some(v)){hits.insert(k.clone(),Some((id,row)));}
                }
                continue;
            }
        }
        charge(work,block.row_count().saturating_mul(lanes.len()))?;
        for row in 0..block.row_count(){
            if let Some(k)=columns.iter().map(|c|c.get(row)).collect::<Option<Tuple>>(){
                if candidates.contains(&k){hits.insert(k,Some((id,row)));}
            }
        }
    }
    Ok(hits)
}
pub(super) fn retain_new(entry:&Entry,arbiters:&[Arbiter],rows:Vec<Row>)->Result<Vec<Row>,DatabaseError>{
    let mut work=MAX_WORK;let mut cells=0usize;
    let mut seen=Vec::new();let mut input_keys=Vec::new();
    // Include NULL-bearing tuples in the admission budget: their
    // outer vector also consumes space even when no key is present.
    for arbiter in arbiters{
        cells=cells.checked_add(rows.len().saturating_mul(arbiter.width().max(1)))
            .ok_or_else(||error("conflict cell overflow"))?;
        if cells>MAX_CELLS{return Err(error("conflict candidate cell limit"));}
        let keys=arbiter.input_keys(&rows,entry.table.column_count(),&mut work)?;
        let candidates=keys.iter().filter_map(|key|key.clone()).collect::<BTreeSet<_>>();
        seen.push(arbiter.hits(entry,&candidates,false,&mut work)?.into_keys().collect::<BTreeSet<_>>());
        input_keys.push(keys.into_iter());
    }
    let mut out=Vec::new();
    for row in rows{
        let keys=input_keys.iter_mut().map(|keys|keys.next().expect("bound conflict input")).collect::<Vec<_>>();
        if keys.iter().zip(&seen).any(|(key,set)|key.as_ref().is_some_and(|key|set.contains(key))){continue;}
        for (key,set) in keys.into_iter().zip(&mut seen){if let Some(key)=key{set.insert(key);}}
        out.push(row);
    }
    Ok(out)
}


// Every RHS observes the original stored row and original EXCLUDED
// row, including when two assignments reference each other's targets.
#[derive(Clone,Copy,PartialEq,Eq)]
enum InputLane{Old(usize),Excluded(usize)}
struct AssignmentExpression{
    inputs:Vec<InputLane>,
    program:crate::expression::ExpressionProgram,
}
enum Source{Old(usize),Excluded(usize),Constant(Vec<Option<i64>>),Expression(AssignmentExpression)}
fn bind_expression(entry:&Entry,table:&str,source:&str,target:super::LogicalType)->Result<Source,DatabaseError>{
    use crate::sql::Scalar;
    use crate::expression::{Expression,ExpressionProgram};
    let expression=crate::sql::parse_index_expression(source).map_err(DatabaseError::Sql)?;
    let resolve=|name:&crate::sql::Name|->Result<(bool,usize),DatabaseError>{
        let excluded=match name.qualifier.as_deref(){
            None=>false,
            Some("excluded")=>true,
            Some(q) if q==crate::sql::object_leaf(table)=>false,
            _=>return Err(error("unknown UPSERT expression qualifier")),
        };
        let i=entry.names.iter().position(|n|n==&name.column).ok_or_else(||error("unknown UPSERT expression column"))?;
        Ok((excluded,i))
    };
    if let Scalar::Column(name)=&expression{
        let (excluded,i)=resolve(name)?;
        if entry.types[i]==target{
            let lane=crate::wide::start(&entry.types,i);
            return Ok(if excluded{Source::Excluded(lane)}else{Source::Old(lane)});
        }
    }
    if super::expression_index::type_name(target).is_none(){
        return Err(error("UPSERT arithmetic assignment requires integer or BOOLEAN target"));
    }
    let mut dependencies=Vec::<(bool,usize)>::new();
    super::expression_index::render(&expression,&mut |name|{
        let dep=resolve(name)?;
        if let Some(i)=dependencies.iter().position(|d|*d==dep){return Ok(i);}
        let i=dependencies.len();dependencies.push(dep);Ok(i)
    })?;
    let types=dependencies.iter().map(|&(_,i)|entry.types[i]).collect::<Vec<_>>();
    if types.iter().any(|&ty|super::expression_index::type_name(ty).is_none()){
        return Err(error("UPSERT arithmetic dependencies require integer or BOOLEAN"));
    }
    let (mut expression,ty)=super::scalar::bind_scalar(&expression,&types,&|name|{
        let dep=resolve(name)?;
        let column=dependencies.iter().position(|d|*d==dep).ok_or_else(||error("unbound UPSERT dependency"))?;
        Ok(crate::optimizer::ColumnRef{relation:0,column})
    })?;
    if ty!=target{
        expression=Expression::Recode{input:Box::new(expression),source:ty,target,try_cast:false};
    }
    let inputs=dependencies.into_iter().map(|(excluded,i)|{
        let lane=crate::wide::start(&entry.types,i);
        if excluded{InputLane::Excluded(lane)}else{InputLane::Old(lane)}
    }).collect::<Vec<_>>();
    let program=ExpressionProgram::compile(inputs.len().max(1),&[expression]).map_err(QueryError::from)?;
    Ok(Source::Expression(AssignmentExpression{inputs,program}))
}
fn evaluate_assignment(expression:&AssignmentExpression,old:&PredicateBlock,patch:&BTreeMap<usize,Row>,
    work:&mut usize)->Result<crate::predicate::Column,DatabaseError>{
    let n=patch.len();
    charge(work,n.saturating_mul(expression.program.instruction_count().saturating_add(expression.inputs.len())))?;
    let mut columns=expression.inputs.iter().map(|source|{
        let values=patch.iter().map(|(&i,row)|match source{
            InputLane::Old(lane)=>old.column(*lane).expect("bound old UPSERT lane").get(i),
            InputLane::Excluded(lane)=>row[*lane],
        }).collect();
        crate::representation::choose(values)
    }).collect::<Vec<_>>();
    if columns.is_empty(){columns.push(crate::predicate::Column::constant(None,n));}
    let block=PredicateBlock::from_columns(n,columns,cache_limit()).map_err(QueryError::from)?;
    let mut result=expression.program.execute(&block,None).map_err(QueryError::from)?;
    result.pop().ok_or_else(||error("missing UPSERT assignment result"))
}
struct Assignment{start:usize,width:usize,source:Source}
fn bind_assignments(entry:&Entry,table:&str,dictionary:&mut Dictionary,action:&ConflictAction)
    ->Result<Vec<Assignment>,DatabaseError>
{
    let mut plan=Vec::new();
    let mut seen=BTreeSet::new();
    let bind=|name:&str|entry.names.iter().position(|n|n==name).ok_or_else(||error("unknown UPSERT column"));
    let assignments=match action{
        ConflictAction::Replace=>{
            for (i,&ty) in entry.types.iter().enumerate(){
                let start=crate::wide::start(&entry.types,i);
                plan.push(Assignment{start,width:if ty.is_wide(){2}else{1},source:Source::Excluded(start)});
            }
            return Ok(plan);
        }
        ConflictAction::Update(_,assignments,_)=>assignments,
        _=>return Err(error("invalid UPSERT action")),
    };
    for (name,value) in assignments{
        let col=bind(&name)?;
        if !seen.insert(col){return Err(error("duplicate UPSERT assignment"));}
        let ty=entry.types[col];
        let start=crate::wide::start(&entry.types,col);
        let width=if ty.is_wide(){2}else{1};
        let source=match value{
            UpsertValue::Excluded(name)=>{
                let from=bind(&name)?;
                if entry.types[from]!=ty{return Err(error("UPSERT EXCLUDED requires matching logical types"));}
                Source::Excluded(crate::wide::start(&entry.types,from))
            }
            UpsertValue::Expression(source)=>bind_expression(entry,table,source,ty)?,
            UpsertValue::Default=>Source::Constant(entry.defaults[start..start+width].to_vec()),
            UpsertValue::Literal(value)=>Source::Constant(dictionary.encode(ty,value.clone()).map_err(DatabaseError::Sql)?),
        };
        plan.push(Assignment{start,width,source});
    }
    if plan.is_empty(){return Err(error("empty UPSERT assignment"));}
    Ok(plan)
}
// WHERE is evaluated on actual conflicts only, before recording the
// mutation trace. A false/UNKNOWN predicate never inserts the rejected
// candidate and never creates an MVCC write reservation.
fn bind_guard(entry:&Entry,table:&str,action:&ConflictAction)
    ->Result<Option<super::typed_arithmetic::JoinExpression>,DatabaseError>{
    let ConflictAction::Update(_,_,Some(source))=action else{return Ok(None);};
    let expression=crate::sql::parse_index_expression(source).map_err(DatabaseError::Sql)?;
    let types=entry.types.iter().chain(&entry.types).copied().collect::<Vec<_>>();
    let resolve=|name:&crate::sql::Name|->Result<crate::optimizer::ColumnRef,DatabaseError>{
        let offset=match name.qualifier.as_deref(){
            Some("excluded")=>entry.types.len(),
            None=>0,
            Some(q) if q==crate::sql::object_leaf(table)=>0,
            _=>return Err(error("unknown UPSERT predicate qualifier")),
        };
        let col=entry.names.iter().position(|n|n==&name.column).ok_or_else(||error("unknown UPSERT predicate column"))?;
        Ok(crate::optimizer::ColumnRef{relation:0,column:offset+col})
    };
    Ok(Some(super::typed_arithmetic::JoinExpression::bind_mutation_guard(&expression,&types,&resolve)?))
}
fn apply_guard(entry:&Entry,guard:&super::typed_arithmetic::JoinExpression,
    patches:&mut BTreeMap<usize,BTreeMap<usize,Row>>,dictionary:&mut Dictionary,work:&mut usize)
    ->Result<(),DatabaseError>{
    let width=entry.table.column_count();
    for (&id,patch) in patches.iter_mut(){
        let old=entry.table.block_at(id)?;
        let n=patch.len();
        charge(work,n.saturating_mul(width).saturating_mul(2))?;
        let rows=patch.keys().copied().collect::<Vec<_>>();
        let mut columns=(0..width).map(|lane|old.column(lane).expect("bound UPSERT column").take(&rows))
            .collect::<Result<Vec<_>,_>>().map_err(QueryError::from)?;
        for lane in 0..width{
            columns.push(crate::representation::choose(patch.values().map(|row|row[lane]).collect()));
        }
        let block=PredicateBlock::from_columns(n,columns,cache_limit()).map_err(QueryError::from)?;
        let mut evaluated=0;
        let result=guard.eval(&block,None,n,&mut evaluated,dictionary)?;
        charge(work,evaluated)?;
        let [column]=result.as_slice()else{return Err(error("UPSERT predicate result width"));};
        let mut pos=0;
        patch.retain(|_,_|{let accept=column.get(pos)==Some(1);pos+=1;accept});
    }
    patches.retain(|_,patch|!patch.is_empty());Ok(())
}
// SELECT with an empty result still binds every assignment. Durable
// execution can then elide the empty materialized statement safely.
pub(super) fn validate_assignments(entry:&Entry,table:&str,action:&ConflictAction)->Result<(),DatabaseError>{
    bind_assignments(entry,table,&mut entry.dictionary.clone(),action)?;
    bind_guard(entry,table,action)?;Ok(())
}
fn extend_ranges(ranges:&mut [Option<(i64,i64)>],block:&PredicateBlock){
    for (i,r) in ranges.iter_mut().enumerate(){
        if let Some((lo,hi))=block.column(i).expect("bound column").range(){
            *r=Some(r.map_or((lo,hi),|(a,b)|(a.min(lo),b.max(hi))));
        }
    }
}
fn validate_block(block:&mut PredicateBlock,required:&[usize],checks:&[crate::predicate::FilterProgram])
    ->Result<(),DatabaseError>
{
    if required.iter().any(|&c|!block.column(c).is_some_and(super::all_valid)){
        return Err(error("NOT NULL constraint violation"));
    }
    super::validate_check_block(checks,block)
}
/// Bind one certified arbiter against the statement's original snapshot.
/// Deduplicate its non-NULL input keys before resolving actions (first
/// input wins). No source row can update the same old row twice.
pub(super) fn upsert(entry:&mut Entry,table:&str,arbiters:&[Arbiter],rows:Vec<Row>,mut dictionary:Dictionary,
    action:ConflictAction,max_rows:usize,mut output:super::returning::Output,
    mut trace:Option<&mut super::mutation::MutationTrace>,defer:bool)->Result<ResultSet,DatabaseError>
{
    let [arbiter]=arbiters else{return Err(error("UPSERT requires one conflict target"));};
    let width=entry.table.column_count();
    if rows.len().checked_mul(width).map_or(true,|n|n>MAX_CELLS){
        return Err(error("UPSERT candidate cell limit"));
    }
    let plan=bind_assignments(entry,table,&mut dictionary,&action)?;
    let guard=bind_guard(entry,table,&action)?;
    if rows.is_empty(){
        if let Some(t)=trace{t.order.extend(0..entry.rows);}
        return Ok(output.finish(0));
    }
    let mut work=MAX_WORK;
    if rows.len().saturating_mul(arbiter.width())>MAX_CELLS{return Err(error("UPSERT key cell limit"));}
    let input_keys=arbiter.input_keys(&rows,width,&mut work)?;
    let candidates=input_keys.iter().filter_map(|key|key.clone()).collect::<BTreeSet<_>>();
    let hits=arbiter.hits(entry,&candidates,true,&mut work)?;
    let mut used=BTreeSet::new();
    let mut patches=BTreeMap::<usize,BTreeMap<usize,Row>>::new();
    let mut inserts=Vec::new();
    for (row,key) in rows.into_iter().zip(input_keys){
        if let Some(key)=key{
            if !used.insert(key.clone()){continue;}
            if let Some(location)=hits.get(&key){
                let (block_id,row_id)=(*location).ok_or_else(||error("missing UPSERT row location"))?;
                patches.entry(block_id).or_default().insert(row_id,row);
                continue;
            }
        }
        inserts.push(row);
    }
    if let Some(guard)=&guard{
        apply_guard(entry,guard,&mut patches,&mut dictionary,&mut work)?;
    }
    if let Some(t)=trace.as_deref_mut(){
        let disk_count=entry.table.disk_count();
        let mut disk_order=Vec::new();let mut resident_order=Vec::new();let mut offset=0usize;
        for id in 0..entry.table.block_count(){
            let n=if id<disk_count{
                entry.table.disk_blocks().and_then(|d|d.page_rows(id))
                    .ok_or_else(||error("missing UPSERT disk row count"))?
            }else{entry.table.blocks.get(id-disk_count)
                .ok_or_else(||error("missing UPSERT resident block"))?.row_count()};
            let end=offset.checked_add(n).ok_or(QueryError::Overflow)?;
            if let Some(patch)=patches.get(&id){
                t.selected.extend(patch.keys().map(|&row|offset+row));
                resident_order.extend(offset..end);
            }else if id<disk_count{disk_order.extend(offset..end);}
            else{resident_order.extend(offset..end);}
            offset=end;
        }
        disk_order.extend(resident_order);
        if disk_order.len()!=entry.rows{return Err(error("UPSERT row trace mismatch"));}
        t.order=disk_order;
    }
    let count=entry.rows.checked_add(inserts.len()).ok_or(QueryError::Overflow)?;
    if count>max_rows{return Err(error("table row limit"));}
    let affected=inserts.len()+patches.values().map(BTreeMap::len).sum::<usize>();
    if output.active(){
        output.reserve_rows(affected)?;
        for row in &inserts{output.push(&dictionary,|i|row[i])?;}
    }
    let checks=super::compile_checks(&entry.checks,&entry.names,&entry.types,&dictionary,None)?;
    let required=super::required_lanes(&entry.types,&entry.not_null);
    let mut appended=Vec::new();
    for chunk in inserts.chunks(BLOCK_ROWS){
        let mut b=block(chunk,width)?;validate_block(&mut b,&required,&checks)?;appended.push(b);
    }
    if patches.is_empty(){
        let start=entry.table.block_count();
        let dirty=(start..start+appended.len()).collect::<BTreeSet<_>>();
        super::validate_statement_keys(&entry.table,&appended,&entry.types,&entry.keys,Some(&dirty),defer)?;
        entry.table.blocks.extend(appended);entry.rows=count;entry.dictionary=dictionary;
        return Ok(output.finish(affected));
    }

    // Only touched columns of touched blocks get new codecs. Unchanged
    // resident columns retain their immutable backing; unchanged disk
    // pages retain their directory entries. Stage the complete table.
    let mut replacements=BTreeMap::new();
    for (id,patch) in patches{
        let old=entry.table.block_at(id)?;
        charge(&mut work,old.row_count().saturating_mul(width))?;
        let mut columns=(0..width).map(|i|old.column(i).expect("bound column").clone()).collect::<Vec<_>>();
        for assignment in &plan{
            let computed=match &assignment.source{
                Source::Expression(expression)=>Some(evaluate_assignment(expression,&old,&patch,&mut work)?),
                _=>None,
            };
            for j in 0..assignment.width{
                let c=assignment.start+j;
                let values=patch.iter().enumerate().map(|(pos,(&i,row))|{
                    let value=match &assignment.source{
                        Source::Old(start)=>old.column(*start+j).expect("bound old UPSERT lane").get(i),
                        Source::Excluded(start)=>row[*start+j],
                        Source::Constant(values)=>values[j],
                        Source::Expression(_)=>computed.as_ref().expect("evaluated UPSERT assignment").get(pos),
                    };
                    (i,value)
                }).collect::<Vec<_>>();
                if values.iter().all(|&(i,value)|columns[c].get(i)==value){continue;}
                let mut updates=values.into_iter().peekable();
                let values=(0..old.row_count()).map(|i|{
                    if updates.peek().is_some_and(|&(row,_)|row==i){updates.next().expect("matching row").1}
                    else{columns[c].get(i)}
                }).collect();
                columns[c]=crate::representation::choose(values);
            }
        }
        let mut b=PredicateBlock::from_columns(old.row_count(),columns,cache_limit()).map_err(QueryError::from)?;
        validate_block(&mut b,&required,&checks)?;
        if output.active(){
            for &row in patch.keys(){
                output.push(&dictionary,|i|b.column(i).expect("bound column").get(row))?;
            }
        }
        replacements.insert(id,b);
    }

    let disk_count=entry.table.disk_count();
    let mut kept=Vec::new();let mut ranges=vec![None;width];
    let disk=if let Some(disk)=entry.table.disk_blocks(){
        if replacements.keys().any(|&i|i<disk_count){
            for id in 0..disk_count{
                if replacements.contains_key(&id){continue;}
                kept.push(id);
                charge(&mut work,width)?;
                if let Some(summary)=disk.summary(id){
                    for (dst,s) in ranges.iter_mut().zip(summary){
                        if let Some((lo,hi))=s.range{
                            *dst=Some(dst.map_or((lo,hi),|(a,b):(i64,i64)|(a.min(lo),b.max(hi))));
                        }
                    }
                }else{extend_ranges(&mut ranges,&*entry.table.block_at(id)?);}
            }
            Some(disk.subset(&kept,ranges)?)
        }else{Some(disk.clone())}
    }else{None};
    let base=disk.as_ref().map_or(0,|d|d.len());
    let mut resident=Vec::new();let mut dirty=BTreeSet::new();
    for id in 0..entry.table.block_count(){
        if let Some(replacement)=replacements.remove(&id){
            dirty.insert(base+resident.len());resident.push(replacement);
        }else if id>=disk_count{
            let old=entry.table.block_at(id)?;
            let columns=(0..width).map(|i|old.column(i).expect("bound column").clone()).collect();
            resident.push(PredicateBlock::from_columns(old.row_count(),columns,cache_limit()).map_err(QueryError::from)?);
        }
    }
    for b in appended{
        dirty.insert(base+resident.len());resident.push(b);
    }
    let mut table=Table::with_base(width,disk,resident)?;
    table.inherit_index_cache(&entry.table);
    if table.logical_rows()!=count{return Err(error("UPSERT row count mismatch"));}
    super::validate_statement_keys(&table,&[],&entry.types,&entry.keys,Some(&dirty),defer)?;
    entry.table=table;entry.rows=count;entry.dictionary=dictionary;
    Ok(output.finish(affected))
}
