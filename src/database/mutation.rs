//! Exact three-valued WHERE masks for copy-on-write SQL mutations.
//! Unchanged disk pages retain their physical references; replacements
//! are staged completely before the catalog is modified.
use super::{cache_limit,error,Database,DatabaseError,ResultSet};
use crate::predicate::{Atom,Column,FilterProgram,Predicate,PredicateBlock,TruthMask};
use crate::query::{QueryError,Table};
use crate::sql::{Condition,Name,Input};
use crate::text::Dictionary;
use crate::wide;
use std::collections::BTreeMap;

fn bind(name:&Name,table:&str,columns:&[String])->Result<usize,DatabaseError>{
    if name.qualifier.as_ref().is_some_and(|q|q!=crate::sql::object_leaf(table)){
        return Err(error("unknown mutation qualifier"));
    }
    columns.iter().position(|c|c==&name.column)
        .ok_or_else(||error(format!("unknown column {}",name.column)))
}
pub(super) fn predicate(c:&Condition,table:&str,columns:&[String],types:&[super::LogicalType],dictionary:&Dictionary)->Result<Predicate,DatabaseError>{
    Ok(match c {
        Condition::SubqueryExists(_)|Condition::SubqueryCompare(..)|Condition::ColumnCompare(..)|Condition::Constant(_)=>return Err(error("subquery in mutation filter not yet supported")),
        Condition::RealCompare(n,op,value)=>{let col=bind(n,table,columns)?;
            crate::numeric::predicate(types[col],wide::start(types,col),*op,value).map_err(DatabaseError::Sql)?},
        Condition::TextCompare(n,op,value)=>{let col=bind(n,table,columns)?;
            if types[col].decimal_element().is_some(){let bytes=crate::list::decimal_encode_for(types[col],value).map_err(DatabaseError::Sql)?;return Ok(dictionary.compare_blob(wide::start(types,col),*op,&bytes));}
            if types[col].float_element().is_some(){let bytes=crate::list::float_encode_for(types[col],value).map_err(DatabaseError::Sql)?;return Ok(dictionary.compare_blob(wide::start(types,col),*op,&bytes));}
            if types[col].is_bool_sequence(){let bytes=crate::list::bool_encode_for(types[col],value).map_err(DatabaseError::Sql)?;return Ok(dictionary.compare_blob(wide::start(types,col),*op,&bytes));}
            if types[col].is_text_sequence(){let bytes=crate::list::text_encode_for(types[col],value).map_err(DatabaseError::Sql)?;return Ok(dictionary.compare_blob(wide::start(types,col),*op,&bytes));}
            if types[col].is_bigint_sequence(){let bytes=crate::list::encode(&crate::list::parse(value).map_err(DatabaseError::Sql)?);return Ok(dictionary.compare_blob(wide::start(types,col),*op,&bytes));}
            if types[col]==super::LogicalType::BitString{let bits=crate::bitstring::BitString::parse(value).map_err(DatabaseError::Sql)?;return Ok(dictionary.compare_bitstring(wide::start(types,col),*op,bits.as_bytes()));}
            if types[col]==super::LogicalType::Blob{let bytes=crate::blob::parse(value).map_err(DatabaseError::Sql)?;return Ok(dictionary.compare_blob(wide::start(types,col),*op,&bytes));}
            if types[col]==super::LogicalType::Uuid{return crate::uuid::predicate(types,col,*op,value).map_err(DatabaseError::Sql);}
            if types[col]==super::LogicalType::Interval{return Err(error("INTERVAL comparison normalization not yet supported"));}
            if types[col].is_temporal(){return crate::temporal::temporal_predicate(types[col],wide::start(types,col),*op,value).map_err(DatabaseError::Sql);}
            if types[col].is_float()||types[col].is_decimal(){return crate::numeric::predicate(types[col],wide::start(types,col),*op,value).map_err(DatabaseError::Sql);}
            if types[col]!=super::LogicalType::Varchar{return Err(error("string comparison requires VARCHAR"));}
            dictionary.compare(wide::start(types,col),*op,value)},
        Condition::Pattern(spec)=>{let col=bind(&spec.column,table,columns)?;
            if types[col]!=super::LogicalType::Varchar{return Err(error("pattern requires VARCHAR"));}
            dictionary.pattern_predicate(wide::start(types,col),spec).map_err(DatabaseError::Sql)?},
        Condition::Regex(spec)=>{let col=bind(&spec.column,table,columns)?;
            if types[col]!=super::LogicalType::Varchar{return Err(error("regex requires VARCHAR"));}
            dictionary.regex_predicate(wide::start(types,col),spec).map_err(DatabaseError::Sql)?},
        Condition::Compare(n,op,value)=>{
            let col=bind(n,table,columns)?;
            if let Some(v)=value{
                if types[col].is_decimal(){return crate::numeric::predicate(types[col],wide::start(types,col),*op,&v.to_string()).map_err(DatabaseError::Sql);}
            }
            if matches!(types[col],super::LogicalType::Varchar|super::LogicalType::Date|super::LogicalType::Time|super::LogicalType::Timestamp|super::LogicalType::Interval|super::LogicalType::TimestampS|super::LogicalType::TimestampMs|super::LogicalType::TimestampNs|super::LogicalType::TimestampTz|super::LogicalType::TimeTz|super::LogicalType::Uuid|super::LogicalType::Blob|super::LogicalType::BitString|super::LogicalType::Map(..)|super::LogicalType::Nested(_)|super::LogicalType::BigIntList|super::LogicalType::BigIntArray(_)|super::LogicalType::UBigIntList|super::LogicalType::UBigIntArray(_)|super::LogicalType::TextList|super::LogicalType::TextArray(_)|super::LogicalType::BoolList|super::LogicalType::BoolArray(_)|super::LogicalType::FloatList|super::LogicalType::FloatArray(_)|super::LogicalType::DoubleList|super::LogicalType::DoubleArray(_)|super::LogicalType::DecimalList(_)|super::LogicalType::DecimalArray(_,_)) && value.is_some(){return Err(error("numeric comparison with VARCHAR not supported"));}
            wide::comparison(types,col,*op,*value)
        },
        Condition::Truth(n)=>{let col=bind(n,table,columns)?;
            if matches!(types[col],super::LogicalType::Varchar|super::LogicalType::Date|super::LogicalType::Time|super::LogicalType::Timestamp|super::LogicalType::Interval|super::LogicalType::TimestampS|super::LogicalType::TimestampMs|super::LogicalType::TimestampNs|super::LogicalType::TimestampTz|super::LogicalType::TimeTz|super::LogicalType::Uuid|super::LogicalType::Blob|super::LogicalType::BitString|super::LogicalType::Map(..)|super::LogicalType::Nested(_)|super::LogicalType::BigIntList|super::LogicalType::BigIntArray(_)|super::LogicalType::UBigIntList|super::LogicalType::UBigIntArray(_)|super::LogicalType::TextList|super::LogicalType::TextArray(_)|super::LogicalType::BoolList|super::LogicalType::BoolArray(_)|super::LogicalType::FloatList|super::LogicalType::FloatArray(_)|super::LogicalType::DoubleList|super::LogicalType::DoubleArray(_)|super::LogicalType::DecimalList(_)|super::LogicalType::DecimalArray(_,_)){return Err(error("VARCHAR or DATE cannot be used as BOOLEAN"));}
            wide::comparison(types,col,crate::predicate::Compare::Ne,Some(wide::Integer::Signed(0)))},
        Condition::IsNull(n)=>wide::is_null(types,bind(n,table,columns)?),
        Condition::Not(a)=>Predicate::Not(Box::new(predicate(a,table,columns,types,dictionary)?)),
        Condition::And(a,b)=>Predicate::And(Box::new(predicate(a,table,columns,types,dictionary)?),
            Box::new(predicate(b,table,columns,types,dictionary)?)),
        Condition::Or(a,b)=>Predicate::Or(Box::new(predicate(a,table,columns,types,dictionary)?),
            Box::new(predicate(b,table,columns,types,dictionary)?)),
    })
}
fn clone_block(b:&PredicateBlock)->Result<PredicateBlock,QueryError>{
    let columns=(0..b.column_count()).map(|i|b.column(i).expect("bound column").clone()).collect();
    Ok(PredicateBlock::from_columns(b.row_count(),columns,cache_limit())?)
}
fn selected(mask:Option<&TruthMask>,i:usize)->bool{
    mask.map_or(true,|m|m.true_words()[i/64]&(1u64<<(i%64))!=0)
}

/// Trace is expressed in the input table's logical physical row order.
/// The output permutation follows retained disk pages, then resident
/// blocks, exactly as Table::with_base publishes them.
#[derive(Default)]
pub(super) struct MutationTrace{
    pub(super) selected:Vec<usize>,
    pub(super) order:Vec<usize>,
}
impl Database {
    pub(super) fn mutate(&mut self,table:&str,assignments:Option<Vec<(String,Option<Input>)>>,
        condition:Option<&Condition>,returning:Option<Vec<crate::sql::ReturnItem>>)->Result<ResultSet,DatabaseError>
    {
        self.mutate_inner(table,assignments,condition,returning,None,None)
    }
    pub(super) fn mutate_tracked(&mut self,table:&str,assignments:Option<Vec<(String,Option<Input>)>>,
        condition:Option<&Condition>,returning:Option<Vec<crate::sql::ReturnItem>>,
        positions:Option<&[usize]>)->Result<(ResultSet,MutationTrace),DatabaseError>
    {
        let rows=self.catalog.get(table).ok_or_else(||error("unknown table"))?.rows;
        if positions.is_some_and(|p|condition.is_some()||
            p.windows(2).any(|w|w[0]>=w[1])||p.last().is_some_and(|n|*n>=rows)){
            return Err(error("invalid explicit mutation row positions"));
        }
        let mut trace=MutationTrace::default();
        let result=self.mutate_inner(table,assignments,condition,returning,positions,Some(&mut trace))?;
        Ok((result,trace))
    }
    fn mutate_inner(&mut self,table:&str,assignments:Option<Vec<(String,Option<Input>)>>,
        condition:Option<&Condition>,returning:Option<Vec<crate::sql::ReturnItem>>,
        positions:Option<&[usize]>,mut trace:Option<&mut MutationTrace>)->Result<ResultSet,DatabaseError>
    {
        let defer=self.in_transaction();
        let entry=self.catalog.get_mut(table).ok_or_else(||error("unknown table"))?;
        let mut output=super::returning::Output::bind(entry,table,returning,self.limits.max_result_rows)?;
        let width=entry.table.column_count();
        let mut dictionary=entry.dictionary.clone();
        let mut updates=BTreeMap::<usize,Option<i64>>::new();
        let deleting=assignments.is_none();let mut violates_not_null=false;
        let mut changed_columns=std::collections::BTreeSet::new();
        if let Some(assignments)=assignments {
            for (name,value) in assignments {
                changed_columns.insert(name.clone());
                let col=entry.names.iter().position(|c|c==&name)
                    .ok_or_else(||error(format!("unknown column {name}")))?;
                let values=dictionary.encode(entry.types[col],value).map_err(DatabaseError::Sql)?;
                let start=wide::start(&entry.types,col);
                violates_not_null|=entry.not_null[col]&&values.iter().any(Option::is_none);
                for (i,value) in values.into_iter().enumerate(){
                    if updates.insert(start+i,value).is_some(){return Err(error("duplicate UPDATE column"));}
                }
            }
            if updates.is_empty(){return Err(error("empty UPDATE"));}
        }
        let filter=condition.map(|c|predicate(c,table,&entry.names,&entry.types,&entry.dictionary)).transpose()?;
        let program=filter.as_ref().map(|p|FilterProgram::compile(width,p))
            .transpose().map_err(QueryError::from)?;
        let checks=if deleting{Vec::new()}else{super::compile_checks(&entry.checks,&entry.names,
            &entry.types,&dictionary,Some(&changed_columns))?};
        let disk_count=entry.table.disk_count();
        let mut kept=Vec::new();
        let mut ranges=vec![None::<(i64,i64)>;width];
        let mut resident=Vec::new();let mut dirty_resident=Vec::new();
        let mut affected=0usize;
        let mut changed=false;
        let mut scratch=Vec::new();
        let mut offset=0usize;
        let mut trace_disk=Vec::new();let mut trace_resident=Vec::new();
        for id in 0..entry.table.block_count() {
            if let (Some(p),Some((summary,rows)))=(program.as_ref(),
                entry.table.disk_blocks().and_then(|b|b.summary(id).zip(b.page_rows(id)))){
                if !p.may_match(summary,rows,&mut scratch){
                    let end=offset.checked_add(rows).ok_or(QueryError::Overflow)?;
                    if trace.is_some(){trace_disk.extend(offset..end);}
                    offset=end;
                    kept.push(id);
                    for (dst,s) in ranges.iter_mut().zip(summary){
                        if let Some((lo,hi))=s.range{
                            *dst=Some(dst.map_or((lo,hi),|(a,b)|(a.min(lo),b.max(hi))));
                        }
                    }
                    continue;
                }
            }
            // Do not mutate source blocks or caches during staging.
            let source=entry.table.block_at(id)?;
            let mut block=clone_block(&source)?;
            let n=block.row_count();
            let start=offset;offset=offset.checked_add(n).ok_or(QueryError::Overflow)?;
            let mask=program.as_ref().map(|p|p.evaluate(&mut block))
                .transpose().map_err(QueryError::from)?;
            let is_selected=|i:usize|positions.map_or_else(
                ||selected(mask.as_deref(),i),|p|p.binary_search(&(start+i)).is_ok());
            let hits=positions.map_or_else(||mask.as_ref().map_or(n,|m|m.true_count()),
                |p|p.partition_point(|&x|x<offset)-p.partition_point(|&x|x<start));
            if let Some(t)=trace.as_deref_mut(){
                if hits!=0{t.selected.extend((0..n).filter(|&i|is_selected(i)).map(|i|start+i));}
            }
            if hits!=0&&violates_not_null{return Err(error("NOT NULL constraint violation"));}
            affected=affected.checked_add(hits).ok_or(QueryError::Overflow)?;
            // The mask is already available. Return old deleted fields
            // or final updated fields, including matched no-op updates.
            if output.active()&&hits!=0{
                output.reserve_rows(hits)?;
                for row in 0..n{
                    if is_selected(row){
                        output.push(&dictionary,|i|updates.get(&i).copied()
                            .unwrap_or_else(||block.column(i).expect("bound column").get(row)))?;
                    }
                }
            }
            // SQL counts matched rows, but identical literal assignments
            // do not require a replacement page.
            let alters=hits!=0 && (deleting || updates.iter().any(|(&c,&value)|{
                let col=block.column(c).expect("bound column");
                (0..n).any(|i|is_selected(i)&&col.get(i)!=value)
            }));
            if !alters {
                if trace.is_some(){
                    if id<disk_count{trace_disk.extend(start..offset);}
                    else{trace_resident.extend(start..offset);}
                }
                if id<disk_count {
                    kept.push(id);
                    for (c,range) in ranges.iter_mut().enumerate(){
                        if let Some((lo,hi))=block.column(c).expect("bound column").range(){
                            *range=Some(range.map_or((lo,hi),|(a,b)|(a.min(lo),b.max(hi))));
                        }
                    }
                }else{resident.push(block);}
                continue;
            }
            changed=true;
            if deleting {
                if hits==n {continue;}
                // Complement only TRUE; both FALSE and UNKNOWN survive.
                let keep:Vec<usize>=(0..n).filter(|&i|!is_selected(i)).collect();
                if trace.is_some(){trace_resident.extend(keep.iter().map(|&i|start+i));}
                let columns=(0..width).map(|i|block.column(i).expect("bound column").take(&keep))
                    .collect::<Result<Vec<_>,_>>().map_err(QueryError::from)?;
                resident.push(PredicateBlock::from_columns(keep.len(),columns,cache_limit())
                    .map_err(QueryError::from)?);
            }else{
                if trace.is_some(){trace_resident.extend(start..offset);}
                let mut columns=Vec::with_capacity(width);
                for i in 0..width {
                    let source=block.column(i).expect("bound column");
                    let column=match updates.get(&i){
                        None=>source.clone(),
                        Some(&value) if hits==n=>Column::constant(value,n),
                        Some(&value)=>crate::representation::choose((0..n).map(|r|
                            if is_selected(r){value}else{source.get(r)}).collect()),
                    };
                    columns.push(column);
                }
                let mut replacement=PredicateBlock::from_columns(n,columns,cache_limit())
                    .map_err(QueryError::from)?;
                // Old blocks were valid. Only changed blocks and
                // predicates observing the assigned columns need a test.
                super::validate_check_block(&checks,&mut replacement)?;
                dirty_resident.push(resident.len());resident.push(replacement);
            }
        }
        if changed {
            // Disk pages that remain unchanged are still a disk-backed
            // prefix; changed pages become resident copy-on-write blocks.
            // SQL has no ordering guarantee without ORDER BY (unsupported).
            let disk=entry.table.disk_blocks().map(|b|b.subset(&kept,ranges)).transpose()?;
            let mut next=Table::with_base(width,disk,resident)?;
            next.inherit_index_cache(&entry.table);
            let rows=if deleting{entry.rows.checked_sub(affected).ok_or(QueryError::Overflow)?}
                else{entry.rows};
            if next.logical_rows()!=rows{return Err(error("mutation row count mismatch"));}
            if !deleting{
                let keys:Vec<_>=entry.keys.iter().filter(|k|k.columns.iter()
                    .any(|&i|changed_columns.contains(&entry.names[i]))).cloned().collect();
                if !keys.is_empty(){
                    let base=next.disk_count();
                    let dirty=dirty_resident.into_iter().map(|i|base+i).collect();
                    super::validate_statement_keys(&next,&[],&entry.types,&keys,Some(&dirty),defer)?;
                }
            }
            entry.table=next;entry.rows=rows;entry.dictionary=dictionary;
        }
        if let Some(t)=trace{
            trace_disk.extend(trace_resident);
            if trace_disk.len()!=entry.rows||t.selected.len()!=affected{
                return Err(error("mutation row trace mismatch"));
            }
            t.order=trace_disk;
        }
        Ok(output.finish(affected))
    }
}
