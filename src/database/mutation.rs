//! Exact three-valued WHERE masks for copy-on-write SQL mutations.
//! Unchanged disk pages retain their physical references; replacements
//! are staged completely before the catalog is modified.
use super::{cache_limit,error,Database,DatabaseError,ResultSet};
use crate::predicate::{Atom,Column,FilterProgram,Predicate,PredicateBlock,TruthMask};
use crate::query::{QueryError,Table};
use crate::sql::{Condition,Name};
use std::collections::BTreeMap;

fn bind(name:&Name,table:&str,columns:&[String])->Result<usize,DatabaseError>{
    if name.qualifier.as_ref().is_some_and(|q|q!=table){
        return Err(error("unknown mutation qualifier"));
    }
    columns.iter().position(|c|c==&name.column)
        .ok_or_else(||error(format!("unknown column {}",name.column)))
}
fn predicate(c:&Condition,table:&str,columns:&[String])->Result<Predicate,DatabaseError>{
    Ok(match c {
        Condition::Compare(n,op,value)=>Predicate::Atom(Atom::Compare{
            column:bind(n,table,columns)?,op:*op,value:*value}),
        Condition::IsNull(n)=>Predicate::Atom(Atom::IsNull{column:bind(n,table,columns)?}),
        Condition::Not(a)=>Predicate::Not(Box::new(predicate(a,table,columns)?)),
        Condition::And(a,b)=>Predicate::And(Box::new(predicate(a,table,columns)?),
            Box::new(predicate(b,table,columns)?)),
        Condition::Or(a,b)=>Predicate::Or(Box::new(predicate(a,table,columns)?),
            Box::new(predicate(b,table,columns)?)),
    })
}
fn clone_block(b:&PredicateBlock)->Result<PredicateBlock,QueryError>{
    let columns=(0..b.column_count()).map(|i|b.column(i).expect("bound column").clone()).collect();
    Ok(PredicateBlock::from_columns(b.row_count(),columns,cache_limit())?)
}
fn selected(mask:Option<&TruthMask>,i:usize)->bool{
    mask.map_or(true,|m|m.true_words()[i/64]&(1u64<<(i%64))!=0)
}
fn compressed(values:Vec<Option<i64>>)->Column{
    if values.len()>1 {
        if let (Some(a),Some(b))=(values[0],values[1]){
            if let Some(step)=b.checked_sub(a){
                if values.iter().enumerate().all(|(i,&v)|
                    i64::try_from(a as i128+(step as i128)*(i as i128)).ok()==v && v.is_some()){
                    if let Ok(c)=Column::affine(a,step,values.len()){return c;}
                }
            }
        }
    }
    Column::from_nullable(values)
}

impl Database {
    pub(super) fn mutate(&mut self,table:&str,assignments:Option<Vec<(String,Option<i64>)>>,
        condition:Option<&Condition>)->Result<ResultSet,DatabaseError>
    {
        let entry=self.catalog.get_mut(table).ok_or_else(||error("unknown table"))?;
        let width=entry.names.len();
        let mut updates=BTreeMap::<usize,Option<i64>>::new();
        let deleting=assignments.is_none();
        if let Some(assignments)=assignments {
            for (name,value) in assignments {
                let col=entry.names.iter().position(|c|c==&name)
                    .ok_or_else(||error(format!("unknown column {name}")))?;
                if updates.insert(col,value).is_some(){return Err(error("duplicate UPDATE column"));}
            }
            if updates.is_empty(){return Err(error("empty UPDATE"));}
        }
        let filter=condition.map(|c|predicate(c,table,&entry.names)).transpose()?;
        let program=filter.as_ref().map(|p|FilterProgram::compile(width,p))
            .transpose().map_err(QueryError::from)?;
        let disk_count=entry.table.disk_count();
        let mut kept=Vec::new();
        let mut ranges=vec![None::<(i64,i64)>;width];
        let mut resident=Vec::new();
        let mut affected=0usize;
        let mut changed=false;
        let mut scratch=Vec::new();
        for id in 0..entry.table.block_count() {
            if let (Some(p),Some((summary,rows)))=(program.as_ref(),
                entry.table.disk_blocks().and_then(|b|b.summary(id).zip(b.page_rows(id)))){
                if !p.may_match(summary,rows,&mut scratch){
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
            let mut block=clone_block(&entry.table.block_at(id)?)?;
            let n=block.row_count();
            let mask=program.as_ref().map(|p|p.evaluate(&mut block))
                .transpose().map_err(QueryError::from)?;
            let hits=mask.as_ref().map_or(n,|m|m.true_count());
            affected=affected.checked_add(hits).ok_or(QueryError::Overflow)?;
            // SQL counts matched rows, but identical literal assignments
            // do not require a replacement page.
            let alters=hits!=0 && (deleting || updates.iter().any(|(&c,&value)|{
                let col=block.column(c).expect("bound column");
                (0..n).any(|i|selected(mask.as_deref(),i)&&col.get(i)!=value)
            }));
            if !alters {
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
                let keep:Vec<usize>=(0..n).filter(|&i|!selected(mask.as_deref(),i)).collect();
                let columns=(0..width).map(|i|block.column(i).expect("bound column").take(&keep))
                    .collect::<Result<Vec<_>,_>>().map_err(QueryError::from)?;
                resident.push(PredicateBlock::from_columns(keep.len(),columns,cache_limit())
                    .map_err(QueryError::from)?);
            }else{
                let mut columns=Vec::with_capacity(width);
                for i in 0..width {
                    let source=block.column(i).expect("bound column");
                    let column=match updates.get(&i){
                        None=>source.clone(),
                        Some(&value) if hits==n=>Column::constant(value,n),
                        Some(&value)=>compressed((0..n).map(|r|
                            if selected(mask.as_deref(),r){value}else{source.get(r)}).collect()),
                    };
                    columns.push(column);
                }
                resident.push(PredicateBlock::from_columns(n,columns,cache_limit())
                    .map_err(QueryError::from)?);
            }
        }
        if changed {
            // Disk pages that remain unchanged are still a disk-backed
            // prefix; changed pages become resident copy-on-write blocks.
            // SQL has no ordering guarantee without ORDER BY (unsupported).
            let disk=entry.table.disk_blocks().map(|b|b.subset(&kept,ranges)).transpose()?;
            let next=Table::with_base(width,disk,resident)?;
            let rows=if deleting{entry.rows.checked_sub(affected).ok_or(QueryError::Overflow)?}
                else{entry.rows};
            if next.logical_rows()!=rows{return Err(error("mutation row count mismatch"));}
            entry.table=next;entry.rows=rows;
        }
        Ok(ResultSet::Affected(affected))
    }
}
