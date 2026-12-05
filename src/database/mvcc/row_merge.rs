//! Merge a transaction's final row write set into the current table.
//! No predicate, SELECT, upsert arbitration or volatile expression is
//! evaluated twice. Physical dictionary coordinates are translated
//! into the committed dictionary before validating the combined table.
use super::{copy_entry,Changes,RowIndex,RowStamp};
use super::super::{cache_limit,error,Entry,DatabaseError,LogicalType};
use crate::predicate::{PredicateBlock,FilterProgram};
use crate::query::{Table,QueryError};
use crate::text::Dictionary;
use std::collections::{BTreeMap,BTreeSet};
use std::sync::Arc;
type Row=Vec<Option<i64>>;

fn block_rows(table:&Table,id:usize)->Result<usize,DatabaseError>{
    let disk=table.disk_count();
    if id<disk{
        table.disk_blocks().and_then(|d|d.page_rows(id))
            .ok_or_else(||error("missing MVCC disk row count"))
    }else{
        table.blocks.get(id-disk).map(PredicateBlock::row_count)
            .ok_or_else(||error("missing MVCC resident block"))
    }
}
fn copy_block(b:&PredicateBlock)->Result<PredicateBlock,DatabaseError>{
    let columns=(0..b.column_count()).map(|i|b.column(i).expect("bound column").clone()).collect();
    Ok(PredicateBlock::from_columns(b.row_count(),columns,cache_limit()).map_err(QueryError::from)?)
}
pub(in crate::database) fn translate_row(block:&PredicateBlock,row:usize,types:&[LogicalType],
    source:&Dictionary,target:&mut Dictionary)->Result<Row,DatabaseError>{
    let mut result=Vec::with_capacity(block.column_count());
    let mut lane=0usize;
    for &ty in types{
        let get=|i:usize|block.column(i).expect("bound physical lane").get(row);
        let value=get(lane);
        if ty==LogicalType::Varchar{
            result.push(match value{
                Some(code)=>Some(target.intern(source.get(code)
                    .ok_or_else(||error("invalid MVCC text coordinate"))?.as_ref())
                    .map_err(DatabaseError::Sql)?),None=>None,
            });
        }else if ty.is_sequence()||ty.is_nested()||ty.is_map()||
            matches!(ty,LogicalType::Blob|LogicalType::BitString){
            result.push(match value{
                Some(code)=>Some(target.intern_blob(source.get_blob(code)
                    .ok_or_else(||error("invalid MVCC binary coordinate"))?.as_ref())
                    .map_err(DatabaseError::Sql)?),None=>None,
            });
        }else{
            result.push(value);
            if ty.is_wide(){result.push(get(lane+1));}
        }
        lane+=if ty.is_wide(){2}else{1};
    }
    if lane!=block.column_count(){return Err(error("MVCC physical width mismatch"));}
    Ok(result)
}
fn extract(entry:&Entry,positions:&BTreeSet<usize>,dict:&mut Dictionary)
    ->Result<BTreeMap<usize,Row>,DatabaseError>{
    let mut values=BTreeMap::new();let mut offset=0usize;
    for id in 0..entry.table.block_count(){
        let end=offset.checked_add(block_rows(&entry.table,id)?).ok_or(QueryError::Overflow)?;
        let mut selected=positions.range(offset..end).peekable();
        if selected.peek().is_some(){
            let block=entry.table.block_at(id)?;
            for &pos in selected{
                values.insert(pos,translate_row(&block,pos-offset,&entry.types,&entry.dictionary,dict)?);
            }
        }
        offset=end;
    }
    if values.len()!=positions.len(){return Err(error("missing MVCC row value"));}
    Ok(values)
}
pub(in crate::database) // Preserve native immutable physical buffers across concurrent appends.
// Dictionary coordinates are the only lanes that must be translated into
// the merged catalog. A contiguous selection retains its flat backing.
fn inserted_blocks(local:&Entry,inserted:&[(usize,RowStamp)],dict:&mut Dictionary)
    ->Result<Vec<(PredicateBlock,Vec<RowStamp>)>,DatabaseError>{
    let mut out=Vec::new();let mut offset=0usize;let mut cursor=0usize;
    for id in 0..local.table.block_count(){
        if cursor==inserted.len(){break;}
        let n=block_rows(&local.table,id)?;
        let end=offset.checked_add(n).ok_or(QueryError::Overflow)?;
        let first=cursor;
        while cursor<inserted.len()&&inserted[cursor].0<end{cursor+=1;}
        if cursor==first{offset=end;continue;}
        let group=&inserted[first..cursor];
        let selected=group.iter().map(|(pos,_)|pos.checked_sub(offset).ok_or(QueryError::InvalidBindings))
            .collect::<Result<Vec<_>,_>>()?;
        let source=local.table.block_at(id)?;
        let full=selected.len()==n&&selected.iter().copied().eq(0..n);
        let mut columns=Vec::with_capacity(source.column_count());
        let mut lane=0usize;
        for &ty in &local.types{
            let width=if ty.is_wide(){2}else{1};
            let text=ty==LogicalType::Varchar;
            let binary=ty.is_sequence()||ty.is_nested()||ty.is_map()||matches!(ty,LogicalType::Blob|LogicalType::BitString);
            for j in 0..width{
                let c=source.column(lane+j).ok_or(QueryError::InvalidBindings)?;
                if text||binary{
                    let mut mapping=BTreeMap::<i64,i64>::new();
                    let mut values=Vec::with_capacity(selected.len());
                    let mut unchanged=true;
                    for &row in &selected{
                        let Some(code)=c.get(row)else{values.push(None);continue;};
                        let target=if let Some(&v)=mapping.get(&code){v}else{
                            let v=if text{
                                dict.intern(local.dictionary.get(code).ok_or_else(||error("invalid MVCC text coordinate"))?.as_ref())
                            }else{
                                dict.intern_blob(local.dictionary.get_blob(code).ok_or_else(||error("invalid MVCC binary coordinate"))?.as_ref())
                            }.map_err(DatabaseError::Sql)?;
                            mapping.insert(code,v);v
                        };
                        unchanged &= code==target;
                        values.push(Some(target));
                    }
                    if !unchanged{columns.push(crate::representation::choose(values));continue;}
                }
                columns.push(if full{c.clone()}else{c.take(&selected).map_err(QueryError::from)?});
            }
            lane+=width;
        }
        if lane!=source.column_count(){return Err(error("MVCC physical width mismatch"));}
        let block=PredicateBlock::from_columns(selected.len(),columns,cache_limit()).map_err(QueryError::from)?;
        out.push((block,group.iter().map(|(_,stamp)|*stamp).collect()));
        offset=end;
    }
    if cursor!=inserted.len(){return Err(error("missing MVCC inserted row"));}
    Ok(out)
}

pub(in crate::database) fn extend_ranges(table:&Table,id:usize,ranges:&mut [Option<(i64,i64)>])
    ->Result<(),DatabaseError>{
    if let Some(summary)=table.disk_blocks().and_then(|d|d.summary(id)){
        for (r,s) in ranges.iter_mut().zip(summary){
            if let Some((lo,hi))=s.range{*r=Some(r.map_or((lo,hi),|(a,b)|(a.min(lo),b.max(hi))));}
        }
    }else{
        let b=table.block_at(id)?;
        for (i,r) in ranges.iter_mut().enumerate(){
            if let Some((lo,hi))=b.column(i).expect("bound lane").range(){
                *r=Some(r.map_or((lo,hi),|(a,b)|(a.min(lo),b.max(hi))));
            }
        }
    }
    Ok(())
}
fn validate(block:&mut PredicateBlock,required:&[usize],checks:&[FilterProgram])
    ->Result<(),DatabaseError>{
    if required.iter().any(|&i|!block.column(i).is_some_and(super::super::all_valid)){
        return Err(error("NOT NULL constraint violation"));
    }
    super::super::validate_check_block(checks,block)
}
pub(super) fn merge(name:&str,current:&Entry,current_index:&RowIndex,
    local:&Entry,local_index:&RowIndex,change:&Changes,base:u64,next:u64,max_rows:usize)
    ->Result<(Entry,RowIndex),DatabaseError>{
    if current.names!=local.names||current.types!=local.types||
        current_index.len()!=current.rows||local_index.len()!=local.rows{
        return Err(error("MVCC merge schema or row index mismatch"));
    }
    let old=change.touched.difference(&change.created).copied().collect::<BTreeSet<_>>();
    let mut local_positions=BTreeMap::new();let mut inserted=Vec::new();
    for (pos,row) in local_index.iter().enumerate(){
        if old.contains(&row.id){local_positions.insert(row.id,pos);}
        if change.created.contains(&row.id){inserted.push((pos,RowStamp{id:row.id,version:next}));}
    }
    let mut edits=BTreeMap::<usize,Option<usize>>::new();
    for (pos,row) in current_index.iter().enumerate(){
        if old.contains(&row.id){
            if row.version>base{return Err(error(format!("transaction conflict: row in {name} changed")));}
            edits.insert(pos,local_positions.get(&row.id).copied());
        }
    }
    if edits.len()!=old.len(){return Err(error(format!("transaction conflict: row in {name} deleted or replaced")));}
    if edits.is_empty()&&inserted.is_empty(){return Ok((copy_entry(current)?,current_index.clone()));}
    let deleted=edits.values().filter(|v|v.is_none()).count();
    let count=current.rows.checked_sub(deleted).and_then(|n|n.checked_add(inserted.len()))
        .ok_or(QueryError::Overflow)?;
    if count>max_rows{return Err(error("table row limit"));}
    let needed=edits.values().filter_map(|&p|p).collect::<BTreeSet<_>>();
    let mut dictionary=current.dictionary.clone();
    let values=extract(local,&needed,&mut dictionary)?;
    let appended=inserted_blocks(local,&inserted,&mut dictionary)?;
    let width=current.table.column_count();
    let required=super::super::required_lanes(&current.types,&current.not_null);
    let checks=super::super::compile_checks(&current.checks,&current.names,&current.types,&dictionary,None)?;
    let disk_count=current.table.disk_count();
    let mut kept=Vec::new();let mut ranges=vec![None;width];let mut resident=Vec::new();
    let mut disk_index=Vec::new();let mut resident_index=Vec::new();
    let mut dirty_resident=Vec::new();let mut offset=0usize;
    for id in 0..current.table.block_count(){
        let n=block_rows(&current.table,id)?;
        let end=offset.checked_add(n).ok_or(QueryError::Overflow)?;
        let mut hits=edits.range(offset..end).peekable();
        if hits.peek().is_none(){
            if id<disk_count{
                kept.push(id);extend_ranges(&current.table,id,&mut ranges)?;
                disk_index.extend_from_slice(&current_index[offset..end]);
            }else{
                resident.push(copy_block(&*current.table.block_at(id)?)?);
                resident_index.extend_from_slice(&current_index[offset..end]);
            }
            offset=end;continue;
        }
        let block=current.table.block_at(id)?;
        let keep=(offset..end).filter(|p|edits.get(p)!=Some(&None)).collect::<Vec<_>>();
        if !keep.is_empty(){
            let take=keep.iter().map(|p|p-offset).collect::<Vec<_>>();
            let mut columns=Vec::with_capacity(width);
            for lane in 0..width{
                let source=block.column(lane).expect("bound physical lane");
                let replacement=|pos:usize|edits.get(&pos).and_then(|p|*p)
                    .map_or_else(||source.get(pos-offset),|p|values[&p][lane]);
                let unchanged=keep.iter().all(|&p|replacement(p)==source.get(p-offset));
                let column=if unchanged{
                    if keep.len()==n{source.clone()}else{source.take(&take).map_err(QueryError::from)?}
                }else{crate::representation::choose(keep.iter().map(|&p|replacement(p)).collect())};
                columns.push(column);
            }
            let mut replacement=PredicateBlock::from_columns(keep.len(),columns,cache_limit()).map_err(QueryError::from)?;
            validate(&mut replacement,&required,&checks)?;
            dirty_resident.push(resident.len());resident.push(replacement);
            for pos in keep{
                let mut stamp=current_index[pos];
                if edits.contains_key(&pos){stamp.version=next;}
                resident_index.push(stamp);
            }
        }
        offset=end;
    }
    for (mut block,stamps) in appended{
        validate(&mut block,&required,&checks)?;
        dirty_resident.push(resident.len());resident.push(block);
        resident_index.extend(stamps);
    }
    let disk=current.table.disk_blocks().map(|d|d.subset(&kept,ranges)).transpose()?;
    let mut table=Table::with_base(width,disk,resident)?;
    table.inherit_index_cache(&current.table);
    let dirty=dirty_resident.into_iter().map(|i|table.disk_count()+i).collect::<BTreeSet<_>>();
    super::super::validate_keys(&table,&[],&current.types,&current.keys,Some(&dirty))?;
    disk_index.extend(resident_index);
    if table.logical_rows()!=count||disk_index.len()!=count{return Err(error("MVCC merged row count mismatch"));}
    let entry=Entry{names:current.names.clone(),types:current.types.clone(),rows:count,
        dictionary,defaults:current.defaults.clone(),not_null:current.not_null.clone(),
        checks:current.checks.clone(),keys:current.keys.clone(),foreign:current.foreign.clone(),table};
    Ok((entry,Arc::new(disk_index)))
}
