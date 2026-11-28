//! Native DO NOTHING for exact immediate key conflicts. The existing
//! unique validator remains the final authority for non-arbiter keys.
use super::{cache_limit,error,key_lanes,DatabaseError,Entry};
use crate::predicate::PredicateBlock;
use crate::query::QueryError;
use crate::sql::ConflictAction;
use std::collections::BTreeSet;

const MAX_CELLS:usize=8_388_608;
const MAX_WORK:usize=64*1024*1024;
type Row=Vec<Option<i64>>;
type Tuple=Vec<i64>;
fn charge(work:&mut usize,n:usize)->Result<(),DatabaseError>{
    *work=work.checked_sub(n).ok_or_else(||error("conflict verification work limit"))?;Ok(())
}
pub(super) fn targets(entry:&Entry,action:&ConflictAction)->Result<Vec<Vec<usize>>,DatabaseError>{
    let ConflictAction::Ignore(names)=action else{return Ok(Vec::new());};
    if entry.keys.is_empty(){return Err(error("ON CONFLICT requires a UNIQUE or PRIMARY KEY"));}
    if let Some(names)=names{
        let mut cols=names.iter().map(|n|entry.names.iter().position(|c|c==n)
            .ok_or_else(||error("unknown conflict target column"))).collect::<Result<Vec<_>,_>>()?;
        cols.sort_unstable();
        if cols.windows(2).any(|p|p[0]==p[1]){return Err(error("duplicate conflict target column"));}
        let key=entry.keys.iter().find(|k|{
            let mut ks=k.columns.clone();ks.sort_unstable();ks==cols
        }).ok_or_else(||error("conflict target is not a unique key"))?;
        Ok(vec![key_lanes(&entry.types,key)])
    }else{
        Ok(entry.keys.iter().map(|k|key_lanes(&entry.types,k)).collect())
    }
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
fn old_hits(entry:&Entry,lanes:&[usize],candidates:&BTreeSet<Tuple>,work:&mut usize)
    ->Result<BTreeSet<Tuple>,DatabaseError>
{
    let mut hits=BTreeSet::new();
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
            if lanes.len()==1&&candidates.len()<=rows{
                let s=summary[lanes[0]];
                if let Some(step)=s.stride.filter(|&s|s!=0&&!summary[lanes[0]].has_null){
                    let (lo,hi)=s.range.expect("nonempty range");
                    charge(work,candidates.len())?;
                    for k in candidates{
                        if k[0]>=lo&&k[0]<=hi&&(k[0] as i128-lo as i128).rem_euclid(step as i128)==0{
                            hits.insert(k.clone());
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
                    if hits.contains(k){continue;}
                    let delta=k[i] as i128-base as i128;let step=step as i128;
                    if delta%step!=0{continue;}
                    let Ok(row)=usize::try_from(delta/step)else{continue;};
                    if row<block.row_count()&&columns.iter().zip(k).all(|(c,&v)|c.get(row)==Some(v)){hits.insert(k.clone());}
                }
                continue;
            }
        }
        charge(work,block.row_count().saturating_mul(lanes.len()))?;
        for row in 0..block.row_count(){
            if let Some(k)=columns.iter().map(|c|c.get(row)).collect::<Option<Tuple>>(){
                if candidates.contains(&k){hits.insert(k);}
            }
        }
    }
    Ok(hits)
}
pub(super) fn retain_new(entry:&Entry,arbiters:&[Vec<usize>],rows:Vec<Row>)->Result<Vec<Row>,DatabaseError>{
    let mut work=MAX_WORK;
    let mut cells=0usize;
    let mut seen=Vec::new();
    for lanes in arbiters{
        charge(&mut work,rows.len().saturating_mul(lanes.len()))?;
        let mut candidates=BTreeSet::new();
        for row in &rows{
            if let Some(k)=tuple(row,lanes){
                if candidates.insert(k){
                    cells=cells.checked_add(lanes.len()).ok_or_else(||error("conflict cell overflow"))?;
                    if cells>MAX_CELLS{return Err(error("conflict candidate cell limit"));}
                }
            }
        }
        seen.push(old_hits(entry,lanes,&candidates,&mut work)?);
    }
    let mut out=Vec::new();
    for row in rows{
        let keys=arbiters.iter().map(|lanes|tuple(&row,lanes)).collect::<Vec<_>>();
        if keys.iter().zip(&seen).any(|(k,s)|k.as_ref().is_some_and(|k|s.contains(k))){continue;}
        // Only accepted rows can create conflicts for subsequent rows.
        for (k,s) in keys.into_iter().zip(&mut seen){if let Some(k)=k{s.insert(k);}}
        out.push(row);
    }
    Ok(out)
}
