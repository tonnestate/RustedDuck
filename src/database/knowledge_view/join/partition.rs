//! Complete equality-key partitioning for non-inner joins.
//! If two rows can satisfy all ordinary ON equalities, their key tuples
//! are identical and necessarily assigned to the same partition. Hash
//! collisions only co-locate additional keys; the native executor
//! still checks actual equality. Missing matches are therefore global.
use super::*;

pub(super) const PARTITIONS:usize=16;
pub(super) const MAX_INPUT_BYTES:usize=16*1024*1024;
type Row=Vec<Option<i64>>;
pub(super) struct Bucket{
    pub(super) rows:Vec<Row>,
    pub(super) pin:[u8;32],
}
fn feed(h:&mut Sha256,value:Option<i64>){
    match value{
        Some(n)=>{h.update([1]);h.update(n.to_le_bytes());}
        None=>h.update([0]),
    }
}
fn bucket(row:&Row,key:&[usize])->usize{
    let mut hash=Sha256::new();
    hash.update(b"RDJKEY01");
    for &lane in key{feed(&mut hash,row[lane]);}
    hash.finalize()[0] as usize%PARTITIONS
}
pub(super) fn partition(entry:&Entry,key:&[usize],columns:&BTreeSet<String>,side:usize)
    ->Result<Option<Vec<Bucket>>,DatabaseError>{
    let lanes=columns.iter().map(|name|entry.names.iter().position(|c|c==name))
        .collect::<Option<Vec<_>>>();
    let Some(lanes)=lanes else{return Ok(None);};
    if key.is_empty()||key.iter().any(|&i|i>=entry.names.len()){return Ok(None);}
    let mut rows:Vec<Vec<Row>>=(0..PARTITIONS).map(|_|Vec::new()).collect();
    let mut digests:Vec<Sha256>=(0..PARTITIONS).map(|i|{
        let mut h=Sha256::new();h.update(b"RDJPART1");
        h.update([side as u8,i as u8]);h.update((lanes.len() as u64).to_le_bytes());
        for &lane in &lanes{h.update((lane as u64).to_le_bytes());}
        h
    }).collect();
    let mut observed=0usize;
    for id in 0..entry.table.block_count(){
        let block=entry.table.block_at(id)?;
        if block.column_count()!=entry.names.len(){return Ok(None);}
        let n=block.row_count();
        observed=observed.checked_add(n).ok_or(QueryError::Overflow)?;
        if observed>entry.rows{return Ok(None);}
        for i in 0..n{
            let row=(0..entry.names.len()).map(|lane|block.column(lane).expect("bound column").get(i)).collect::<Row>();
            let j=bucket(&row,key);
            for &lane in &lanes{feed(&mut digests[j],row[lane]);}
            rows[j].push(row);
        }
    }
    if observed!=entry.rows{return Ok(None);}
    Ok(Some(rows.into_iter().zip(digests).map(|(rows,mut h)|{
        h.update((rows.len() as u64).to_le_bytes());
        Bucket{rows,pin:h.finalize().into()}
    }).collect()))
}
pub(super) fn entry_from_bucket(source:&Entry,bucket:&Bucket)->Result<Entry,DatabaseError>{
    let mut blocks=Vec::new();
    for chunk in bucket.rows.chunks(BLOCK_ROWS){
        let columns=(0..source.names.len()).map(|lane|{
            crate::predicate::Column::from_nullable(chunk.iter().map(|row|row[lane]).collect())
        }).collect();
        blocks.push(PredicateBlock::from_columns(chunk.len(),columns,cache_limit()).map_err(QueryError::from)?);
    }
    Ok(Entry{names:source.names.clone(),types:source.types.clone(),rows:bucket.rows.len(),
        dictionary:source.dictionary.clone(),defaults:source.defaults.clone(),
        not_null:source.not_null.clone(),checks:source.checks.clone(),keys:source.keys.clone(),
        foreign:source.foreign.clone(),table:Table::new(source.table.column_count(),blocks)?})
}
impl Database{
    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_partitioned_join(&self,sql:&str,names:[&str;2],entries:[&Entry;2],
        columns:&[BTreeSet<String>;2],key_lanes:&[Vec<usize>;2],s:&Select,partial:&Select,
        plan:PartialPlan,headings:Vec<String>,schema:Vec<String>,memo:&mut PairedResultMemo)
        ->Result<Option<(ResultSet,PairedResultStats)>,DatabaseError>{
        // Bound all retained row materialization before allocating it.
        // Include row headers, nullable values and a second representation
        // for the largest rebuilt input. This is a logical allocation cap.
        let mut input_bytes=0usize;let mut pin_bytes=0usize;
        for side in 0..2{
            let e=entries[side];
            let cost=e.names.len().saturating_mul(std::mem::size_of::<Option<i64>>())
                .saturating_add(32).saturating_mul(e.rows).saturating_mul(2);
            input_bytes=input_bytes.saturating_add(cost);
            pin_bytes=pin_bytes.saturating_add(e.rows.saturating_mul(
                columns[side].len().saturating_add(key_lanes[side].len())).saturating_mul(9));
        }
        if input_bytes>MAX_INPUT_BYTES||pin_bytes as u64>MAX_JOIN_PIN_BYTES||
            entries[0].rows.saturating_add(entries[1].rows)>MAX_JOIN_SCAN_ROWS{return Ok(None);}
        let Some(left)=partition(entries[0],&key_lanes[0],&columns[0],0)?else{return Ok(None);};
        let Some(right)=partition(entries[1],&key_lanes[1],&columns[1],1)?else{return Ok(None);};
        let old=memo.queries.get(sql).filter(|m|m.schema==schema&&m.headings==headings).cloned();
        let index=old.as_ref().map(|q|q.blocks.iter().map(|(p,b)|(*p,b)).collect::<BTreeMap<_,_>>());
        let mut stats=PairedResultStats{incremental:true,join_partitions:true,..PairedResultStats::default()};
        let mut retained=sql.len().saturating_add(256)
            .saturating_add(schema.iter().chain(&headings).map(|h|h.len().saturating_add(32)).sum::<usize>());
        let mut blocks=Vec::new();let mut all_rows=0usize;
        for (a,b) in left.iter().zip(&right){
            // Empty partition contributes no joined rows, including for
            // FULL/ANTI. Scalar empty aggregate identity is in the reducer.
            if a.rows.is_empty()&&b.rows.is_empty(){continue;}
            let pin=pair_pin(&a.pin,&b.pin);
            let block=if let Some(cached)=index.as_ref().and_then(|m|m.get(&pin)).copied(){
                stats.reused_blocks+=1;cached.clone()
            }else{
                let mut db=Database::new(self.limits);
                db.type_aliases=self.type_aliases.clone();
                db.catalog.insert(names[0].to_owned(),entry_from_bucket(entries[0],a)?);
                db.catalog.insert(names[1].to_owned(),entry_from_bucket(entries[1],b)?);
                let ResultSet::Rows{rows,..}=db.select(partial.clone())?else{return Ok(None);};
                if rows.len()>BLOCK_ROWS{return Ok(None);}
                let Some(bytes)=partial_bytes(&rows)else{return Ok(None);};
                stats.executed_blocks+=1;
                std::sync::Arc::new(PartialResult{rows,bytes})
            };
            retained=retained.saturating_add(block.bytes).saturating_add(64);
            all_rows=all_rows.saturating_add(block.rows.len());
            if retained>MAX_PARTIAL_BYTES||all_rows>self.limits.max_factor_rows.max(PARTITIONS){return Ok(None);}
            blocks.push((pin,block));
        }
        // Native ordered projection without an admitted Top-K budget
        // limits the entire materialized result, not only its final slice.
        if matches!(&plan,PartialPlan::Projection(_))&&all_rows>self.limits.max_result_rows&&
            !s.limit.and_then(|n|s.offset.checked_add(n)).is_some_and(|k|k>0&&k<=self.limits.max_factor_rows){
            return Ok(None);
        }
        let Some(result)=reduce_partials(plan,partial,s,&headings,&blocks,all_rows,self.limits,true)?
            else{return Ok(None);};
        if stats.executed_blocks!=0||old.as_ref().map_or(true,|m|m.blocks.len()!=blocks.len()||
            m.blocks.iter().zip(&blocks).any(|(a,b)|a.0!=b.0)){
            memo.install(sql,QueryPartials{schema,headings,blocks,bytes:retained});
        }
        Ok(Some((result,stats)))
    }
}
