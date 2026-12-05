//! Exact multiway contraction reuse. A universal equality class permits
//! complete key partitions; otherwise use bounded Cartesian block tuples.
//! Native SQL performs the actual local factor/hypergraph contraction.
use super::*;
use super::partition::{partition,entry_from_bucket,PARTITIONS,MAX_INPUT_BYTES};

fn root(parent:&[usize],mut i:usize)->usize{
    while parent[i]!=i{i=parent[i];}i
}
/// Each selected class must have a lane in every input. Transitive
/// equality, not matching column names, establishes the certificate.
fn universal_keys(arity:usize,edges:&[(ColumnRef,ColumnRef)])->Option<Vec<Vec<usize>>>{
    let mut ids=BTreeMap::new();
    for (a,b) in edges{
        for c in [a,b]{
            let next=ids.len();ids.entry((c.relation,c.column)).or_insert(next);
        }
    }
    let mut parents=(0..ids.len()).collect::<Vec<_>>();
    for (a,b) in edges{
        let x=root(&parents,ids[&(a.relation,a.column)]);
        let y=root(&parents,ids[&(b.relation,b.column)]);
        if x!=y{parents[x.max(y)]=x.min(y);}
    }
    let mut classes=BTreeMap::<usize,Vec<(usize,usize)>>::new();
    for (key,id) in ids{classes.entry(root(&parents,id)).or_default().push(key);}
    let mut result=vec![Vec::new();arity];
    for members in classes.values(){
        let mut lanes=vec![None;arity];
        for &(side,lane) in members{
            if side>=arity{return None;}
            if lanes[side].is_none(){lanes[side]=Some(lane);}
        }
        if lanes.iter().all(Option::is_some){
            for (dst,lane) in result.iter_mut().zip(lanes){dst.push(lane?);}
        }
    }
    if result[0].is_empty(){None}else{Some(result)}
}

fn tuple_pin<'a>(tag:&[u8;8],pins:impl Iterator<Item=&'a [u8;32]>,arity:usize)->[u8;32]{
    let mut h=Sha256::new();h.update(tag);h.update((arity as u64).to_le_bytes());
    for pin in pins{h.update(pin);}
    h.finalize().into()
}
/// Mixed radix cursor; empty input has no block tuples.
fn advance(ids:&mut [usize],sizes:&[usize])->bool{
    for i in (0..ids.len()).rev(){
        ids[i]+=1;
        if ids[i]<sizes[i]{return true;}
        ids[i]=0;
    }
    false
}

struct Accumulator<'a>{
    cached:BTreeMap<[u8;32],&'a std::sync::Arc<PartialResult>>,
    blocks:Vec<([u8;32],std::sync::Arc<PartialResult>)>,
    stats:PairedResultStats,
    retained:usize,
    all_rows:usize,
    row_limit:usize,
}
impl<'a> Accumulator<'a>{
    fn new(old:Option<&'a QueryPartials>,sql:&str,schema:&[String],headings:&[String],
        arity:usize,partitioned:bool,row_limit:usize)->Self{
        Self{
            cached:old.map(|q|q.blocks.iter().map(|(p,b)|(*p,b)).collect()).unwrap_or_default(),
            blocks:Vec::new(),
            stats:PairedResultStats{incremental:true,join_pairs:!partitioned,
                join_partitions:partitioned,join_arity:arity,..PairedResultStats::default()},
            retained:sql.len().saturating_add(256)
                .saturating_add(schema.iter().chain(headings).map(|h|h.len().saturating_add(32)).sum::<usize>()),
            all_rows:0,row_limit,
        }
    }
    fn push(&mut self,pin:[u8;32],execute:impl FnOnce()->Result<ResultSet,DatabaseError>)
        ->Result<bool,DatabaseError>{
        let block=if let Some(cached)=self.cached.get(&pin){
            self.stats.reused_blocks+=1;(*cached).clone()
        }else{
            let ResultSet::Rows{rows,..}=execute()?else{return Ok(false);};
            if rows.len()>BLOCK_ROWS{return Ok(false);}
            let Some(bytes)=partial_bytes(&rows)else{return Ok(false);};
            self.stats.executed_blocks+=1;
            std::sync::Arc::new(PartialResult{rows,bytes})
        };
        self.retained=self.retained.saturating_add(block.bytes).saturating_add(64);
        self.all_rows=self.all_rows.saturating_add(block.rows.len());
        if self.retained>MAX_PARTIAL_BYTES||self.all_rows>self.row_limit{return Ok(false);}
        self.blocks.push((pin,block));Ok(true)
    }
}

impl Database{
    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_multiway_join(&self,sql:&str,names:&[&str],entries:&[&Entry],
        columns:&[BTreeSet<String>],edges:&[(ColumnRef,ColumnRef)],s:&Select,partial:&Select,
        plan:PartialPlan,headings:Vec<String>,mut schema:Vec<String>,memo:&mut PairedResultMemo)
        ->Result<Option<(ResultSet,PairedResultStats)>,DatabaseError>{
        let arity=entries.len();
        if !(3..=8).contains(&arity)||names.len()!=arity||columns.len()!=arity||
            columns.iter().any(BTreeSet::is_empty){return Ok(None);}
        // Bound all possible intermediate cardinalities, not just a
        // final zero product caused by one empty relation.
        let upper=entries.iter().try_fold(1u128,|n,e|n.checked_mul(e.rows.max(1) as u128));
        let count_only=s.groups.is_empty()&&s.items.len()==1&&matches!(s.items[0],Item::Aggregate(Agg::Count,None));
        if upper.is_none()||(!count_only&&upper.is_some_and(|n|n>self.limits.max_factor_rows as u128)){
            return Ok(None);
        }
        let keys=universal_keys(arity,edges);
        // Prefer complete key partitions when their materialization cost
        // is admitted. They can avoid exponential block tuple expansion.
        let mut input_bytes=0usize;let mut pin_bytes=0usize;let mut input_rows=0usize;
        if let Some(keys)=&keys{
            for (side,e) in entries.iter().enumerate(){
                input_bytes=input_bytes.saturating_add(e.names.len().saturating_mul(std::mem::size_of::<Option<i64>>())
                    .saturating_add(32).saturating_mul(e.rows).saturating_mul(2));
                pin_bytes=pin_bytes.saturating_add(e.rows.saturating_mul(columns[side].len()
                    .saturating_add(keys[side].len())).saturating_mul(9));
                input_rows=input_rows.saturating_add(e.rows);
            }
        }
        let keys=keys.filter(|_|input_bytes<=MAX_INPUT_BYTES&&pin_bytes as u64<=MAX_JOIN_PIN_BYTES&&input_rows<=MAX_JOIN_SCAN_ROWS);
        let partitioned=keys.is_some();
        schema.push(if partitioned{"complete-key-partitions/v1"}else{"block-tuples/v1"}.to_owned());
        if schema.len()>4096{return Ok(None);}
        let old=memo.queries.get(sql).filter(|m|m.schema==schema&&m.headings==headings).cloned();
        let mut acc=Accumulator::new(old.as_deref(),sql,&schema,&headings,arity,partitioned,
            self.limits.max_factor_rows.max(MAX_JOIN_PAIRS));
        if let Some(keys)=keys{
            let mut buckets=Vec::with_capacity(arity);
            for side in 0..arity{
                let Some(b)=partition(entries[side],&keys[side],&columns[side],side)?else{return Ok(None);};
                buckets.push(b);
            }
            for j in 0..PARTITIONS{
                // INNER: an empty input annihilates this complete class.
                if buckets.iter().any(|side|side[j].rows.is_empty()){continue;}
                let pin=tuple_pin(b"RDMJKEY1",buckets.iter().map(|side|&side[j].pin),arity);
                if !acc.push(pin,||{
                    let mut db=Database::new(self.limits);db.type_aliases=self.type_aliases.clone();
                    for i in 0..arity{
                        db.catalog.insert(names[i].to_owned(),entry_from_bucket(entries[i],&buckets[i][j])?);
                    }
                    db.select(partial.clone())
                })?{return Ok(None);}
            }
        }else{
            let sizes=entries.iter().map(|e|e.table.block_count()).collect::<Vec<_>>();
            if !sizes.contains(&0){
                let Some(tuples)=sizes.iter().try_fold(1usize,|n,&k|n.checked_mul(k))else{return Ok(None);};
                if tuples>MAX_JOIN_PAIRS{return Ok(None);}
                let scans=entries.iter().zip(&sizes).try_fold(0usize,|n,(e,k)|n.checked_add(e.rows.checked_mul(tuples / *k)?));
                if scans.map_or(true,|n|n>MAX_JOIN_SCAN_ROWS){return Ok(None);}
                let mut fingerprints=storage::PairedBlockCache::new(self);
                let mut pins=Vec::with_capacity(arity);
                for i in 0..arity{
                    let Some(p)=fingerprints.fingerprint(names[i],&columns[i],MAX_JOIN_PIN_BYTES)?else{return Ok(None);};
                    if p.blocks.len()!=sizes[i]{return Ok(None);}
                    pins.push(p);
                }
                let mut ids=vec![0usize;arity];
                loop{
                    let pin=tuple_pin(b"RDMJBLK1",pins.iter().zip(&ids).map(|(p,i)|&p.blocks[*i]),arity);
                    if !acc.push(pin,||{
                        let ids=ids.iter().copied().map(Some).collect::<Vec<_>>();
                        self.paired_join_partial(names,&ids,partial)
                    })?{return Ok(None);}
                    if !advance(&mut ids,&sizes){break;}
                }
            }
        }
        if matches!(&plan,PartialPlan::Projection(_))&&acc.all_rows>self.limits.max_result_rows&&
            !s.limit.and_then(|n|s.offset.checked_add(n)).is_some_and(|k|k>0&&k<=self.limits.max_factor_rows){
            return Ok(None);
        }
        let Some(result)=reduce_partials(plan,partial,s,&headings,&acc.blocks,acc.all_rows,self.limits,true)?
            else{return Ok(None);};
        let Accumulator{blocks,stats,retained,..}=acc;
        if stats.executed_blocks!=0||old.as_ref().map_or(true,|m|m.blocks.len()!=blocks.len()||
            m.blocks.iter().zip(&blocks).any(|(a,b)|a.0!=b.0)){
            memo.install(sql,QueryPartials{schema,headings,blocks,bytes:retained});
        }
        Ok(Some((result,stats)))
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn c(relation:usize,column:usize)->ColumnRef{ColumnRef{relation,column}}
    #[test]
    fn universal_key_certificate_uses_transitive_classes_not_edge_order(){
        let edges=[(c(1,2),c(0,0)),(c(2,1),c(1,2)),(c(0,3),c(2,4)),(c(1,5),c(0,3))];
        let keys=universal_keys(3,&edges).unwrap();
        assert_eq!(keys.len(),3);
        assert!(keys.iter().all(|s|s.len()==2));
        let reversed=edges.iter().rev().map(|(a,b)|(*b,*a)).collect::<Vec<_>>();
        let other=universal_keys(3,&reversed).unwrap();
        // Equality class numbering can depend on edge order; both
        // coordinates must still identify the same transitive classes.
        let tuples=|ks:Vec<Vec<usize>>| (0..2).map(|i|[ks[0][i],ks[1][i],ks[2][i]]).collect::<BTreeSet<_>>();
        assert_eq!(tuples(keys),tuples(other));
        assert!(universal_keys(3,&[(c(0,0),c(1,0)),(c(1,1),c(2,0))]).is_none());
    }
    #[test]
    fn mixed_radix_visits_each_block_tuple_once(){
        let sizes=[2,3,2];let mut ids=vec![0;3];let mut visited=BTreeSet::new();
        loop{assert!(visited.insert(ids.clone()));if !advance(&mut ids,&sizes){break;}}
        assert_eq!(visited.len(),12);
    }
}
