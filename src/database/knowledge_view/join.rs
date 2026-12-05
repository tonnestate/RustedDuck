//! Exact additive decomposition of a bounded two-input INNER JOIN.
//! Each matching row pair belongs to exactly one physical block pair.
//! Outer/existence joins instead use complete equality-key partitions.
use super::*;
mod partition;
mod multiway;
use sha2::{Digest,Sha256};

const MAX_JOIN_PAIRS:usize=256;
const MAX_JOIN_PIN_BYTES:u64=32*1024*1024;
const MAX_JOIN_SCAN_ROWS:usize=4_000_000;

fn pair_pin(left:&[u8;32],right:&[u8;32])->[u8;32]{
    let mut hash=Sha256::new();
    hash.update(b"RDJOINP1");hash.update(left);hash.update(right);
    hash.finalize().into()
}
impl Database{
    pub(super) fn try_incremental_join(&self,sql_text:&str,memo:&mut PairedResultMemo)
        ->Result<Option<(ResultSet,PairedResultStats)>,DatabaseError>{
        if sql_text.len()>65536{return Ok(None);}
        let Some(tables)=self.paired_select_tables_impl(sql_text,true)else{return Ok(None);};
        let Statement::Select(s)=sql::parse_with_types(sql_text,&self.type_aliases).map_err(DatabaseError::Sql)? else{return Ok(None);};
        let arity=s.relations.len();
        if !(2..=8).contains(&arity)||tables.len()!=arity||s.joins.len()!=arity-1||
            (arity>2&&s.joins.iter().any(|j|*j!=sql::JoinType::Inner))||
            !s.main_tables.is_empty()||s.equalities.is_empty()||!s.range_comparisons.is_empty()||
            s.distinct.is_some()||s.distinct_args.iter().any(|d|*d)||
            s.items.is_empty()||s.items.len()>256||s.items.len()!=s.aliases.len()||
            s.relations.iter().map(|r|&r.alias).collect::<BTreeSet<_>>().len()!=arity{
            return Ok(None);
        }
        let kind=s.joins[0];
        let inner=kind==sql::JoinType::Inner;
        let names=s.relations.iter().map(|r|r.table.as_str()).collect::<Vec<_>>();
        if names.iter().any(|n|!sql::catalog_identifier(n)){return Ok(None);}
        let Some(entries)=names.iter().map(|n|self.catalog.get(*n)).collect::<Option<Vec<_>>>()
            else{return Ok(None);};
        let (a,b)=(entries[0],entries[1]);
        if entries.iter().any(|e|e.names.is_empty()||e.names.len()>256||
            e.types.iter().any(|t|*t!=LogicalType::BigInt)||
            !e.keys.is_empty()||!e.checks.is_empty()||!e.foreign.is_empty()||
            e.rows>self.limits.max_factor_rows||e.rows>self.limits.max_table_rows){
            return Ok(None);
        }
        // In the native count plan, the bound is on distinct input factor
        // rows. For other plans conservatively bound every possible match,
        // even if the actual join would be smaller.
        let count_only=s.groups.is_empty()&&s.items.len()==1&&matches!(s.items[0],Item::Aggregate(Agg::Count,None));
        // Bound native global work, not merely each local execution.
        // Existence joins emit at most the left cardinality; outer joins
        // can also emit unmatched rows in addition to matched products.
        let upper=if kind.existence(){Some(a.rows)}else if inner{
            entries.iter().try_fold(1usize,|n,e|n.checked_mul(e.rows))
        }else{a.rows.checked_mul(b.rows).and_then(|n|n.checked_add(a.rows)?.checked_add(b.rows))};
        if (!count_only||!inner)&&upper.map_or(true,|n|n>self.limits.max_factor_rows){
            return Ok(None);
        }
        let sizes=[a.table.block_count(),b.table.block_count()];
        let Some(pairs)=sizes[0].checked_mul(sizes[1])else{return Ok(None);};
        if arity==2&&inner&&pairs>MAX_JOIN_PAIRS{return Ok(None);}
        // Avoid pathological cold-path expansion and repeated scans.
        let scan=a.rows.saturating_mul(sizes[1]).saturating_add(b.rows.saturating_mul(sizes[0]));
        if arity==2&&inner&&scan>MAX_JOIN_SCAN_ROWS{return Ok(None);}
        // Multiway aggregate profiles share a global input factor budget.
        // Partitioning must not bypass that native limit.
        if arity>2&&entries.iter().try_fold(0usize,|n,e|n.checked_add(e.rows))
            .map_or(true,|n|n>self.limits.max_factor_rows){return Ok(None);}
        // The native binder validates the entire original query before
        // any result can be reused. This also establishes exact headings.
        let ResultSet::Rows{columns:headings,..}=self.paired_join_partial(&names,&vec![None;arity],&s)?
            else{return Ok(None);};
        let resolve=|n:&Name|->Option<ColumnRef>{
            let mut found=None;
            for side in 0..arity{
                if n.qualifier.as_ref().is_some_and(|q|q!=&s.relations[side].alias){continue;}
                for (column,c) in entries[side].names.iter().enumerate(){
                    if c!=&n.column{continue;}
                    if found.is_some(){return None;}
                    found=Some(ColumnRef{relation:side,column});
                }
            }
            found
        };
        let mut columns=vec![BTreeSet::new();arity];
        let mut add=|n:&Name|{
            let Some(c)=resolve(n)else{return false;};
            columns[c.relation].insert(entries[c.relation].names[c.column].clone());true
        };
        let mut key_lanes=vec![Vec::new();arity];
        let mut edges=Vec::new();
        for (x,y) in &s.equalities{
            let (Some(xc),Some(yc))=(resolve(x),resolve(y))else{return Ok(None);};
            if xc.relation==yc.relation||!add(x)||!add(y){return Ok(None);}
            key_lanes[xc.relation].push(xc.column);key_lanes[yc.relation].push(yc.column);
            edges.push((xc,yc));
        }
        for item in &s.items{
            match item{
                Item::Column(n)|Item::Aggregate(_,Some(n))=>if !add(n){return Ok(None);},
                Item::Aggregate(Agg::Count,None)=>{},
                _=>return Ok(None),
            }
        }
        for group in &s.groups{if !add(group){return Ok(None);}}
        fn predicate(c:&Condition,depth:usize,add:&mut impl FnMut(&Name)->bool)->bool{
            if depth>64{return false;}
            match c{
                Condition::Compare(n,..)|Condition::RealCompare(n,..)|Condition::TextCompare(n,..)|
                Condition::IsNull(n)|Condition::Truth(n)=>add(n),
                Condition::ColumnCompare(a,_,b)=>add(a)&&add(b),
                Condition::Constant(_)=>true,
                Condition::And(a,b)|Condition::Or(a,b)=>predicate(a,depth+1,add)&&predicate(b,depth+1,add),
                Condition::Not(a)=>predicate(a,depth+1,add),
                _=>false,
            }
        }
        if s.filter.as_ref().is_some_and(|c|!predicate(c,0,&mut add)){return Ok(None);}
        drop(add);
        // Native outer WHERE execution can select a different AVG
        // finalizer. Until its equivalence is certified, keep that
        // combination on the native path.
        if kind.outer()&&s.filter.is_some()&&s.items.iter().any(|i|matches!(i,Item::Aggregate(Agg::Avg,_))){
            return Ok(None);
        }
        let output_column=|n:&Name|->Result<usize,DatabaseError>{
            let field=resolve(n).ok_or_else(||error("unknown incremental JOIN sort column"))?;
            s.items.iter().position(|item|matches!(item,Item::Column(c) if resolve(c)==Some(field)))
                .ok_or_else(||error("incremental JOIN sort requires projected column"))
        };
        let mut partial=s.clone();partial.limit=None;partial.offset=0;partial.order.clear();
        let plan=if !s.groups.is_empty()||s.items.iter().all(|i|matches!(i,Item::Aggregate(..))){
            if self.limits.max_groups==0||self.limits.max_result_rows==0{return Ok(None);}
            let mut groups=Vec::new();let mut group_fields=Vec::new();let mut outputs=Vec::new();
            partial.items.clear();partial.aliases.clear();partial.distinct_args.clear();
            for group in &s.groups{
                let Some(field)=resolve(group)else{return Ok(None);};
                if group_fields.contains(&field){return Ok(None);}
                let Some(slot)=s.items.iter().position(|item|matches!(item,Item::Column(n) if resolve(n)==Some(field)))
                    else{return Ok(None);};
                groups.push(slot);group_fields.push(field);
                partial.items.push(Item::Column(group.clone()));partial.aliases.push(None);partial.distinct_args.push(false);
            }
            for item in &s.items{
                match item{
                    Item::Column(n)=>{
                        let Some(field)=resolve(n)else{return Ok(None);};
                        let Some(i)=group_fields.iter().position(|f|*f==field)else{return Ok(None);};
                        outputs.push(PartialOutput::Group(i));
                    }
                    Item::Aggregate(op,arg)=>{
                        if *op!=Agg::Count&&arg.is_none(){return Ok(None);}
                        let slot=partial.items.len();
                        partial.items.push(Item::Aggregate(if *op==Agg::Avg{Agg::Sum}else{*op},arg.clone()));
                        partial.aliases.push(None);partial.distinct_args.push(false);
                        let count=if *op==Agg::Avg{
                            let i=partial.items.len();partial.items.push(Item::Aggregate(Agg::Count,arg.clone()));
                            partial.aliases.push(None);partial.distinct_args.push(false);Some(i)
                        }else{None};
                        outputs.push(PartialOutput::Aggregate(*op,slot,count));
                    }
                    _=>return Ok(None),
                }
            }
            if partial.items.len()>256{return Ok(None);}
            let sort=if groups.is_empty(){Vec::new()}else{
                let keys=bind_order(&s.order,&headings,output_column)?;
                if groups.iter().any(|i|!keys.iter().any(|k|k.0==*i)){return Ok(None);}
                keys
            };
            PartialPlan::Aggregate{outputs,groups,sort}
        }else if s.items.iter().all(|i|matches!(i,Item::Column(_)))&&!s.order.is_empty(){
            let keys=bind_order(&s.order,&headings,output_column)?;
            if (0..headings.len()).any(|i|!keys.iter().any(|k|k.0==i)){return Ok(None);}
            PartialPlan::Projection(keys)
        }else{return Ok(None);};

        // Pin only referenced columns, including both join-key sets.
        // Exact ordered schema names and selected lane identities bind
        // the cached plan. Changes in row count do not discard all pairs.
        let mut schema=vec![if arity>2{format!("multiway-inner/v1/{arity}")}else if inner{"inner-join/v1".to_owned()}else{format!("partition-join/v1/{kind:?}")}];
        for side in 0..arity{
            schema.push(names[side].to_owned());schema.push(entries[side].names.len().to_string());
            schema.extend(entries[side].names.iter().cloned());
            schema.push(columns[side].len().to_string());
            schema.extend(columns[side].iter().cloned());
        }
        if schema.len()>4096{return Ok(None);}
        if arity>2{
            return self.try_multiway_join(sql_text,&names,&entries,&columns,&edges,
                &s,&partial,plan,headings,schema,memo);
        }
        if !inner{
            return self.try_partitioned_join(sql_text,[names[0],names[1]],[a,b],
                &[columns[0].clone(),columns[1].clone()],&[key_lanes[0].clone(),key_lanes[1].clone()],
                &s,&partial,plan,headings,schema,memo);
        }
        let mut fingerprints=storage::PairedBlockCache::new(self);
        let Some(left)=fingerprints.fingerprint(names[0],&columns[0],MAX_JOIN_PIN_BYTES)?else{return Ok(None);};
        let Some(right)=fingerprints.fingerprint(names[1],&columns[1],MAX_JOIN_PIN_BYTES)?else{return Ok(None);};
        if left.blocks.len()!=sizes[0]||right.blocks.len()!=sizes[1]{return Ok(None);}
        let old=memo.queries.get(sql_text).filter(|m|m.schema==schema&&m.headings==headings).cloned();
        // Pair pins include each side's ordinal. Lookup by pin, not
        // flattened pair index: a right-side append changes that index.
        let index=old.as_ref().map(|q|q.blocks.iter().map(|(pin,block)|(*pin,block)).collect::<BTreeMap<_,_>>());
        let mut stats=PairedResultStats{incremental:true,join_pairs:true,..PairedResultStats::default()};
        let mut retained=sql_text.len().saturating_add(256)
            .saturating_add(schema.iter().chain(&headings).map(|h|h.len().saturating_add(32)).sum::<usize>());
        let mut blocks=Vec::with_capacity(pairs);let mut all_rows=0usize;
        for (i,l) in left.blocks.iter().enumerate(){
            for (j,r) in right.blocks.iter().enumerate(){
                let pin=pair_pin(l,r);
                let cached=index.as_ref().and_then(|m|m.get(&pin)).copied();
                let block=if let Some(block)=cached{
                    stats.reused_blocks+=1;block.clone()
                }else{
                    let ResultSet::Rows{rows,..}=self.paired_join_partial(&names,&[Some(i),Some(j)],&partial)?
                        else{return Ok(None);};
                    // Preserve the persistent memo's native row bound
                    // even when a join pair could emit a larger product.
                    if rows.len()>BLOCK_ROWS{return Ok(None);}
                    let Some(bytes)=partial_bytes(&rows)else{return Ok(None);};
                    stats.executed_blocks+=1;
                    std::sync::Arc::new(PartialResult{rows,bytes})
                };
                retained=retained.saturating_add(block.bytes).saturating_add(64);
                all_rows=all_rows.saturating_add(block.rows.len());
                if retained>MAX_PARTIAL_BYTES||all_rows>self.limits.max_factor_rows.max(pairs){return Ok(None);}
                blocks.push((pin,block));
            }
        }
        let Some(result)=reduce_partials(plan,&partial,&s,&headings,&blocks,all_rows,self.limits,true)?
            else{return Ok(None);};
        if stats.executed_blocks!=0||old.as_ref().map_or(true,|m|m.blocks.len()!=blocks.len()||
            m.blocks.iter().zip(&blocks).any(|(a,b)|a.0!=b.0)){
            memo.install(sql_text,QueryPartials{schema,headings,blocks,bytes:retained});
        }
        Ok(Some((result,stats)))
    }
}
