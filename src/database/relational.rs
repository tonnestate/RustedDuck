//! SQL projections over the existing physical block join. Join keys
//! may have canonical dictionary coordinates; payloads are never recoded.
use super::*;
use crate::join::{PreparedJoin,JoinKind,JoinLimits};
use crate::optimizer::KeyRecodes;

#[derive(Clone,Copy)]
struct Field{relation:usize,ty:LogicalType,lane:usize}

impl Database{
    pub(super) fn select_join_rows(&self,s:&Select,schemas:&[Vec<String>],domains:&[Vec<LogicalType>],
        dictionaries:&[Dictionary],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
        filters:&[Option<Predicate>],equalities:&[(ColumnRef,ColumnRef)],recodes:&KeyRecodes)
        ->Result<ResultSet,DatabaseError>
    {
        if schemas.len()!=2||!s.groups.is_empty(){
            return Err(error("projected joins currently support two inputs without GROUP BY"));
        }
        let mut keys=Vec::new();let mut left_maps=Vec::new();let mut right_maps=Vec::new();
        for &(a,b) in equalities{
            let (l,r)=if a.relation==0&&b.relation==1{(a,b)}
                else if b.relation==0&&a.relation==1{(b,a)}
                else{return Err(error("projected JOIN ON requires equality between the two inputs"));};
            keys.push((l.column,r.column));left_maps.push(recodes.get(&l).cloned());
            right_maps.push(recodes.get(&r).cloned());
        }
        let mut headings=Vec::new();let mut requested=Vec::new();
        for (item,alias) in s.items.iter().zip(&s.aliases){
            match item{
                Item::Star=>{
                    for (r,columns) in schemas.iter().enumerate(){
                        for (c,name) in columns.iter().enumerate(){
                            requested.push(ColumnRef{relation:r,column:c});headings.push(name.clone());
                        }
                    }
                }
                Item::Column(n)=>{
                    requested.push(bind(n)?);headings.push(alias.clone().unwrap_or_else(||n.column.clone()));
                }
                _=>return Err(error("projected joins currently support named columns and star")),
            }
        }
        let order=bind_order(&s.order,&headings,|n|{
            let c=bind(n)?;
            if let Some(i)=requested.iter().position(|v|*v==c){return Ok(i);}
            let i=requested.len();requested.push(c);Ok(i)
        })?;
        // Gather each physical payload lane only once, even if an output
        // is repeated under several aliases or needed as a hidden sort key.
        let mut projections=[Vec::new(),Vec::new()];
        let mut offsets=BTreeMap::<ColumnRef,usize>::new();
        for &c in &requested{
            if offsets.contains_key(&c){continue;}
            let out=&mut projections[c.relation];
            offsets.insert(c,out.len());
            let start=wide::start(&domains[c.relation],c.column);
            out.push(start);
            if domains[c.relation][c.column].is_wide(){out.push(start+1);}
        }
        let fields:Vec<_>=requested.iter().map(|c|Field{relation:c.relation,ty:domains[c.relation][c.column],
            lane:offsets[c]+if c.relation==1{projections[0].len()}else{0}}).collect();
        // Ordered results must consider every match. Keep a bounded heap
        // for finite Top-K; otherwise retain a bounded complete result.
        let max=self.limits.max_result_rows;
        let k=s.limit.and_then(|n|s.offset.checked_add(n));
        let prefix=if order.is_empty()&&s.limit.is_some_and(|n|n<=max){k.map(|n|n as u128)}else{None};
        let work_limit=self.limits.max_factor_rows as u128;
        let output_limit=if order.is_empty(){prefix.unwrap_or_else(||(s.offset as u128).saturating_add(max as u128))}
            else{work_limit};
        let plan=PreparedJoin::compile(JoinKind::Inner,wide::width(&domains[0]),wide::width(&domains[1]),
            &keys,&projections[0],&projections[1],filters[0].as_ref(),filters[1].as_ref(),
            JoinLimits{max_build_rows:self.limits.max_table_rows,max_output_rows:output_limit})?
            .with_recodes(left_maps,right_maps)?;
        if s.limit==Some(0){return Ok(ResultSet::Rows{columns:headings,rows:Vec::new()});}
        let mut left=self.catalog[&s.relations[0].table].table.query_view(cache_limit())?;
        let mut right=self.catalog[&s.relations[1].table].table.query_view(cache_limit())?;
        let mut rows=Vec::new();let mut heap=BinaryHeap::<RankedRow<'_>>::new();
        let top_k=k.filter(|&k|!order.is_empty()&&k>0&&k<=self.limits.max_factor_rows);
        let mut skip=if order.is_empty(){s.offset}else{0};
        plan.execute_prefix(&mut left,&mut right,cache_limit(),prefix,|block|{
            for row in 0..block.row_count(){
                if skip>0{skip-=1;continue;}
                let values=fields.iter().map(|f|
                    super::wide_select::read_value_at(&block,f.ty,&dictionaries[f.relation],f.lane,row))
                    .collect::<Vec<_>>();
                if let Some(k)=top_k{
                    let candidate=RankedRow{values,keys:&order};
                    if heap.len()<k{heap.push(candidate);}
                    else if heap.peek().is_some_and(|worst|candidate.cmp(worst)==Ordering::Less){
                        heap.pop();heap.push(candidate);
                    }
                }else{
                    if rows.len()>=max{return Err(QueryError::JoinOutputLimit);}
                    rows.push(values);
                }
            }
            Ok(())
        })?;
        if order.is_empty(){return Ok(ResultSet::Rows{columns:headings,rows});}
        if top_k.is_some(){rows=heap.into_vec().into_iter().map(|r|r.values).collect();}
        finish_rows(rows,headings,&order,s.offset,s.limit,max)
    }
}
