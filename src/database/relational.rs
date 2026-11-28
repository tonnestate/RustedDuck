//! SQL projections over the existing physical block join. Join keys
//! may have canonical dictionary coordinates; payloads are never recoded.
use super::*;
use crate::join::{PreparedJoin,JoinKind,JoinLimits};
use crate::optimizer::KeyRecodes;
use crate::sql::JoinType;
use crate::predicate::{FilterProgram,Truth};

fn shifted(p:&Predicate,delta:usize)->Predicate{
    match p{
        Predicate::Atom(Atom::Compare{column,op,value})=>Predicate::Atom(Atom::Compare{column:column+delta,op:*op,value:*value}),
        Predicate::Atom(Atom::IsNull{column})=>Predicate::Atom(Atom::IsNull{column:column+delta}),
        Predicate::Membership{column,values}=>Predicate::Membership{column:column+delta,values:values.clone()},
        Predicate::And(a,b)=>Predicate::And(Box::new(shifted(a,delta)),Box::new(shifted(b,delta))),
        Predicate::Or(a,b)=>Predicate::Or(Box::new(shifted(a,delta)),Box::new(shifted(b,delta))),
        Predicate::Not(a)=>Predicate::Not(Box::new(shifted(a,delta))),
    }
}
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
        let kind=s.joins[0];let swapped=kind==JoinType::Right;
        let (l,r)=if swapped{(1,0)}else{(0,1)};
        let physical=match kind{
            JoinType::Inner=>JoinKind::Inner,JoinType::Left|JoinType::Right=>JoinKind::Left,
            JoinType::Full=>JoinKind::Full,JoinType::Semi=>JoinKind::Semi,JoinType::Anti=>JoinKind::Anti,
        };
        let count_only=s.items.len()==1&&matches!(s.items.first(),Some(Item::Aggregate(Agg::Count,None)));
        let post_filter=kind.outer()&&filters.iter().any(Option::is_some);
        let mut keys=Vec::new();let mut left_maps=Vec::new();let mut right_maps=Vec::new();
        for &(a,b) in equalities{
            let (l,r)=if a.relation==0&&b.relation==1{(a,b)}
                else if b.relation==0&&a.relation==1{(b,a)}
                else{return Err(error("projected JOIN ON requires equality between the two inputs"));};
            let (l,r)=if swapped{(r,l)}else{(l,r)};
            keys.push((l.column,r.column));left_maps.push(recodes.get(&l).cloned());
            right_maps.push(recodes.get(&r).cloned());
        }
        let mut headings=Vec::new();let mut requested=Vec::new();
        for (item,alias) in s.items.iter().zip(&s.aliases){
            match item{
                Item::Star=>{
                    for (r,columns) in schemas.iter().enumerate(){
                        if kind.existence()&&r!=0{continue;}
                        for (c,name) in columns.iter().enumerate(){
                            requested.push(ColumnRef{relation:r,column:c});headings.push(name.clone());
                        }
                    }
                }
                Item::Column(n)=>{
                    requested.push(bind(n)?);headings.push(alias.clone().unwrap_or_else(||n.column.clone()));
                }
                Item::Aggregate(Agg::Count,None) if count_only=>headings.push(alias.clone().unwrap_or_else(||"count(*)".into())),
                _=>return Err(error("projected joins currently support named columns, star and scalar COUNT(*)")),
            }
        }
        let order=bind_order(&s.order,&headings,|n|{
            if count_only{return Err(error("ORDER BY must reference the aggregate output"));}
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
        // WHERE over an outer join must observe the NULL-extended
        // output, not filter away possible ON matches beforehand.
        // For this first version project all lanes only when required.
        if post_filter{
            for side in 0..2{
                projections[side]=(0..wide::width(&domains[side])).collect();
            }
            for c in &requested{offsets.insert(*c,wide::start(&domains[c.relation],c.column));}
        }
        let fields:Vec<_>=requested.iter().map(|c|Field{relation:c.relation,ty:domains[c.relation][c.column],
            lane:offsets[c]+if c.relation==r{projections[l].len()}else{0}}).collect();
        let post=if post_filter{
            let mut combined=None;
            for side in [l,r]{
                if let Some(p)=&filters[side]{
                    let p=shifted(p,if side==r{projections[l].len()}else{0});
                    combined=Some(match combined{None=>p,Some(old)=>Predicate::And(Box::new(old),Box::new(p))});
                }
            }
            combined.as_ref().map(|p|FilterProgram::compile(projections[l].len()+projections[r].len(),p))
                .transpose().map_err(QueryError::from)?
        }else{None};
        // Ordered results must consider every match. Keep a bounded heap
        // for finite Top-K; otherwise retain a bounded complete result.
        let max=self.limits.max_result_rows;
        let k=s.limit.and_then(|n|s.offset.checked_add(n));
        let prefix=if !count_only&&!post_filter&&order.is_empty()&&s.limit.is_some_and(|n|n<=max){k.map(|n|n as u128)}else{None};
        let work_limit=self.limits.max_factor_rows as u128;
        let output_limit=if count_only&&!post_filter{u128::MAX}
            else if post_filter||!order.is_empty(){work_limit}
            else{prefix.unwrap_or_else(||(s.offset as u128).saturating_add(max as u128))};
        let plan=PreparedJoin::compile(physical,wide::width(&domains[l]),wide::width(&domains[r]),
            &keys,&projections[l],&projections[r],
            if post_filter{None}else{filters[l].as_ref()},if post_filter{None}else{filters[r].as_ref()},
            JoinLimits{max_build_rows:self.limits.max_table_rows,max_output_rows:output_limit})?
            .with_recodes(left_maps,right_maps)?;
        if s.limit==Some(0){return Ok(ResultSet::Rows{columns:headings,rows:Vec::new()});}
        let mut left=self.catalog[&s.relations[l].table].table.query_view(cache_limit())?;
        let mut right=self.catalog[&s.relations[r].table].table.query_view(cache_limit())?;
        if count_only&&!post_filter{
            let count=plan.count(&mut left,&mut right)?;
            return finish_rows(vec![vec![Value::Count(count)]],headings,&order,s.offset,s.limit,max);
        }
        let mut count=0u128;
        let mut rows=Vec::new();let mut heap=BinaryHeap::<RankedRow<'_>>::new();
        let top_k=k.filter(|&k|!order.is_empty()&&k>0&&k<=self.limits.max_factor_rows);
        let mut skip=if order.is_empty(){s.offset}else{0};
        plan.execute_prefix(&mut left,&mut right,cache_limit(),prefix,|mut block|{
            let mask=post.as_ref().map(|p|p.evaluate(&mut block)).transpose()?;
            if count_only{
                count=count.checked_add(mask.as_ref().map_or(block.row_count(),|m|m.true_count()) as u128)
                    .ok_or(QueryError::Overflow)?;
                return Ok(());
            }
            for row in 0..block.row_count(){
                if mask.as_ref().is_some_and(|m|m.at(row)!=Some(Truth::True)){continue;}
                if skip>0{skip-=1;continue;}
                if order.is_empty()&&s.limit.is_some_and(|n|rows.len()>=n){break;}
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
        if count_only{return finish_rows(vec![vec![Value::Count(count)]],headings,&order,s.offset,s.limit,max);}
        if order.is_empty(){return Ok(ResultSet::Rows{columns:headings,rows});}
        if top_k.is_some(){rows=heap.into_vec().into_iter().map(|r|r.values).collect();}
        finish_rows(rows,headings,&order,s.offset,s.limit,max)
    }
}
