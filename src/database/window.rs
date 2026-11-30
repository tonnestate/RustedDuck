//! Window projections over the existing typed SELECT path.
//! A shared permutation per identical window definition is sufficient;
//! no Cartesian expansion of the input or separate database is needed.
use super::*;
use crate::sql::{Scalar,WindowKind,WindowSpec};
use crate::blob::Function;

const MAX_WINDOW_CELLS:usize=2_000_000;
const MAX_WINDOW_WORK:usize=100_000_000;
const MAX_WINDOW_FUNCTIONS:usize=64;

fn window(item:&Item)->Option<(WindowSpec,&[Scalar])>{
    if let Item::Expression(Scalar::BinaryCall(Function::Window(spec),args))=item{Some((*spec,args))}
    else{None}
}
pub(super) fn has_window(s:&Select)->bool{s.items.iter().any(|i|window(i).is_some())}

#[derive(Clone,Copy)]
enum Projection{Input(usize),Window}
#[derive(Clone,Copy)]
struct Call{output:usize,kind:WindowKind,value:Option<usize>}
type Groups=BTreeMap<(usize,Vec<SortKey>),Vec<Call>>;

fn key_type(t:LogicalType)->bool{
    t.signed()||t.unsigned()||t.is_float()||t.is_decimal()||
        matches!(t,LogicalType::HugeInt|LogicalType::UHugeInt|LogicalType::Varchar|LogicalType::Boolean|
        LogicalType::Blob|LogicalType::Uuid|LogicalType::Date|LogicalType::Time|LogicalType::Timestamp|
        LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs|LogicalType::TimestampTz)
}
fn input_column(n:&Name,names:&[String],alias:&str,columns:&mut Vec<usize>)->Result<(usize,usize),DatabaseError>{
    if n.qualifier.as_ref().is_some_and(|q|q!=alias){return Err(error("unknown window source qualifier"));}
    let c=names.iter().position(|v|v==&n.column).ok_or_else(||error(format!("unknown window column {}",n.column)))?;
    if let Some(i)=columns.iter().position(|&x|x==c){return Ok((i,c));}
    let i=columns.len();columns.push(c);Ok((i,c))
}
fn bucket(pos:usize,n:usize,buckets:usize)->usize{
    let q=n/buckets;let r=n%buckets;
    // The first r buckets contain q+1 rows, the rest q rows.
    // If q=0, every existing position is in the first branch.
    if r==0{pos/q+1}
    else{
        let cutoff=(q+1)*r;
        if pos<cutoff{pos/(q+1)+1}else{r+(pos-cutoff)/q+1}
    }
}
fn window_work(total:&mut usize,n:usize,keys:usize,calls:usize)->Result<(),DatabaseError>{
    let log=usize::BITS as usize-n.max(1).leading_zeros() as usize;
    let per=keys.max(1).checked_mul(log+3).and_then(|v|v.checked_add(calls)).ok_or(QueryError::Overflow)?;
    *total=total.checked_add(n.checked_mul(per).ok_or(QueryError::Overflow)?).ok_or(QueryError::Overflow)?;
    if *total>MAX_WINDOW_WORK{return Err(QueryError::JoinOutputLimit.into());}Ok(())
}
impl Database{
    pub(super) fn select_window(&mut self,s:Select)->Result<ResultSet,DatabaseError>{
        if s.relations.len()!=1||!s.joins.is_empty()||!s.equalities.is_empty()||
            !s.groups.is_empty()||s.grouping_sets.is_some()||s.having.is_some()||s.distinct.is_some()||
            s.distinct_args.iter().any(|&v|v){
            return Err(error("window projections currently require one ungrouped, non-DISTINCT source"));
        }
        let relation=&s.relations[0];
        let entry=self.catalog.get(&relation.table).ok_or_else(||error("unknown window source"))?;
        let names=entry.names.clone();let types=entry.types.clone();
        let alias=relation.alias.clone();
        let mut columns=Vec::new();let mut headings=Vec::new();let mut projection=Vec::new();
        let mut groups=Groups::new();let mut function_count=0usize;
        for (item,output_alias) in s.items.iter().zip(&s.aliases){
            if let Some((spec,args))=window(item){
                function_count+=1;
                if function_count>MAX_WINDOW_FUNCTIONS{return Err(error("window function limit"));}
                let mut slots=Vec::new();
                for arg in args{
                    let Scalar::Column(n)=arg else{return Err(error("window input requires named column"));};
                    slots.push(input_column(n,&names,&alias,&mut columns)?);
                }
                let payload=usize::from(spec.kind.has_value());
                let part=usize::from(spec.partitions);
                let split=payload.checked_add(part).ok_or(QueryError::Overflow)?;
                if split>slots.len()||slots.len()-split>32{return Err(error("invalid window specification"));}
                let value=if payload==1{Some(slots[0].0)}else{None};
                let mut keys=Vec::new();
                for &(slot,c) in &slots[payload..split]{
                    if !key_type(types[c]){return Err(error("unsupported window partition type"));}
                    keys.push((slot,false,true));
                }
                for (i,&(slot,c)) in slots[split..].iter().enumerate(){
                    if !key_type(types[c]){return Err(error("unsupported window order type"));}
                    keys.push((slot,spec.descending&(1u32<<i)!=0,spec.nulls_first&(1u32<<i)!=0));
                }
                let output=projection.len();
                groups.entry((part,keys)).or_default().push(Call{output,kind:spec.kind,value});
                projection.push(Projection::Window);
                headings.push(output_alias.clone().unwrap_or_else(||spec.label(args)));
                continue;
            }
            match item{
                Item::Column(n)=>{
                    let (i,_)=input_column(n,&names,&alias,&mut columns)?;
                    projection.push(Projection::Input(i));
                    headings.push(output_alias.clone().unwrap_or_else(||n.column.clone()));
                }
                Item::Star=>{
                    for name in &names{
                        let n=Name{qualifier:Some(alias.clone()),column:name.clone()};
                        let (i,_)=input_column(&n,&names,&alias,&mut columns)?;
                        projection.push(Projection::Input(i));headings.push(name.clone());
                    }
                }
                _=>return Err(error("window SELECT currently supports named columns, star and top-level window calls")),
            }
        }
        let visible=projection.len();
        let order=bind_order(&s.order,&headings,|n|{
            let (i,c)=input_column(n,&names,&alias,&mut columns)?;
            if !key_type(types[c]){return Err(error("unsupported window result ordering type"));}
            if let Some(slot)=projection.iter().position(|p|matches!(p,Projection::Input(v) if *v==i)){return Ok(slot);}
            let slot=projection.len();projection.push(Projection::Input(i));Ok(slot)
        })?;
        // ORDER BY aliases can refer to values returned by LAG/LEAD.
        // Validate those domains too before calling the shared comparator.
        for &(slot,_,_) in &order{
            let ty=match projection[slot]{
                Projection::Input(i)=>types[columns[i]],
                Projection::Window=>{
                    let call=groups.values().flatten().find(|c|c.output==slot).ok_or_else(||error("invalid window order slot"))?;
                    call.value.map_or(LogicalType::BigInt,|i|types[columns[i]])
                }
            };
            if !key_type(ty){return Err(error("unsupported window result ordering type"));}
        }
        if columns.is_empty(){
            if names.is_empty(){return Err(error("window source has no columns"));}
            columns.push(0);
        }
        let per=columns.len().checked_add(projection.len()).and_then(|v|v.checked_add(4)).ok_or(QueryError::Overflow)?;
        let cap=(MAX_WINDOW_CELLS/per).min(self.limits.max_result_rows);
        let mut base=s.clone();
        base.items=columns.iter().map(|&i|Item::Column(Name{qualifier:Some(alias.clone()),column:names[i].clone()})).collect();
        base.aliases=vec![None;base.items.len()];base.distinct_args=vec![false;base.items.len()];
        base.order.clear();base.offset=0;
        // A sentinel row distinguishes a complete partition from a
        // truncated input. Never calculate windows on an incomplete set.
        base.limit=if cap<self.limits.max_result_rows{Some(cap+1)}else{None};
        let ResultSet::Rows{rows:source,..}=self.select(base)?else{return Err(error("window requires rows"));};
        let n=source.len();if n>cap{return Err(QueryError::JoinOutputLimit.into());}
        let mut work=0usize;
        for ((_,keys),calls) in &groups{window_work(&mut work,n,keys.len(),calls.len())?;}
        let mut output=source.iter().map(|r|projection.iter().map(|p|match p{
            Projection::Input(i)=>r[*i].clone(),Projection::Window=>Value::Null,
        }).collect::<Vec<_>>()).collect::<Vec<_>>();
        for ((part,keys),calls) in groups{
            let mut permutation=(0..n).collect::<Vec<_>>();
            if !keys.is_empty(){
                permutation.sort_unstable_by(|&a,&b|compare_rows(&source[a],&source[b],&keys).then_with(||a.cmp(&b)));
            }
            let mut start=0;
            while start<n{
                let mut end=start+1;
                while end<n&&compare_rows(&source[permutation[start]],&source[permutation[end]],&keys[..part])==Ordering::Equal{end+=1;}
                let size=end-start;let mut peer=start;let mut dense=0usize;
                while peer<end{
                    dense+=1;
                    let mut next=peer+1;
                    while next<end&&compare_rows(&source[permutation[peer]],&source[permutation[next]],&keys[part..])==Ordering::Equal{next+=1;}
                    for k in peer..next{
                        let pos=k-start;
                        for c in &calls{
                            let at=|i:usize|source[permutation[i]][c.value.expect("bound window payload")].clone();
                            use WindowKind::*;
                            let v=match c.kind{
                                RowNumber=>Value::Integer((pos+1) as i128),
                                Rank=>Value::Integer((peer-start+1) as i128),
                                DenseRank=>Value::Integer(dense as i128),
                                PercentRank=>Value::float(if size<=1{0.0}else{(peer-start) as f64/(size-1) as f64}),
                                CumeDist=>Value::float((next-start) as f64/size as f64),
                                Ntile(b)=>Value::Integer(bucket(pos,size,b) as i128),
                                Lag(offset)=>k.checked_sub(offset).filter(|&j|j>=start).map_or(Value::Null,at),
                                Lead(offset)=>k.checked_add(offset).filter(|&j|j<end).map_or(Value::Null,at),
                                FirstValue=>at(start),
                                // SQL default RANGE ends at the current peer
                                // group; without ORDER BY all rows are peers.
                                LastValue=>at(next-1),
                            };
                            output[permutation[k]][c.output]=v;
                        }
                    }
                    peer=next;
                }
                start=end;
            }
        }
        if visible!=headings.len(){return Err(error("window schema mismatch"));}
        finish_rows(output,headings,&order,s.offset,s.limit,self.limits.max_result_rows)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};rows
    }
    #[test]
    fn exact_bucket_distribution(){
        assert_eq!((0..10).map(|p|bucket(p,10,3)).collect::<Vec<_>>(),vec![1,1,1,1,2,2,2,3,3,3]);
        assert_eq!((0..3).map(|p|bucket(p,3,5)).collect::<Vec<_>>(),vec![1,2,3]);
        assert_eq!(bucket(0,1,usize::MAX),1);
    }
    #[test]
    fn shared_ranking_peers_partitions_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE w(id INTEGER,g INTEGER,x INTEGER)").unwrap();
        db.execute("INSERT INTO w VALUES (1,1,10),(2,1,10),(3,1,20),(4,1,NULL),(5,2,10),(6,NULL,5)").unwrap();
        let r=rows(&mut db,"SELECT id,rank() OVER (PARTITION BY g ORDER BY x),dense_rank() OVER (PARTITION BY g ORDER BY x),percent_rank() OVER (PARTITION BY g ORDER BY x),cume_dist() OVER (PARTITION BY g ORDER BY x) FROM w ORDER BY id");
        let i=Value::Integer;let f=Value::float;
        assert_eq!(r,vec![vec![i(1),i(1),i(1),f(0.0),f(0.5)],vec![i(2),i(1),i(1),f(0.0),f(0.5)],
            vec![i(3),i(3),i(2),f(2.0/3.0),f(0.75)],vec![i(4),i(4),i(3),f(1.0),f(1.0)],
            vec![i(5),i(1),i(1),f(0.0),f(1.0)],vec![i(6),i(1),i(1),f(0.0),f(1.0)]]);
    }
    #[test]
    fn lag_lead_default_frames_ctas_and_hidden_sort(){
        let mut db=Database::default();
        db.execute("CREATE TABLE w(id INTEGER,g INTEGER,s VARCHAR)").unwrap();
        db.execute("INSERT INTO w VALUES (3,1,'c'),(1,1,'a'),(2,1,NULL),(4,2,'d')").unwrap();
        let r=rows(&mut db,"SELECT id,row_number() OVER (PARTITION BY g ORDER BY id),lag(s) OVER (PARTITION BY g ORDER BY id),lead(s,2) OVER (PARTITION BY g ORDER BY id),first_value(s) OVER (PARTITION BY g ORDER BY id),last_value(s) OVER (PARTITION BY g ORDER BY id),ntile(2) OVER (PARTITION BY g ORDER BY id) FROM w ORDER BY id");
        let i=Value::Integer;let t=|s:&str|Value::Text(s.into());let z=Value::Null;
        assert_eq!(r,vec![vec![i(1),i(1),z.clone(),t("c"),t("a"),t("a"),i(1)],
            vec![i(2),i(2),t("a"),z.clone(),t("a"),z.clone(),i(1)],
            vec![i(3),i(3),z.clone(),z.clone(),t("a"),t("c"),i(2)],
            vec![i(4),i(1),z.clone(),z,t("d"),t("d"),i(1)]]);
        db.execute("CREATE TABLE wout AS SELECT lag(s) OVER (ORDER BY id) AS prev,row_number() OVER (ORDER BY id) AS rn FROM w ORDER BY id LIMIT 2").unwrap();
        assert_eq!(db.column_types("wout"),Some(&[LogicalType::Varchar,LogicalType::BigInt][..]));
        assert_eq!(rows(&mut db,"SELECT rn FROM wout ORDER BY rn"),vec![vec![i(1)],vec![i(2)]]);
        assert_eq!(rows(&mut db,"SELECT rank() OVER () FROM w WHERE id=99"),Vec::<Vec<Value>>::new());
        assert_eq!(rows(&mut db,"SELECT row_number() OVER ()"),vec![vec![i(1)]]);
        assert!(db.execute("SELECT ntile(0) OVER () FROM w").is_err());
    }
}
