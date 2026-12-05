//! Native single-relation statistical aggregation. One pair state per
//! distinct argument pair, one native basic aggregate DAG per query.
use super::*;
use crate::query::{PreparedAggregate,Selection};
use crate::predicate::FilterProgram;
use crate::statistics::{PairMoments,Statistic};

pub(super) fn has_statistics(s:&Select)->bool{
    s.items.iter().any(|i|matches!(i,Item::Expression(sql::Scalar::ListCall(crate::list::Function::Statistical(_),_))))
}
pub(super) fn measure(t:LogicalType)->bool{
    matches!(t,LogicalType::TinyInt|LogicalType::SmallInt|LogicalType::Integer|LogicalType::BigInt)
}
fn group_domain(t:LogicalType)->bool{measure(t)||matches!(t,LogicalType::Varchar|LogicalType::Boolean)}
#[derive(Clone,Copy)]
enum Output{Group(usize),Basic(usize),Avg(usize,usize),Stat(Statistic,usize)}
struct State{keys:Vec<Value>,native:Vec<AggregateValue>,pairs:Vec<PairMoments>}
impl State{
    fn new(keys:Vec<Value>,ops:&[Aggregate],pairs:usize)->Self{
        let native=ops.iter().map(|op|match op{
            Aggregate::CountRows|Aggregate::Count(_)=>AggregateValue::Count(0),
            _=>AggregateValue::Integer(None),
        }).collect();
        Self{keys,native,pairs:vec![PairMoments::default();pairs]}
    }
}
fn merge_basic(dst:&mut AggregateValue,src:AggregateValue,op:Aggregate)->Result<(),QueryError>{
    match (dst,src){
        (AggregateValue::Count(a),AggregateValue::Count(b))=>*a=a.checked_add(b).ok_or(QueryError::Overflow)?,
        (AggregateValue::Integer(_),AggregateValue::Integer(None))=>{},
        (AggregateValue::Integer(a),AggregateValue::Integer(Some(b)))=>{
            *a=Some(match (*a,op){
                (None,_)=>b,(Some(v),Aggregate::Sum(_))=>v.checked_add(b).ok_or(QueryError::Overflow)?,
                (Some(v),Aggregate::Min(_))=>v.min(b),(Some(v),Aggregate::Max(_))=>v.max(b),
                _=>return Err(QueryError::InvalidBindings),
            });
        }
        _=>return Err(QueryError::InvalidBindings),
    }
    Ok(())
}
fn affine(c:&Column)->Option<(i64,i64)>{
    c.affine_parameters().or_else(||c.range().and_then(|(a,b)|(a==b).then_some((a,0))))
}
pub(super) fn accumulate_pair(state:&mut PairMoments,block:&PredicateBlock,selection:Selection<'_>,x:usize,y:usize)->Result<(),QueryError>{
        let x=block.column(x).ok_or(QueryError::InvalidBindings)?;
        let y=block.column(y).ok_or(QueryError::InvalidBindings)?;
        if x.range().is_none()||y.range().is_none(){return Ok(());}
        if let (Some((a,d)),Some((b,e)))=(affine(x),affine(y)){
            let (n,s,p)=selection.paired_polynomial_moments(x,y);
            state.add_selected_affine(a,d,b,e,n,s,p).ok_or(QueryError::Overflow)?;
        }else{
            for row in selection.rows(){
                if let (Some(x),Some(y))=(x.get(row),y.get(row)){
                    state.add_affine(x,0,y,0,1,1).ok_or(QueryError::Overflow)?;
                }
            }
        }
    Ok(())
}
fn accumulate(state:&mut State,block:&PredicateBlock,selection:Selection<'_>,ops:&[Aggregate],native:&PreparedAggregate,pairs:&[(usize,usize)])->Result<(),QueryError>{
    if !ops.is_empty(){
        for ((dst,src),op) in state.native.iter_mut().zip(native.selected_block(block,selection)?).zip(ops){
            merge_basic(dst,src,*op)?;
        }
    }
    for (state,&(x,y)) in state.pairs.iter_mut().zip(pairs){
        accumulate_pair(state,block,selection,x,y)?;
    }
    Ok(())
}
impl Database{
    pub(super) fn select_statistics(&self,s:&Select,types:&[LogicalType],dict:&Dictionary,bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,filter:Option<&Predicate>)->Result<ResultSet,DatabaseError>{
        let mut group=Vec::new();
        for n in &s.groups{
            let c=bind(n)?.column;
            if !group_domain(types[c]){return Err(error("unsupported statistical grouping domain"));}
            if !group.contains(&c){group.push(c);}
        }
        let group_lanes=group.iter().map(|&c|wide::start(types,c)).collect::<Vec<_>>();
        let lane=|n:&Name|->Result<usize,DatabaseError>{
            let c=bind(n)?.column;
            if !measure(types[c]){return Err(error("statistics currently requires signed integer measures"));}
            Ok(wide::start(types,c))
        };
        let group_slot=|n:&Name|->Result<usize,DatabaseError>{
            let c=bind(n)?.column;group.iter().position(|&v|v==c).ok_or_else(||error("column must appear in GROUP BY"))
        };
        let mut pairs=Vec::<(usize,usize)>::new();let mut ops=Vec::new();let mut output=Vec::new();let mut headings=Vec::new();
        for (item,alias) in s.items.iter().zip(&s.aliases){
            let (out,label)=match item{
                Item::Column(n)=>(Output::Group(group_slot(n)?),n.column.clone()),
                Item::Expression(sql::Scalar::ListCall(crate::list::Function::Statistical(stat),args))=>{
                    if args.len()!=stat.arity(){return Err(error("invalid statistical arity"));}
                    let sql::Scalar::Column(y)=&args[0]else{return Err(error("statistics requires named columns"));};
                    let y=lane(y)?;
                    let x=if args.len()==2{
                        let sql::Scalar::Column(x)=&args[1]else{return Err(error("statistics requires named columns"));};lane(x)?
                    }else{y};
                    let pair=(x,y);
                    let slot=if let Some(i)=pairs.iter().position(|&v|v==pair){i}else{let i=pairs.len();pairs.push(pair);i};
                    (Output::Stat(*stat,slot),format!("{}({})",stat.name(),args.iter().map(sql::Scalar::label).collect::<Vec<_>>().join(",")))
                }
                Item::Aggregate(kind,n)=>{
                    let label=match kind{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Avg=>"avg",Agg::Min=>"min",Agg::Max=>"max"};
                    let label=format!("{label}({})",n.as_ref().map_or("*",|n|n.column.as_str()));
                    let c=n.as_ref().map(&lane).transpose()?;
                    let i=ops.len();
                    let out=match (*kind,c){
                        (Agg::Avg,Some(c))=>{ops.push(Aggregate::Sum(c));ops.push(Aggregate::Count(c));Output::Avg(i,i+1)}
                        (Agg::Count,None)=>{ops.push(Aggregate::CountRows);Output::Basic(i)}
                        (Agg::Count,Some(c))=>{ops.push(Aggregate::Count(c));Output::Basic(i)}
                        (Agg::Sum,Some(c))=>{ops.push(Aggregate::Sum(c));Output::Basic(i)}
                        (Agg::Min,Some(c))=>{ops.push(Aggregate::Min(c));Output::Basic(i)}
                        (Agg::Max,Some(c))=>{ops.push(Aggregate::Max(c));Output::Basic(i)}
                        _=>return Err(error("missing aggregate argument")),
                    };
                    (out,label)
                }
                _=>return Err(error("unsupported statistical projection")),
            };
            output.push(out);headings.push(alias.clone().unwrap_or(label));
        }
        let order=bind_order(&s.order,&headings,|n|{
            let slot=group_slot(n)?;
            if let Some(i)=output.iter().position(|v|matches!(v,Output::Group(g) if *g==slot)){return Ok(i);}
            let i=output.len();output.push(Output::Group(slot));Ok(i)
        })?;
        let width=wide::width(types);
        let native=PreparedAggregate::compile(width,None,&ops)?;
        let program=filter.map(|p|FilterProgram::compile(width,p)).transpose().map_err(QueryError::from)?;
        // Bound group-state cells as well as the number of groups.
        let cells=group.len().saturating_add(ops.len()).saturating_add(pairs.len().saturating_mul(8)).max(1);
        let cap=self.limits.max_groups.min(8_388_608/cells);
        let mut states=BTreeMap::<Vec<Option<i64>>,State>::new();
        if group.is_empty(){
            if cap==0{return Err(QueryError::GroupLimit.into());}
            states.insert(Vec::new(),State::new(Vec::new(),&ops,pairs.len()));
        }
        let mut table=self.catalog[&s.relations[0].table].table.query_view(cache_limit())?;
        table.visit_indexed(program.as_ref(),|_,block,selection|{
            let key=|row|group_lanes.iter().map(|&lane|block.column(lane).expect("bound group lane").get(row)).collect::<Vec<_>>();
            let uniform=group_lanes.iter().all(|&lane|{
                let c=block.column(lane).expect("bound group lane");
                match c.range(){None=>true,Some((a,b))=>a==b&&c.validity_words().is_none()}
            });
            let mut visit=|k:Vec<Option<i64>>,row:usize,sel:Selection<'_>|->Result<(),QueryError>{
                if !states.contains_key(&k){
                    if states.len()>=cap{return Err(QueryError::GroupLimit);}
                    let values=group.iter().map(|&c|super::wide_select::read_value_at(block,types[c],dict,wide::start(types,c),row)).collect();
                    states.insert(k.clone(),State::new(values,&ops,pairs.len()));
                }
                accumulate(states.get_mut(&k).expect("bound group"),block,sel,&ops,&native,&pairs)
            };
            if uniform{
                if let Some(row)=selection.rows().next(){visit(key(row),row,selection)?;}
            }else{
                // At most BLOCK_ROWS groups and BLOCK_ROWS/64 words per
                // mask. A mask retains shared row indices for moments.
                let count=block.row_count();
                let mut masks=BTreeMap::<Vec<Option<i64>>,(usize,Vec<u64>)>::new();
                for row in selection.rows(){
                    let (_,mask)=masks.entry(key(row)).or_insert_with(||(row,vec![0;(count+63)/64]));
                    mask[row/64]|=1u64<<(row%64);
                }
                for (k,(row,mask)) in masks{visit(k,row,Selection::from_mask(count,&mask))?;}
            }
            Ok(())
        })?;
        let rows=states.into_values().map(|state|{
            output.iter().map(|o|Ok(match *o{
                Output::Group(i)=>state.keys[i].clone(),
                Output::Basic(i)=>Value::from(state.native[i]),
                Output::Avg(i,j)=>{
                    match (state.native[i],state.native[j]){
                        (_,AggregateValue::Count(0))=>Value::Null,
                        (AggregateValue::Integer(Some(sum)),AggregateValue::Count(n))=>Value::float(crate::numeric::wide_count_mean(sum,n).ok_or(QueryError::Overflow)?),
                        _=>return Err(QueryError::InvalidBindings),
                    }
                }
                Output::Stat(kind,i)=>{
                    let p=&state.pairs[i];
                    if kind==Statistic::Count{Value::Count(p.count)}else{p.value(kind).map_or(Value::Null,Value::float)}
                }
            })).collect::<Result<Vec<_>,QueryError>>()
        }).collect::<Result<Vec<_>,QueryError>>()?;
        finish_rows(rows,headings,&order,s.offset,s.limit,self.limits.max_result_rows)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn rows(r:ResultSet)->Vec<Vec<Value>>{let ResultSet::Rows{rows,..}=r else{panic!("rows")};rows}
    #[test]
    fn groups_filtered_pairs_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(g BIGINT,x BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,1,3),(2,10,20),(1,2,5),(2,NULL,30),(1,3,NULL),(NULL,4,9),(1,99,99)").unwrap();
        let r=rows(db.execute("SELECT g,count(*),regr_count(y,x),var_pop(x),covar_pop(y,x),regr_slope(y,x),sum(x) FROM t WHERE x<50 OR x IS NULL GROUP BY g ORDER BY g NULLS LAST").unwrap());
        assert_eq!(r.len(),3);
        assert_eq!(r[0][0],Value::Integer(1));assert_eq!(r[0][1],Value::Count(3));assert_eq!(r[0][2],Value::Count(2));
        assert!((r[0][3].as_float().unwrap()-2.0/3.0).abs()<1e-12);
        assert_eq!(r[0][4],Value::float(0.5));assert_eq!(r[0][5],Value::float(2.0));assert_eq!(r[0][6],Value::Integer(6));
        assert_eq!(r[1][2],Value::Count(1));assert_eq!(r[2][0],Value::Null);
        db.execute("CREATE TABLE out AS SELECT g,var_pop(x) AS v,regr_count(y,x) AS n FROM t GROUP BY g").unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt,LogicalType::Double,LogicalType::BigInt][..]));
        let empty=rows(db.execute("SELECT var_pop(x),regr_count(y,x),count(*) FROM t WHERE x>1000").unwrap());
        assert_eq!(empty,vec![vec![Value::Null,Value::Count(0),Value::Count(0)]]);
    }
    #[test]
    fn affine_masked_series_and_native_aggregate_mix(){
        let mut db=Database::default();
        let r=rows(db.execute("SELECT var_pop(x),regr_sxx(x,n),regr_syy(x,n),covar_pop(x,n),sum(x),count(*) FROM range(0,10000,2) WITH ORDINALITY AS r(x,n) WHERE x>=20 AND x<30").unwrap());
        for (i,want) in [(0,8.0),(1,2.5),(2,10.0),(3,4.0)]{assert!((r[0][i].as_float().unwrap()-want).abs()<1e-12);}
        assert_eq!(r[0][4],Value::Integer(120));assert_eq!(r[0][5],Value::Count(5));
    }
}


#[cfg(test)]
mod extended_statistical_join_tests {
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("expected rows")};
        rows
    }
    fn setup()->Database{
        let mut db=Database::default();
        for i in 0..16{
            db.execute(&format!("CREATE TABLE t{i}(k BIGINT,x BIGINT)")).unwrap();
            let values=match i{0=>"(1,1),(1,3),(1,NULL)",1=>"(1,0),(1,0)",15=>"(1,2),(1,4),(1,NULL)",_=>"(1,0)"};
            db.execute(&format!("INSERT INTO t{i} VALUES {values}")).unwrap();
        }
        db
    }
    fn chain(n:usize)->String{
        let mut from=String::from("FROM t0");
        for i in 1..n{from.push_str(&format!(" JOIN t{i} ON t{}.k=t{i}.k",i-1));}
        from
    }
    #[test]
    fn sixteen_relation_statistics_preserve_pair_validity_and_bag_multiplicity(){
        let mut db=setup();let q=chain(16);
        let sql=format!("SELECT t0.k,COUNT(*),REGR_COUNT(t15.x,t0.x),VAR_POP(t0.x),COVAR_POP(t15.x,t0.x) {q} GROUP BY t0.k ORDER BY t0.k");
        assert_eq!(rows(&mut db,&sql),vec![vec![Value::Integer(1),Value::Count(18),Value::Count(8),Value::float(1.0),Value::float(0.0)]]);
        let sql=format!("SELECT REGR_COUNT(t15.x,t0.x),VAR_POP(t0.x) {q} WHERE t0.k>9");
        assert_eq!(rows(&mut db,&sql),vec![vec![Value::Count(0),Value::Null]]);
        assert_eq!(db.catalog.len(),16);
    }
    #[test]
    fn wide_ordinary_aggregates_and_statistical_ctas_share_the_fallback(){
        let mut db=setup();let q=chain(16);
        assert_eq!(rows(&mut db,&format!("SELECT SUM(t0.x),MIN(t0.x),MAX(t0.x),COUNT(*) {q}")),
            vec![vec![Value::Integer(24),Value::Integer(1),Value::Integer(3),Value::Count(18)]]);
        db.execute(&format!("CREATE TABLE out AS SELECT REGR_COUNT(t15.x,t0.x) AS n,VAR_POP(t0.x) AS v {q}")).unwrap();
        assert_eq!(db.column_types("out"),Some(&[LogicalType::BigInt,LogicalType::Double][..]));
        assert_eq!(db.catalog.len(),17);
    }
    #[test]
    fn cross_and_ordered_statistics_use_the_projected_join_rows(){
        let mut db=setup();
        assert_eq!(rows(&mut db,"SELECT COUNT(*),REGR_COUNT(t15.x,t0.x) FROM t0 CROSS JOIN t15"),
            vec![vec![Value::Count(9),Value::Count(4)]]);
        assert_eq!(rows(&mut db,"SELECT COUNT(*),REGR_COUNT(t15.x,t0.x) FROM t0 JOIN t15 ON t0.x<t15.x"),
            vec![vec![Value::Count(3),Value::Count(3)]]);
        assert_eq!(db.catalog.len(),16);
    }
    #[test]
    fn failed_wide_aggregate_binding_does_not_leak_private_relations(){
        let mut db=setup();let q=chain(9);
        assert!(db.execute(&format!("SELECT SUM(t0.missing) {q}")).is_err());
        assert_eq!(db.catalog.len(),16);
    }
}
