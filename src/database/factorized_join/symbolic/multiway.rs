//! Exact scalar multi-input aggregation on shared equality coordinates.
//! Join tuples are represented by a Cartesian product of local profiles,
//! not enumerated. The original SQL expression retains its own type guard.
use super::*;
use crate::tensor::TensorTrain;

type MultiMonomial=Vec<Vec<usize>>;
type MultiTerms=BTreeMap<MultiMonomial,i128>;
const MAX_AXES:usize=8;
const MAX_PRODUCTS:usize=4096;
const MAX_DENSE:usize=32768;

fn put_multi(out:&mut MultiTerms,m:MultiMonomial,c:i128)->Result<(),QueryError>{
    let c=out.get(&m).copied().unwrap_or(0).checked_add(c)
        .ok_or(QueryError::UncertifiedExpression)?;
    if c==0{out.remove(&m);}else{out.insert(m,c);}
    if out.len()>MAX_TERMS{return Err(QueryError::InputFactorLimit);}
    Ok(())
}
fn combine(op:Arithmetic,a:MultiTerms,b:MultiTerms,work:&mut usize)->Result<MultiTerms,QueryError>{
    if op!=Arithmetic::Multiply{
        let mut out=a;
        for (m,c) in b{
            put_multi(&mut out,m,if op==Arithmetic::Subtract{c.checked_neg()
                .ok_or(QueryError::UncertifiedExpression)?}else{c})?;
        }
        return Ok(out);
    }
    *work=work.checked_add(a.len().checked_mul(b.len()).ok_or(QueryError::InputFactorLimit)?)
        .ok_or(QueryError::InputFactorLimit)?;
    if *work>MAX_PRODUCTS{return Err(QueryError::InputFactorLimit);}
    let mut out=MultiTerms::new();
    for (x,c) in &a{for (y,d) in &b{
        if x.iter().chain(y).map(Vec::len).sum::<usize>()>MAX_DEGREE{
            return Err(QueryError::InputFactorLimit);
        }
        let m=x.iter().zip(y).map(|(x,y)|{
            let mut m=x.clone();m.extend_from_slice(y);m.sort_unstable();m
        }).collect();
        put_multi(&mut out,m,c.checked_mul(*d).ok_or(QueryError::UncertifiedExpression)?)?;
    }}
    Ok(out)
}

struct MultiBound{guard:Guard,ty:LogicalType,terms:MultiTerms}
fn bind_multi(e:&Scalar,types:&[Vec<LogicalType>],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
    ops:&mut [Vec<LocalOp>],lanes:&mut [BTreeSet<usize>],sum:bool,work:&mut usize)
    ->Result<MultiBound,DatabaseError>
{
    Ok(match e{
        Scalar::Column(n)=>{
            let c=bind(n)?;let ty=types[c.relation][c.column];
            if !ty.signed(){return Err(error("multiway symbolic arithmetic requires signed integer columns"));}
            let lane=wide::start(&types[c.relation],c.column);
            lanes[c.relation].insert(lane);
            let min=statistic(&mut ops[c.relation],Agg::Min,c.column);
            let max=statistic(&mut ops[c.relation],Agg::Max,c.column);
            let mut terms=MultiTerms::new();
            if sum{
                let mut m=vec![Vec::new();types.len()];m[c.relation].push(lane);terms.insert(m,1);
            }
            MultiBound{guard:Guard::Column{side:c.relation,min,max},ty,terms}
        }
        Scalar::Literal(Some(v))=>{
            let mut terms=MultiTerms::new();
            if sum&&*v!=0{terms.insert(vec![Vec::new();types.len()],*v as i128);}
            MultiBound{guard:Guard::Literal(*v as i128),ty:LogicalType::BigInt,terms}
        }
        Scalar::Binary(op,a,b)=>{
            let mut x=bind_multi(a,types,bind,ops,lanes,sum,work)?;
            let mut y=bind_multi(b,types,bind,ops,lanes,sum,work)?;
            if let Scalar::Literal(Some(v))=a.as_ref(){
                if y.ty.accepts_literal(Some(*v as i128)){x.ty=y.ty;}
                else if y.ty!=LogicalType::BigInt{return Err(error("explicit integer CAST required"));}
            }
            if let Scalar::Literal(Some(v))=b.as_ref(){
                if x.ty.accepts_literal(Some(*v as i128)){y.ty=x.ty;}
                else if x.ty!=LogicalType::BigInt{return Err(error("explicit integer CAST required"));}
            }
            let ty=x.ty.common(y.ty).ok_or_else(||error("unsupported multiway arithmetic types"))?;
            let terms=if sum{combine(*op,x.terms,y.terms,work)?}else{MultiTerms::new()};
            MultiBound{guard:Guard::Binary(*op,ty,Box::new(x.guard),Box::new(y.guard)),ty,terms}
        }
        _=>return Err(error("multiway expressions support signed columns, non-NULL integer literals and +,-,*")),
    })
}
fn range(g:&Guard,profiles:&[&Profile])->Result<Option<(i128,i128)>,QueryError>{
    match g{
        Guard::Literal(v)=>Ok(Some((*v,*v))),
        Guard::Column{side,min,max}=>match (&profiles[*side].stats[*min],&profiles[*side].stats[*max]){
            (Value::Null,Value::Null)=>Ok(None),
            (Value::Integer(a),Value::Integer(b))=>Ok(Some((*a,*b))),
            _=>Err(QueryError::InvalidBindings),
        },
        Guard::Binary(op,ty,a,b)=>{
            // Evaluate both guards even if one side is NULL.
            let a=range(a,profiles)?;let b=range(b,profiles)?;
            let (Some((a0,a1)),Some((b0,b1)))=(a,b)else{return Ok(None);};
            let mut lo=i128::MAX;let mut hi=i128::MIN;
            for x in [a0,a1]{for y in [b0,b1]{
                let z=arithmetic(*op,x,y).map_err(|_|QueryError::UncertifiedExpression)?;
                lo=lo.min(z);hi=hi.max(z);
            }}
            let (min,max)=ty.logical_bounds().ok_or(QueryError::InvalidBindings)?;
            if lo<min||hi>max{return Err(QueryError::UncertifiedExpression);}
            Ok(Some((lo,hi)))
        }
    }
}

struct MultiTerm{coefficient:i128,indices:Vec<usize>}
fn tensor_plan(shape:&[usize],terms:&[MultiTerm])->Option<TensorTrain>{
    if terms.len()<2{return None;}
    let cells=shape.iter().try_fold(1usize,|n,&d|n.checked_mul(d))?;
    if cells>MAX_DENSE||cells==0{return None;}
    let mut dense=vec![0i128;cells];
    for t in terms{
        let flat=t.indices.iter().zip(shape).try_fold(0usize,|n,(&i,&d)|
            n.checked_mul(d)?.checked_add(i))?;
        let cell=dense.get_mut(flat)?;*cell=cell.checked_add(t.coefficient)?;
    }
    let train=TensorTrain::try_compress(shape,&dense)?;
    // Compare the retained core arithmetic to the sparse term path,
    // not merely against a dense tensor we would otherwise never build.
    let sparse=terms.len().checked_mul(shape.len())?;
    let ranks=train.ranks();
    let bonds=ranks.windows(2).try_fold(0usize,|n,p|n.checked_add(p[0].checked_mul(p[1])?))?;
    if train.coefficient_count().checked_add(bonds)?<sparse{Some(train)}else{None}
}

enum MultiOp{
    Star,
    Expression{kind:Agg,guard:Guard,slots:Vec<usize>,terms:Vec<MultiTerm>,tensor:Option<TensorTrain>},
}
impl MultiOp{
    fn bind(kind:Agg,e:&Scalar,types:&[Vec<LogicalType>],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
        ops:&mut [Vec<LocalOp>],specs:&mut [Vec<MomentSpec>])->Result<Self,DatabaseError>
    {
        if !matches!(kind,Agg::Sum|Agg::Count){return Err(error("multiway algebraic joins support SUM and COUNT"));}
        let mut lanes=vec![BTreeSet::new();types.len()];
        let mut work=0usize;
        // First bind the original SQL semantics independently of either
        // representation, so simplification cannot erase strict validity
        // or any scalar overflow guard.
        let bound=bind_multi(e,types,bind,ops,&mut lanes,false,&mut work)?;
        let structural=if kind==Agg::Sum{separated::compile_multi(e,types,bind).ok()}else{None};
        let (local,terms)=if let Some((programs,terms))=structural{
            let local:Vec<_>=programs.into_iter().enumerate().map(|(s,program)|MomentSpec{
                lanes:lanes[s].iter().copied().collect(),
                monomials:Vec::new(),program:Some(program),
            }).collect();
            let terms:Vec<_>=terms.into_iter().map(|(coefficient,indices)|MultiTerm{
                coefficient,indices,
            }).collect();
            (local,terms)
        }else{
            // The original bounded polynomial path is retained for
            // expressions where structural compilation cannot succeed.
            let polynomial=if kind==Agg::Sum{
                bind_multi(e,types,bind,ops,&mut lanes,true,&mut work)?.terms
            }else{MultiTerms::new()};
            let local:Vec<MomentSpec>=(0..types.len()).map(|s|MomentSpec{
                lanes:lanes[s].iter().copied().collect(),
                monomials:polynomial.keys().map(|m|m[s].clone()).collect::<BTreeSet<_>>().into_iter().collect(),
                program:None,
            }).collect();
            let terms:Vec<_>=polynomial.into_iter().map(|(m,coefficient)|MultiTerm{
                coefficient,indices:m.iter().enumerate().map(|(s,m)|
                    local[s].monomials.binary_search(m).expect("bound multiway moment")).collect(),
            }).collect();
            (local,terms)
        };
        let shape:Vec<_>=local.iter().map(|s|s.slots()-1).collect();
        let tensor=tensor_plan(&shape,&terms);
        let mut slots=Vec::with_capacity(types.len());
        for (s,spec) in local.into_iter().enumerate(){
            let slot=if let Some(i)=specs[s].iter().position(|v|v==&spec){i}else{
                let i=specs[s].len();specs[s].push(spec);i
            };
            validate_slots(&specs[s],1)?;slots.push(slot);
        }
        Ok(Self::Expression{kind,guard:bound.guard,slots,terms,tensor})
    }
    fn merge(&self,dst:&mut Value,profiles:&[&Profile])->Result<(),QueryError>{
        match self{
            Self::Star=>add_count(dst,profiles.iter().try_fold(1u128,|n,p|product(n,p.n))?),
            Self::Expression{kind,guard,slots,terms,tensor}=>{
                range(guard,profiles)?;
                let moments:Vec<_>=profiles.iter().zip(slots).map(|(p,&s)|&p.moments[s]).collect();
                if moments.iter().any(|m|m.n==0){return Ok(());}
                if *kind==Agg::Count{
                    return add_count(dst,moments.iter().try_fold(1u128,|n,m|product(n,m.n))?);
                }
                // Tensor contraction is optional. On checked arithmetic
                // failure retry the original exact sparse representation.
                let compressed=tensor.as_ref().and_then(|train|{
                    let obs:Vec<Vec<i128>>=moments.iter().map(|m|
                        m.sums.iter().copied().collect::<Option<Vec<_>>>()).collect::<Option<Vec<_>>>()?;
                    let refs:Vec<&[i128]>=obs.iter().map(Vec::as_slice).collect();
                    train.contract(&refs)
                });
                let total=if let Some(v)=compressed{v}else{
                    let mut total=0i128;
                    for t in terms{
                        let delta=t.indices.iter().enumerate().try_fold(t.coefficient,|v,(s,&i)|
                            v.checked_mul(moments[s].sums[i]?)).ok_or(QueryError::UncertifiedExpression)?;
                        total=total.checked_add(delta).ok_or(QueryError::UncertifiedExpression)?;
                    }
                    total
                };
                weighted(dst,Agg::Sum,&Value::Integer(total),1)
            }
        }
    }
}

// Every equality component must have exactly one physical coordinate
// from every relation. Hence equality across components is equivalent
// to one common composite key, with no residual ON condition ignored.
fn common_keys(n:usize,equalities:&[(ColumnRef,ColumnRef)],recodes:&KeyRecodes)
    ->Result<Vec<Vec<(usize,Option<Arc<[i64]>>)>>,DatabaseError>
{
    let mut graph=BTreeMap::<ColumnRef,Vec<ColumnRef>>::new();
    for &(a,b) in equalities{
        if a.relation>=n||b.relation>=n||a.relation==b.relation{
            return Err(error("multiway tensor joins require shared cross-input equality coordinates"));
        }
        graph.entry(a).or_default().push(b);graph.entry(b).or_default().push(a);
    }
    if graph.is_empty(){return Err(error("missing multiway join keys"));}
    let mut seen=BTreeSet::new();let mut keys=vec![Vec::new();n];
    for &start in graph.keys(){
        if seen.contains(&start){continue;}
        let mut stack=vec![start];let mut component=vec![None;n];
        while let Some(c)=stack.pop(){
            if !seen.insert(c){continue;}
            if component[c.relation].replace(c).is_some(){
                return Err(error("multiple columns per relation in a multiway equality class"));
            }
            stack.extend(graph[&c].iter().copied());
        }
        for (s,c) in component.into_iter().enumerate(){
            let c=c.ok_or_else(||error("multiway tensor join requires a common key across every input"))?;
            keys[s].push((c.column,recodes.get(&c).cloned()));
        }
    }
    Ok(keys)
}

pub(in crate::database::factorized_join) fn select(db:&Database,s:&Select,domains:&[Vec<LogicalType>],
    dictionaries:&[Dictionary],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
    filters:&[Option<Predicate>],equalities:&[(ColumnRef,ColumnRef)],recodes:&KeyRecodes)
    ->Result<ResultSet,DatabaseError>
{
    let n=domains.len();
    if !(3..=MAX_AXES).contains(&n)||!s.groups.is_empty()||s.joins.iter().any(|j|*j!=JoinType::Inner){
        return Err(error("multiway tensor aggregation requires 3–8 inner inputs and no GROUP BY"));
    }
    let keys=common_keys(n,equalities,recodes)?;
    let mut ops=vec![Vec::new();n];let mut specs=vec![Vec::new();n];
    let mut plans=Vec::new();let mut headings=Vec::new();let mut values=Vec::new();
    for (item,alias) in s.items.iter().zip(&s.aliases){
        let (kind,plan,label)=match item{
            Item::Aggregate(Agg::Count,None)=>(Agg::Count,MultiOp::Star,"count(*)".to_string()),
            Item::Aggregate(a,Some(name))=>{
                let e=Scalar::Column(name.clone());
                let label=if *a==Agg::Count{"count"}else{"sum"};
                (*a,MultiOp::bind(*a,&e,domains,bind,&mut ops,&mut specs)?,
                    format!("{label}({})",name.column))
            }
            Item::AggregateExpression(a,e)=>{
                let label=if *a==Agg::Count{"count"}else{"sum"};
                (*a,MultiOp::bind(*a,e,domains,bind,&mut ops,&mut specs)?,
                    format!("{label}({})",e.label()))
            }
            _=>return Err(error("multiway algebraic join requires scalar SUM or COUNT outputs")),
        };
        plans.push(plan);headings.push(alias.clone().unwrap_or(label));values.push(initial(kind));
    }
    let order=bind_order(&s.order,&headings,|_|Err(error("ORDER BY must reference the aggregate output")))?;
    if db.limits.max_groups==0{return Err(QueryError::GroupLimit.into());}
    let mut sides=Vec::with_capacity(n);
    let mut remaining=db.limits.max_factor_rows;
    for i in 0..n{
        let mut table=db.catalog[&s.relations[i].table].table.query_view(cache_limit())?;
        let side=collect(&mut table,&domains[i],&dictionaries[i],filters[i].as_ref(),&keys[i],
            &[],&ops[i],&specs[i],false,remaining)?;
        remaining=remaining.checked_sub(side.profiles.len()).ok_or(QueryError::InputFactorLimit)?;
        sides.push(side);
    }
    let anchor=(0..n).min_by_key(|&i|sides[i].profiles.len()).expect("multiway inputs");
    let empty:GroupKey=Vec::new();
    for k in sides[anchor].profiles.keys(){
        if k.is_none(){continue;}
        let profiles:Option<Vec<&Profile>>=sides.iter().map(|side|
            side.profiles.get(k)?.get(&empty)).collect();
        if let Some(profiles)=profiles{
            for (p,v) in plans.iter().zip(&mut values){p.merge(v,&profiles)?;}
        }
    }
    finish_rows(vec![values],headings,&order,s.offset,s.limit,db.limits.max_result_rows)
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn tensor_is_selected_for_dense_rank_one_terms(){
        let terms:Vec<_>=(0..27).map(|i|MultiTerm{coefficient:1,indices:vec![i/9,(i/3)%3,i%3]}).collect();
        let t=tensor_plan(&[3,3,3],&terms).unwrap();
        assert_eq!(t.ranks(),vec![1,1,1,1]);
        assert_eq!(t.contract(&[&[1,2,3],&[4,5,6],&[7,8,9]]),Some(2160));
    }
    #[test]
    fn sql_multiway_sum_count_and_null(){
        let mut db=Database::new(Limits::default());
        for table in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {table} (k BIGINT,x BIGINT,y BIGINT)")).unwrap();
        }
        db.execute("INSERT INTO a VALUES (1,2,3),(1,4,5),(1,NULL,9),(2,9,9),(NULL,1,1)").unwrap();
        db.execute("INSERT INTO b VALUES (1,3,1),(1,2,2),(3,1,1)").unwrap();
        db.execute("INSERT INTO c VALUES (1,1,2),(1,2,3),(NULL,4,5)").unwrap();
        let q="SELECT SUM((a.x+a.y)*(b.x+b.y)*(c.x+c.y)) AS s, COUNT(a.x*b.x*c.x), COUNT(*) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(896),Value::Count(8),Value::Count(12)]]);
        let q="SELECT SUM(a.x-a.x), COUNT(a.x-a.x) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k WHERE b.k=99";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Null,Value::Count(0)]]);
    }
    #[test]
    fn large_logical_join_under_three_profile_budget(){
        let mut limits=Limits::default();limits.max_factor_rows=3;
        let mut db=Database::new(limits);
        for table in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {table} (k BIGINT,x BIGINT,y BIGINT)")).unwrap();
            let rows=(0..20).map(|_|"(1,2,3)").collect::<Vec<_>>().join(",");
            db.execute(&format!("INSERT INTO {table} VALUES {rows}")).unwrap();
        }
        let q="SELECT SUM((a.x+a.y)*(b.x+b.y)*(c.x+c.y)), COUNT(*) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1_000_000),Value::Count(8_000)]]);
        let q="SELECT SUM(a.x-a.x), COUNT(a.x-a.x) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(0),Value::Count(8_000)]]);
    }
    #[test]
    fn high_degree_local_dags_without_polynomial_expansion(){
        let mut db=Database::new(Limits::default());
        for table in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {table} (k BIGINT,x BIGINT,y BIGINT)")).unwrap();
            db.execute(&format!("INSERT INTO {table} VALUES (1,1,1),(1,2,1),(1,NULL,1)")).unwrap();
        }
        let local=|t:&str|std::iter::repeat(format!("({t}.x+{t}.y)")).take(4)
            .collect::<Vec<_>>().join("*");
        let e=["a","b","c"].iter().map(|t|format!("({})",local(t))).collect::<Vec<_>>().join("*");
        let q=format!("SELECT SUM({e}), COUNT({e}) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k");
        let ResultSet::Rows{rows,..}=db.execute(&q).unwrap()else{panic!("expected rows")};
        // Each local valid sum is 2^4+3^4=97. Formal degree=12.
        assert_eq!(rows,vec![vec![Value::Integer(912673),Value::Count(8)]]);
    }
    #[test]
    fn mixed_structural_grouping_and_original_nulls(){
        let mut db=Database::new(Limits::default());
        for table in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {table} (k BIGINT,x BIGINT,y BIGINT)")).unwrap();
        }
        db.execute("INSERT INTO a VALUES (1,2,3),(1,4,5),(1,NULL,9)").unwrap();
        db.execute("INSERT INTO b VALUES (1,3,1),(1,2,2)").unwrap();
        db.execute("INSERT INTO c VALUES (1,1,2),(1,2,3)").unwrap();
        let join="FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k";
        let q=format!("SELECT SUM((a.x*b.x+a.y*b.x)*c.x), SUM((a.x*b.x-a.x*b.x)*c.x), COUNT((a.x*b.x-a.x*b.x)*c.x) {join}");
        let ResultSet::Rows{rows,..}=db.execute(&q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(210),Value::Integer(0),Value::Count(8)]]);
    }
    #[test]
    fn independent_sums_never_construct_dense_expansion(){
        let mut db=Database::new(Limits::default());
        for t in ["a","b","c","d","e"]{
            db.execute(&format!("CREATE TABLE {t} (k BIGINT,x BIGINT,y BIGINT,z BIGINT,w BIGINT)")).unwrap();
            db.execute(&format!("INSERT INTO {t} VALUES (1,1,2,3,4),(1,1,1,1,1)")).unwrap();
        }
        let q="SELECT SUM((a.x+a.y+a.z+a.w)*(b.x+b.y+b.z+b.w)*(c.x+c.y+c.z+c.w)*(d.x+d.y+d.z+d.w)*(e.x+e.y+e.z+e.w)) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k JOIN d ON c.k=d.k JOIN e ON d.k=e.k";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        // 4^5 formal monomials, one separated term, five local sums.
        assert_eq!(rows,vec![vec![Value::Integer(537824)]]);
    }
    #[test]
    fn rejects_nonshared_join_coordinates(){
        let a=ColumnRef{relation:0,column:0};let b=ColumnRef{relation:1,column:0};
        let b2=ColumnRef{relation:1,column:1};let c=ColumnRef{relation:2,column:0};
        assert!(common_keys(3,&[(a,b),(b2,c)],&KeyRecodes::new()).is_err());
    }
}
