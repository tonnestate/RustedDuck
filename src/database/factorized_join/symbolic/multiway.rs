//! Exact scalar multi-input aggregation on shared equality coordinates.
//! Join tuples are represented by a Cartesian product of local profiles,
//! not enumerated. The original SQL expression retains its own type guard.
use super::*;
use crate::tensor::TensorTrain;
use crate::{Factor,Key,Semiring,Var};
mod interface;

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


const REACHABLE_BATCH:usize=32;
const MAX_REACHABLE_PRODUCTS:usize=8192;

#[derive(Clone)]
struct ReachableTerm{coefficient:i128,indices:Vec<usize>}
struct ReachablePlan{
    // One vector per matched key and input. For reduced axes these are
    // integer basis coordinates, not the original observation values.
    coordinates:Vec<Vec<Vec<i128>>>,
    terms:Vec<ReachableTerm>,
}
impl ReachablePlan{
    fn contract(&self,row:usize)->Option<i128>{
        let mut total=0i128;
        for t in &self.terms{
            let value=t.indices.iter().enumerate().try_fold(t.coefficient,|v,(s,&i)|
                v.checked_mul(*self.coordinates.get(s)?.get(row)?.get(i)?))?;
            total=total.checked_add(value)?;
        }
        Some(total)
    }
}

// For an actual batch of reachable observation vectors M_s, certify
// M_s = A_s B_s using the integer rank kernel. Pull B_s back into the
// sparse coefficient tensor; the runtime then contracts A_s instead.
// The identity is exact on this batch only, not on all future inputs.
fn reachable_plan(mut coordinates:Vec<Vec<Vec<i128>>>,original:&[MultiTerm],
    original_tensor:Option<&TensorTrain>)->Option<ReachablePlan>
{
    let axes=coordinates.len();
    let rows=coordinates.first()?.len();
    if !(3..=MAX_AXES).contains(&axes)||!(4..=REACHABLE_BATCH).contains(&rows)||
        original.len()<4{return None;}
    if coordinates.iter().any(|m|m.len()!=rows||m.first().map_or(true,|r|
        r.is_empty()||r.len()>crate::tensor::MAX_DIM)||m.iter().any(|r|r.len()!=m[0].len())){
        return None;
    }
    let sparse_cost=original.len().checked_mul(axes)?;
    let old_cost=if let Some(t)=original_tensor{
        let bonds=t.ranks().windows(2).try_fold(0usize,|n,p|n.checked_add(p[0].checked_mul(p[1])?))?;
        sparse_cost.min(t.coefficient_count().checked_add(bonds)?)
    }else{sparse_cost};
    let budget=rows.checked_mul(old_cost)?;
    let mut setup=coordinates.iter().try_fold(0usize,|n,m|
        n.checked_add(rows.checked_mul(m[0].len())?))?;
    if setup>=budget{return None;}
    let mut terms=BTreeMap::<Vec<usize>,i128>::new();
    for t in original{
        if t.indices.len()!=axes||t.indices.iter().enumerate().any(|(s,&i)|i>=coordinates[s][0].len()){
            return None;
        }
        let c=terms.get(&t.indices).copied().unwrap_or(0).checked_add(t.coefficient)?;
        if c==0{terms.remove(&t.indices);}else{terms.insert(t.indices.clone(),c);}
    }
    let mut changed=false;
    let mut products=0usize;
    for axis in 0..axes{
        if terms.is_empty(){break;}
        let width=coordinates[axis][0].len();
        if width<=1{continue;}
        // This factorization checks every coefficient of every actual
        // observed vector. No random projection or sampled certificate.
        let (a,b,work)=crate::tensor::factor_costed(&coordinates[axis])?;
        setup=setup.checked_add(work)?;
        if setup>=budget{return None;}
        let rank=b.len();
        if rank>=width{continue;}
        let work=terms.len().checked_mul(rank)?;
        products=products.checked_add(work)?;
        setup=setup.checked_add(work)?;
        if products>MAX_REACHABLE_PRODUCTS||setup>=budget{return None;}
        let mut reduced=BTreeMap::<Vec<usize>,i128>::new();
        for (indices,c) in terms{
            for (j,basis) in b.iter().enumerate(){
                let delta=c.checked_mul(basis[indices[axis]])?;
                if delta==0{continue;}
                let mut key=indices.clone();key[axis]=j;
                let next=reduced.get(&key).copied().unwrap_or(0).checked_add(delta)?;
                if next==0{reduced.remove(&key);}else{reduced.insert(key,next);}
                if reduced.len()>MAX_TERMS{return None;}
            }
        }
        coordinates[axis]=a;terms=reduced;changed=true;
    }
    // Require fewer per-key contractions and enough estimated savings
    // to repay basis discovery and coefficient substitution in this batch.
    // These are arithmetic counts, not measured execution times.
    let new_cost=terms.len().checked_mul(axes)?;
    if !changed||new_cost>=old_cost||setup.checked_add(rows.checked_mul(new_cost)?)?>=budget{
        return None;
    }
    Some(ReachablePlan{coordinates,terms:terms.into_iter().map(|(indices,coefficient)|
        ReachableTerm{coefficient,indices}).collect()})
}

// A mean observes both channels of a single strict expression.
// Its moment support is identical for numerator and denominator.
struct MultiState{value:Value,valid:u128}
impl MultiState{
    fn new(kind:Agg)->Self{Self{value:initial(kind),valid:0}}
    fn finish(self,plan:&MultiOp)->Result<Value,QueryError>{
        if matches!(plan,MultiOp::Expression{kind:Agg::Avg,..}){
            finish_avg(&self.value,&Value::Count(self.valid))
        }else{Ok(self.value)}
    }
}
enum MultiOp{
    Star,
    Expression{kind:Agg,guard:Guard,slots:Vec<usize>,terms:Vec<MultiTerm>,tensor:Option<TensorTrain>},
}
impl MultiOp{
    fn bind(kind:Agg,e:&Scalar,types:&[Vec<LogicalType>],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
        ops:&mut [Vec<LocalOp>],specs:&mut [Vec<MomentSpec>],eliminate:bool,applied:&mut bool)->Result<Self,DatabaseError>
    {
        if !matches!(kind,Agg::Sum|Agg::Count|Agg::Avg){return Err(error("multiway algebraic joins support SUM, COUNT and AVG"));}
        let mut lanes=vec![BTreeSet::new();types.len()];
        let mut work=0usize;
        // First bind the original SQL semantics independently of either
        // representation, so simplification cannot erase strict validity
        // or any scalar overflow guard.
        let bound=bind_multi(e,types,bind,ops,&mut lanes,false,&mut work)?;
        let structural=if matches!(kind,Agg::Sum|Agg::Avg){
            let optimized=if eliminate{
                separated::compile_multi_with_elimination(e,types,bind,true).ok()
            }else{None};
            // Recursive discovery may spend DAG capacity on intermediate
            // interfaces. A failed trial must not skip the previously
            // supported structural plan and jump straight to polynomials.
            optimized.or_else(||separated::compile_multi(e,types,bind).ok().map(|(p,t)|(p,t,false)))
        }else{None};
        let (local,terms)=if let Some((programs,terms,reduced))=structural{
            *applied|=reduced;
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
            let polynomial=if matches!(kind,Agg::Sum|Agg::Avg){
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
    fn merge_batch(&self,dst:&mut MultiState,batch:&[Vec<&Profile>])->Result<(),QueryError>{
        let reduced=if let Self::Expression{kind:Agg::Sum|Agg::Avg,slots,terms,tensor,..}=self{
            // Original masks and guards are intentionally not reduced.
            // Any missing (overflowed) moment disables speculation.
            if batch.len()>=4&&terms.len()>=4&&slots.iter().enumerate().all(|(s,&slot)|{
                let width=batch[0][s].moments[slot].sums.len();
                width>0&&width<=crate::tensor::MAX_DIM
            }){
                let coordinates=(0..slots.len()).map(|s|batch.iter().map(|p|
                    p[s].moments[slots[s]].sums.iter().copied().collect::<Option<Vec<_>>>())
                    .collect::<Option<Vec<_>>>()).collect::<Option<Vec<_>>>();
                coordinates.and_then(|m|reachable_plan(m,terms,tensor.as_ref()))
            }else{None}
        }else{None};
        for (row,profiles) in batch.iter().enumerate(){
            let value=reduced.as_ref().and_then(|p|p.contract(row));
            self.merge(dst,profiles,value)?;
        }
        Ok(())
    }
    fn merge(&self,dst:&mut MultiState,profiles:&[&Profile],reachable:Option<i128>)->Result<(),QueryError>{
        match self{
            Self::Star=>add_count(&mut dst.value,profiles.iter().try_fold(1u128,|n,p|product(n,p.n))?),
            Self::Expression{kind,guard,slots,terms,tensor}=>{
                range(guard,profiles)?;
                let moments:Vec<_>=profiles.iter().zip(slots).map(|(p,&s)|&p.moments[s]).collect();
                if moments.iter().any(|m|m.n==0){return Ok(());}
                if *kind==Agg::Count{
                    return add_count(&mut dst.value,moments.iter().try_fold(1u128,|n,m|product(n,m.n))?);
                }
                let valid=if *kind==Agg::Avg{
                    Some(moments.iter().try_fold(1u128,|n,m|product(n,m.n))?)
                }else{None};
                // Tensor contraction is optional. On checked arithmetic
                // failure retry the original exact sparse representation.
                let compressed=reachable.or_else(||tensor.as_ref().and_then(|train|{
                    let obs:Vec<Vec<i128>>=moments.iter().map(|m|
                        m.sums.iter().copied().collect::<Option<Vec<_>>>()).collect::<Option<Vec<_>>>()?;
                    let refs:Vec<&[i128]>=obs.iter().map(Vec::as_slice).collect();
                    train.contract(&refs)
                }));
                let total=if let Some(v)=compressed{v}else{
                    let mut total=0i128;
                    for t in terms{
                        let delta=t.indices.iter().enumerate().try_fold(t.coefficient,|v,(s,&i)|
                            v.checked_mul(moments[s].sums[i]?)).ok_or(QueryError::UncertifiedExpression)?;
                        total=total.checked_add(delta).ok_or(QueryError::UncertifiedExpression)?;
                    }
                    total
                };
                weighted(&mut dst.value,Agg::Sum,&Value::Integer(total),1)?;
                if let Some(n)=valid{dst.valid=checked_add(dst.valid,n)?;}
                Ok(())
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

// Arbitrary equality classes may occur in only a subset of inputs or
// contain several columns of one input. Each local factor is keyed by
// its own class scope, not by an artificial global composite key.
struct GraphLayout{
    keys:Vec<Vec<(usize,Option<Arc<[i64]>>)>>,
    classes:Vec<Vec<Var>>,
}
fn graph_layout(n:usize,equalities:&[(ColumnRef,ColumnRef)],recodes:&KeyRecodes)
    ->Result<GraphLayout,DatabaseError>
{
    let mut graph=BTreeMap::<ColumnRef,Vec<ColumnRef>>::new();
    for &(a,b) in equalities{
        if a.relation>=n||b.relation>=n{return Err(QueryError::InvalidBindings.into());}
        graph.entry(a).or_default().push(b);graph.entry(b).or_default().push(a);
    }
    if graph.is_empty(){return Err(error("missing multiway join keys"));}
    let mut seen=BTreeSet::new();
    let mut layout=GraphLayout{keys:vec![Vec::new();n],classes:vec![Vec::new();n]};
    let mut var=0u32;
    for &start in graph.keys(){
        if seen.contains(&start){continue;}
        let mut stack=vec![start];let mut component=BTreeSet::new();
        while let Some(c)=stack.pop(){
            if !seen.insert(c){continue;}
            component.insert(c);stack.extend(graph[&c].iter().copied());
        }
        for c in component{
            layout.keys[c.relation].push((c.column,recodes.get(&c).cloned()));
            layout.classes[c.relation].push(var);
        }
        var=var.checked_add(1).ok_or(QueryError::Overflow)?;
    }
    Ok(layout)
}
struct GraphInput<'a>{
    scope:Vec<Var>,
    rows:Vec<(Vec<Key>,&'a Profile)>,
}
fn project_graph_key(key:&[i64],classes:&[Var],width:usize)->Result<Option<Vec<Key>>,QueryError>{
    if key.len()!=classes.len(){return Err(QueryError::InvalidBindings);}
    let mut projected=Vec::with_capacity(width);
    let mut last=None;
    for (&var,&value) in classes.iter().zip(key){
        if let Some((previous,old))=last{
            if previous==var{
                if old!=value{return Ok(None);}
                continue;
            }
        }
        last=Some((var,value));projected.push(crate::query::encode_i64(value));
    }
    Ok(Some(projected))
}
fn graph_inputs<'a>(sides:&'a [Side],layout:&GraphLayout)->Result<Vec<GraphInput<'a>>,QueryError>{
    let empty=GroupKey::new();
    sides.iter().zip(&layout.classes).map(|(side,classes)|{
        let scope:Vec<_>=classes.iter().copied().collect::<BTreeSet<_>>().into_iter().collect();
        let mut rows=Vec::new();
        for (key,bucket) in &side.profiles{
            let Some(key)=key else{continue;};
            let Some(projected)=project_graph_key(key,classes,scope.len())?else{continue;};
            rows.push((projected,bucket.get(&empty).ok_or(QueryError::InvalidBindings)?));
        }
        Ok(GraphInput{scope,rows})
    }).collect()
}

// The signed SUM weight is intentionally not advertised as a natural
// weight; count-only natural quotient optimizations must not use it.
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
struct SignedWeight(i128);
impl Semiring for SignedWeight{
    fn zero()->Self{Self(0)}
    fn one()->Self{Self(1)}
    fn add(&self,rhs:&Self)->Result<Self,crate::Error>{
        self.0.checked_add(rhs.0).map(Self).ok_or(crate::Error::Overflow)
    }
    fn mul(&self,rhs:&Self)->Result<Self,crate::Error>{
        self.0.checked_mul(rhs.0).map(Self).ok_or(crate::Error::Overflow)
    }
}
// The natural validity channel must not admit negative coordinates.
// The signed SUM channel permits them, but neither conversion rounds.
trait GraphWeight:Semiring{
    fn to_integer(&self)->Option<i128>;
    fn from_integer(value:i128)->Option<Self>;
}
impl GraphWeight for u128{
    fn to_integer(&self)->Option<i128>{i128::try_from(*self).ok()}
    fn from_integer(value:i128)->Option<Self>{u128::try_from(value).ok()}
}
impl GraphWeight for SignedWeight{
    fn to_integer(&self)->Option<i128>{Some(self.0)}
    fn from_integer(value:i128)->Option<Self>{Some(Self(value))}
}
const MAX_GRAPH_WORK:usize=8_388_608;
fn graph_charge(work:&mut usize,cost:usize)->Result<(),QueryError>{
    *work=work.checked_sub(cost).ok_or(QueryError::InputFactorLimit)?;Ok(())
}
fn graph_contract<S:GraphWeight>(inputs:&[&GraphInput<'_>],limit:usize,work:&mut usize,
    mut weight:impl FnMut(usize,&Profile)->Result<S,QueryError>)->Result<S,QueryError>
{
    let mut factors=Vec::with_capacity(inputs.len());
    for (s,input) in inputs.iter().enumerate(){
        graph_charge(work,input.rows.len().saturating_mul(input.scope.len().saturating_add(1)))?;
        let rows=input.rows.iter().map(|(k,p)|Ok((k.clone(),weight(s,p)?)))
            .collect::<Result<Vec<_>,QueryError>>()?;
        factors.push(Factor::new(input.scope.clone(),rows)?);
    }
    // Keep the acyclic fast path. For a cyclic graph, try a certified
    // reduced rank coordinate and then ordinary feedback conditioning
    // before applying the conservative Cartesian fallback cap.
    if let Some(v)=crate::forest::count_generic(&factors)?{return Ok(v);}
    let bound=factors.iter().try_fold(1usize,|n,f|n.checked_mul(f.rows().len()));
    let scope=factors.iter().map(|f|f.scope().len()).sum::<usize>();
    let fallback=bound.filter(|&n|n<=limit).and_then(|n|n.checked_mul(scope.saturating_add(1)));
    // Reserve the already-admissible ordinary contraction's work before
    // trying an optional rewrite. Count failed discovery as real work.
    // If the original cap disallows execution, the full remaining
    // allowance can instead be used to find a certified separator.
    let mut optional=match fallback{
        Some(cost) if cost<=*work=>work.saturating_sub(cost).min(cost),
        _=>*work,
    };
    let before=optional;
    let ranked=crate::separator::count_ranked(&factors,&mut optional,S::to_integer,S::from_integer);
    let result=match ranked{
        Ok(None)|Err(crate::Error::Overflow)=>crate::separator::count_weighted(&factors,None,&mut optional),
        other=>other,
    };
    let result=match result{
        Ok(None)|Err(crate::Error::Overflow)=>crate::separator::count_network(
            &factors,&mut optional,S::to_integer,S::from_integer),
        other=>other,
    };
    let result=match result{
        Ok(None)|Err(crate::Error::Overflow)=>crate::separator::count_multi(&factors,&mut optional),
        other=>other,
    };
    *work-=before-optional;
    match result{
        Ok(Some(v))=>return Ok(v),
        Ok(None)|Err(crate::Error::Overflow)=>{},
        Err(e)=>return Err(e.into()),
    }
    graph_charge(work,fallback.ok_or(QueryError::InputFactorLimit)?)?;
    let result=crate::evaluate_projected(factors,&[])?;
    Ok(result.rows().values().next().cloned().unwrap_or_else(S::zero))
}

// Independent conservative range certificate for a graph. Bounds
// include locally eligible but globally unmatched profiles; rejection
// is possible even for a query whose true joined values would fit.
// A successful certificate covers every actual joined tuple.
fn graph_ranges(inputs:&[&GraphInput<'_>],ops:&[Vec<LocalOp>])->Result<Vec<Profile>,QueryError>{
    inputs.iter().zip(ops).map(|(input,ops)|{
        let mut stats=ops.iter().map(|op|initial(op.kind)).collect::<Vec<_>>();
        for (_,profile) in &input.rows{
            for ((dst,op),value) in stats.iter_mut().zip(ops).zip(&profile.stats){
                weighted(dst,op.kind,value,1)?;
            }
        }
        Ok(Profile{pairs:Vec::new(),n:0,groups:Vec::new(),stats,moments:Vec::new()})
    }).collect()
}
fn graph_aggregate(plans:&[MultiOp],values:&mut [MultiState],inputs:&[&GraphInput<'_>],
    ops:&[Vec<LocalOp>],limit:usize,work:&mut usize,known_support:bool)->Result<bool,QueryError>
{
    // When existential projection already certified the group, no
    // cardinality contraction is required unless COUNT(*) observes it.
    let count=if !known_support||plans.iter().any(|p|matches!(p,MultiOp::Star)){
        let n=graph_contract(inputs,limit,work,|_,p|Ok(p.n))?;
        if n==0{return Ok(false);}
        n
    }else{0};
    if plans.is_empty(){return Ok(true);}
    let bounds=graph_ranges(inputs,ops)?;
    let refs:Vec<_>=bounds.iter().collect();
    for (plan,dst) in plans.iter().zip(values){
        match plan{
            MultiOp::Star=>dst.value=Value::Count(count),
            MultiOp::Expression{kind,guard,slots,terms,..}=>{
                range(guard,&refs)?;
                // The count channel is independent of signed sums:
                // zero from cancellation is not SQL NULL.
                let valid=graph_contract(inputs,limit,work,|s,p|Ok(p.moments[slots[s]].n))?;
                if *kind==Agg::Count{dst.value=Value::Count(valid);continue;}
                if valid==0{continue;}
                let mut total=0i128;
                for term in terms{
                    let value=graph_contract(inputs,limit,work,|s,p|{
                        let m=&p.moments[slots[s]];
                        let v=m.sums[term.indices[s]].ok_or(QueryError::UncertifiedExpression)?;
                        Ok(SignedWeight(v))
                    })?;
                    total=total.checked_add(term.coefficient.checked_mul(value.0)
                        .ok_or(QueryError::UncertifiedExpression)?).ok_or(QueryError::UncertifiedExpression)?;
                }
                dst.value=Value::Integer(total);
                if *kind==Agg::Avg{dst.valid=valid;}
            }
        }
    }
    Ok(true)
}

// GROUP BY observes only the chosen local group coordinates. Each
// partition retains the original strict masks, guards and moments.
#[derive(Clone,Copy)]
enum GroupOutput{Key(usize),Agg(usize)}
fn output_row(keys:&[Value],states:Vec<MultiState>,plans:&[MultiOp],outputs:&[GroupOutput])->Result<Vec<Value>,QueryError>{
    let values=states.into_iter().zip(plans).map(|(v,p)|v.finish(p)).collect::<Result<Vec<_>,_>>()?;
    Ok(outputs.iter().map(|o|match o{GroupOutput::Key(i)=>keys[*i].clone(),GroupOutput::Agg(i)=>values[*i].clone()}).collect())
}
fn fresh_states(kinds:&[Agg])->Vec<MultiState>{kinds.iter().copied().map(MultiState::new).collect()}

// Enumerate local profile choices, never the rows represented by
// their multiplicities. Empty axes yield no combinations.
fn choices<T>(axes:&[Vec<T>],limit:&mut usize,mut emit:impl FnMut(&[usize])->Result<(),QueryError>)->Result<(),QueryError>{
    if axes.is_empty()||axes.iter().any(Vec::is_empty){return Ok(());}
    let mut ix=vec![0;axes.len()];
    loop{
        *limit=limit.checked_sub(1).ok_or(QueryError::InputFactorLimit)?;
        emit(&ix)?;
        let mut carry=true;
        for i in (0..ix.len()).rev(){
            ix[i]+=1;
            if ix[i]<axes[i].len(){carry=false;break;}
            ix[i]=0;
        }
        if carry{return Ok(());}
    }
}

// Shared keys: admit only matching profile tuples, batch within the
// output group so reachable-coordinate certificates remain available.
fn grouped_common(sides:&[Side],plans:&[MultiOp],kinds:&[Agg],outputs:&[GroupOutput],
    max_groups:usize,limit:usize)->Result<Vec<Vec<Value>>,QueryError>
{
    let anchor=(0..sides.len()).min_by_key(|&i|sides[i].profiles.len()).ok_or(QueryError::InvalidBindings)?;
    let mut groups=BTreeMap::<Vec<GroupKey>,Vec<Vec<&Profile>>>::new();
    let mut remaining=limit;let mut work=MAX_GRAPH_WORK;
    for k in sides[anchor].profiles.keys(){
        if k.is_none(){continue;}
        let axes:Option<Vec<Vec<(&GroupKey,&Profile)>>>=sides.iter().map(|side|
            side.profiles.get(k).map(|b|b.iter().collect())).collect();
        let Some(axes)=axes else{continue;};
        choices(&axes,&mut remaining,|ix|{
            // Charge retained profile pointers, keys and output-plan
            // slots, not the logical joined tuple multiplicity.
            let cells=ix.iter().enumerate().fold(plans.len().saturating_add(ix.len()),|n,(s,&i)|
                n.saturating_add(axes[s][i].0.len()));
            graph_charge(&mut work,cells.max(1))?;
            let key=ix.iter().enumerate().map(|(s,&i)|(*axes[s][i].0).clone()).collect::<Vec<_>>();
            if !groups.contains_key(&key)&&groups.len()>=max_groups{return Err(QueryError::GroupLimit);}
            groups.entry(key).or_default().push(ix.iter().enumerate().map(|(s,&i)|axes[s][i].1).collect());
            Ok(())
        })?;
    }
    let mut rows=Vec::with_capacity(groups.len());
    for (_,batch) in groups{
        let keys=batch[0].iter().flat_map(|p|p.groups.iter().cloned()).collect::<Vec<_>>();
        let mut states=fresh_states(kinds);
        for chunk in batch.chunks(REACHABLE_BATCH){
            for (p,v) in plans.iter().zip(&mut states){p.merge_batch(v,chunk)?;}
        }
        rows.push(output_row(&keys,states,plans,outputs)?);
    }
    Ok(rows)
}

fn grouped_graph_inputs<'a>(sides:&'a [Side],layout:&GraphLayout,work:&mut usize)->Result<Vec<Vec<GraphInput<'a>>>,QueryError>{
    sides.iter().zip(&layout.classes).map(|(side,classes)|{
        let scope:Vec<_>=classes.iter().copied().collect::<BTreeSet<_>>().into_iter().collect();
        let mut partitions=BTreeMap::<&GroupKey,Vec<(Vec<Key>,&Profile)>>::new();
        for (key,bucket) in &side.profiles{
            let Some(key)=key else{continue;};
            let Some(projected)=project_graph_key(key,classes,scope.len())?else{continue;};
            for (group,profile) in bucket{
                graph_charge(work,scope.len().saturating_add(group.len()).saturating_add(1))?;
                partitions.entry(group).or_default().push((projected.clone(),profile));
            }
        }
        Ok(partitions.into_values().map(|rows|GraphInput{scope:scope.clone(),rows}).collect())
    }).collect()
}

// Exact existential projection over the Boolean semiring. These
// factors carry only join coordinates and local group IDs, not values.
// All index construction and compatible pair visits consume a shared
// work allowance; no unbounded call to evaluate_projected is needed.
// A key's presence is Boolean support, even when every numerical
// channel is zero. Empty vectors recover the Boolean-only projection.
#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
enum ChannelValue{Natural(u128),Signed(i128)}
fn channel_combine(a:ChannelValue,b:ChannelValue,multiply:bool)->Result<ChannelValue,QueryError>{
    match (a,b){
        (ChannelValue::Natural(a),ChannelValue::Natural(b))=>Ok(ChannelValue::Natural(
            (if multiply{a.checked_mul(b)}else{a.checked_add(b)}).ok_or(QueryError::Overflow)?)),
        (ChannelValue::Signed(a),ChannelValue::Signed(b))=>Ok(ChannelValue::Signed(
            (if multiply{a.checked_mul(b)}else{a.checked_add(b)}).ok_or(QueryError::UncertifiedExpression)?)),
        _=>Err(QueryError::InvalidBindings),
    }
}
// Query-local exact proportional representation: positive scale
// times a typed shared payload. A zero payload still has support;
// a Boolean-only row has no numerical payload.
fn magnitude(v:ChannelValue)->u128{
    match v{ChannelValue::Natural(n)=>n,ChannelValue::Signed(n)=>n.unsigned_abs()}
}
fn signed_magnitude(n:u128,negative:bool)->Option<i128>{
    if negative&&n==1u128<<127{return Some(i128::MIN);}
    let n=i128::try_from(n).ok()?;
    Some(if negative{-n}else{n})
}
fn scale_value(v:ChannelValue,s:u128)->Option<ChannelValue>{
    if s==1{return Some(v);}
    match v{
        ChannelValue::Natural(n)=>n.checked_mul(s).map(ChannelValue::Natural),
        ChannelValue::Signed(n)=>signed_magnitude(n.unsigned_abs().checked_mul(s)?,n<0).map(ChannelValue::Signed),
    }
}
fn divide_value(v:ChannelValue,d:u128)->ChannelValue{
    match v{
        ChannelValue::Natural(n)=>ChannelValue::Natural(n/d),
        ChannelValue::Signed(n)=>ChannelValue::Signed(signed_magnitude(n.unsigned_abs()/d,n<0).expect("exact magnitude division")),
    }
}
// Exact Newton basis a+b*i+c*C(i,2). The interval certificate
// bounds products and prefix sums for every index, not just endpoints.
// Unsupported mixed types and uncertain bounds keep the dense path.
#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
struct WeightPolynomial{len:usize,natural:bool,a:i128,b:i128,c:i128,lo:i128,hi:i128}
impl WeightPolynomial{
    fn new(len:usize,natural:bool,a:i128,b:i128,c:i128)->Option<Self>{
        if len<8{return None;}
        let n=i128::try_from(len-1).ok()?;
        let t=n.checked_mul(n-1)?.checked_div(2)?;
        let bmax=b.checked_mul(n)?;let cmax=c.checked_mul(t)?;
        let lo=a.checked_add(bmax.min(0))?.checked_add(cmax.min(0))?;
        let hi=a.checked_add(bmax.max(0))?.checked_add(cmax.max(0))?;
        if natural&&lo<0{return None;}
        Some(Self{len,natural,a,b,c,lo,hi})
    }
    fn integer(v:ChannelValue,natural:bool)->Option<i128>{
        match v{
            ChannelValue::Natural(n) if natural=>i128::try_from(n).ok(),
            ChannelValue::Signed(n) if !natural=>Some(n),_=>None,
        }
    }
    fn detect(v:&[ChannelValue],work:&mut usize)->Option<Self>{
        if v.len()<8{return None;}
        *work=work.checked_sub(6)?;
        let natural=matches!(v[0],ChannelValue::Natural(_));
        let a=Self::integer(v[0],natural)?;
        let y=Self::integer(v[1],natural)?;
        let z=Self::integer(v[2],natural)?;
        let b=y.checked_sub(a)?;let c=z.checked_sub(y)?.checked_sub(b)?;
        let p=Self::new(v.len(),natural,a,b,c)?;
        for (i,&value) in v.iter().enumerate(){
            *work=work.checked_sub(1)?;
            if p.get(i)!=value{return None;}
        }
        Some(p)
    }
    fn get(&self,i:usize)->ChannelValue{
        let i=i as i128;
        let v=self.a+self.b*i+self.c*(i*(i-1)/2);
        if self.natural{ChannelValue::Natural(v as u128)}else{ChannelValue::Signed(v)}
    }
    fn restrict(&self,start:usize,len:usize)->Option<Self>{
        if start.checked_add(len)? > self.len||len<8{return None;}
        let a=Self::integer(self.get(start),self.natural)?;
        let b=self.b.checked_add(self.c.checked_mul(start as i128)?)?;
        Self::new(len,self.natural,a,b,self.c)
    }
    fn degree(&self)->usize{if self.c!=0{2}else if self.b!=0{1}else{0}}
    fn scaled(&self,s:u128)->Option<Self>{
        let scale=|v:i128|signed_magnitude(v.unsigned_abs().checked_mul(s)?,v<0);
        Self::new(self.len,self.natural,scale(self.a)?,scale(self.b)?,scale(self.c)?)
    }
    fn add(self,rhs:Self)->Option<Self>{
        if self.len!=rhs.len||self.natural!=rhs.natural{return None;}
        Self::new(self.len,self.natural,self.a.checked_add(rhs.a)?,self.b.checked_add(rhs.b)?,self.c.checked_add(rhs.c)?)
    }
    fn product(self,rhs:Self)->Option<Self>{
        if self.len!=rhs.len||self.natural!=rhs.natural||self.degree()+rhs.degree()>2{return None;}
        let a=self.a.checked_mul(rhs.a)?;
        let cross=self.b.checked_mul(rhs.b)?;
        let b=self.a.checked_mul(rhs.b)?.checked_add(self.b.checked_mul(rhs.a)?)?.checked_add(cross)?;
        let c=self.a.checked_mul(rhs.c)?.checked_add(self.c.checked_mul(rhs.a)?)?.checked_add(cross.checked_mul(2)?)?;
        Self::new(self.len,self.natural,a,b,c)
    }
    fn limit(&self)->u128{
        let cap=if self.natural{u128::MAX}else{i128::MAX as u128};
        let upper=if self.hi>0{cap/(self.hi as u128)}else{u128::MAX};
        let lower=if self.lo<0{(1u128<<127)/self.lo.unsigned_abs()}else{u128::MAX};
        upper.min(lower)
    }
}
// Flat, nonrecursive segment directory. Each end is exclusive and
// strictly increasing. A local polynomial has its own origin.
#[derive(Clone,Debug)]
enum WeightPiece{Dense(std::sync::Arc<[ChannelValue]>),Polynomial(std::sync::Arc<WeightPolynomial>)}
impl WeightPiece{
    fn same_storage(&self,rhs:&Self)->bool{
        match (self,rhs){
            (Self::Dense(a),Self::Dense(b))=>std::sync::Arc::ptr_eq(a,b),
            (Self::Polynomial(a),Self::Polynomial(b))=>std::sync::Arc::ptr_eq(a,b),
            _=>false,
        }
    }
}
#[derive(Clone,Debug)]
struct WeightSegment{end:usize,piece:WeightPiece}
#[derive(Clone,Debug)]
struct PiecewiseWeights{segments:Vec<WeightSegment>,len:usize}
impl PiecewiseWeights{
    const MAX_SEGMENTS:usize=256;
    fn get(&self,i:usize)->ChannelValue{
        let j=self.segments.partition_point(|p|p.end<=i);
        let start=if j==0{0}else{self.segments[j-1].end};
        match &self.segments[j].piece{
            WeightPiece::Dense(v)=>v[i-start],
            WeightPiece::Polynomial(p)=>p.get(i-start),
        }
    }
    fn bytes(&self)->usize{
        self.segments.capacity().saturating_mul(std::mem::size_of::<WeightSegment>())
            .saturating_add(self.segments.iter().fold(0usize,|n,s|n.saturating_add(match &s.piece{
                WeightPiece::Dense(v)=>v.len().saturating_mul(std::mem::size_of::<ChannelValue>()),
                WeightPiece::Polynomial(_)=>std::mem::size_of::<WeightPolynomial>(),
            })))
    }
    // Only an exact matching directory can certify equality without
    // touching individual lanes. Different segmentations still use
    // the representation-independent logical comparison.
    fn same_storage(&self,rhs:&Self)->bool{
        self.len==rhs.len&&self.segments.len()==rhs.segments.len()&&
            self.segments.iter().zip(&rhs.segments).all(|(a,b)|
                a.end==b.end&&a.piece.same_storage(&b.piece))
    }
    fn worthwhile(&self)->bool{
        // Include directory and polynomial metadata. Allocator overhead
        // is not included; require at least 25% estimated payload saving.
        self.bytes().saturating_add(std::mem::size_of::<Self>()).saturating_mul(4)
            <=self.len.saturating_mul(std::mem::size_of::<ChannelValue>()).saturating_mul(3)
    }
    fn push_dense(&mut self,values:Vec<ChannelValue>){
        if values.is_empty(){return;}
        self.len+=values.len();
        self.segments.push(WeightSegment{end:self.len,piece:WeightPiece::Dense(std::sync::Arc::from(values))});
    }
    fn push_poly(&mut self,p:WeightPolynomial){
        self.push_shared_poly(std::sync::Arc::new(p));
    }
    fn push_shared_poly(&mut self,p:std::sync::Arc<WeightPolynomial>){
        self.len+=p.len;
        self.segments.push(WeightSegment{end:self.len,piece:WeightPiece::Polynomial(p)});
    }
    fn detect(v:&[ChannelValue],work:&mut usize)->Option<Self>{
        if v.len()<16{return None;}
        let mut out=Self{segments:Vec::new(),len:0};
        let mut i=0;let mut dense_start=0;
        while i+8<=v.len(){
            *work=work.checked_sub(1)?;
            let Some(mut p)=WeightPolynomial::detect(&v[i..i+8],work)else{i+=1;continue;};
            // Extend by the same coefficients, with a checked
            // certificate for the enlarged interval before evaluating.
            let mut end=i+8;
            while end<v.len(){
                *work=work.checked_sub(1)?;
                let Some(next)=WeightPolynomial::new(end-i+1,p.natural,p.a,p.b,p.c)else{break;};
                if next.get(end-i)!=v[end]{break;}
                p=next;end+=1;
            }
            if out.segments.len().saturating_add(2)>Self::MAX_SEGMENTS{return None;}
            *work=work.checked_sub(i-dense_start)?;
            out.push_dense(v[dense_start..i].to_vec());
            out.push_poly(p);
            i=end;dense_start=end;
        }
        if out.segments.is_empty(){return None;}
        *work=work.checked_sub(v.len()-dense_start)?;
        out.push_dense(v[dense_start..].to_vec());
        out.segments.shrink_to_fit();
        if out.segments.len()>Self::MAX_SEGMENTS||out.len!=v.len()||!out.worthwhile(){return None;}
        Some(out)
    }
    fn boundary(&self,i:usize)->(usize,Option<WeightPolynomial>){
        let j=self.segments.partition_point(|p|p.end<=i);
        let start=if j==0{0}else{self.segments[j-1].end};
        let s=&self.segments[j];
        let p=match &s.piece{WeightPiece::Polynomial(p)=>p.restrict(i-start,s.end-i),_=>None};
        (s.end,p)
    }
}
// Immutable, balanced concatenation DAG. Each leaf is one certified
// polynomial or dense residual. No expanded segment directory is
// retained by a DAG payload. Every child has positive logical length.
type SegmentRef=std::sync::Arc<SegmentNode>;
#[derive(Clone,Debug)]
enum SegmentKind{Leaf(WeightPiece),Pair(SegmentRef,SegmentRef)}
#[derive(Debug)]
struct SegmentNode{len:usize,kind:SegmentKind,limit:std::sync::OnceLock<u128>}
impl SegmentNode{
    fn leaf_at(&self,i:usize)->(usize,&WeightPiece){
        match &self.kind{
            SegmentKind::Leaf(p)=>(0,p),
            SegmentKind::Pair(a,b)=>{
                if i<a.len{a.leaf_at(i)}
                else{let (offset,p)=b.leaf_at(i-a.len);(a.len+offset,p)}
            }
        }
    }
    fn get(&self,i:usize)->ChannelValue{
        let (start,p)=self.leaf_at(i);
        match p{WeightPiece::Dense(v)=>v[i-start],WeightPiece::Polynomial(p)=>p.get(i-start)}
    }
    fn boundary(&self,i:usize)->(usize,Option<WeightPolynomial>){
        let (start,p)=self.leaf_at(i);
        match p{
            WeightPiece::Dense(v)=>(start+v.len(),None),
            WeightPiece::Polynomial(p)=>(start+p.len,p.restrict(i-start,p.len-(i-start))),
        }
    }
    fn limit(&self)->u128{
        *self.limit.get_or_init(||match &self.kind{
            SegmentKind::Leaf(WeightPiece::Dense(v))=>v.iter().copied().map(lane_scale_limit).min().unwrap_or(u128::MAX),
            SegmentKind::Leaf(WeightPiece::Polynomial(p))=>p.limit(),
            SegmentKind::Pair(a,b)=>a.limit().min(b.limit()),
        })
    }
}
// A single arithmetic attempt owns this memo. Its keys name live,
// immutable input nodes, and the operation and scales are fixed for
// the entire attempt. Only exact, certified polynomial results enter
// the memo. Unaligned or unsupported subtrees decline optimization.
struct DagArithmetic{
    memo:BTreeMap<(usize,usize),(SegmentRef,usize)>,
    multiply:bool,sa:u128,sb:u128,visits:usize,hits:usize,
    retained_bytes:usize,
}
impl DagArithmetic{
    fn new(multiply:bool,sa:u128,sb:u128)->Self{
        Self{memo:BTreeMap::new(),multiply,sa,sb,visits:0,hits:0,retained_bytes:0}
    }
    fn combine(&mut self,a:&SegmentRef,b:&SegmentRef)->Option<(SegmentRef,usize)>{
        self.visits=self.visits.checked_add(1)?;
        if self.visits>1024||a.len!=b.len{return None;}
        let key=(std::sync::Arc::as_ptr(a) as usize,std::sync::Arc::as_ptr(b) as usize);
        if let Some(result)=self.memo.get(&key){
            self.hits+=1;return Some(result.clone());
        }
        let (kind,leaves,extra)=match (&a.kind,&b.kind){
            (SegmentKind::Leaf(WeightPiece::Polynomial(p)),SegmentKind::Leaf(WeightPiece::Polynomial(q)))=>{
                let x=p.scaled(self.sa)?;let y=q.scaled(self.sb)?;
                let result=if self.multiply{x.product(y)?}else{x.add(y)?};
                let shared=if result==**p{p.clone()}else if result==**q{q.clone()}
                    else{std::sync::Arc::new(result)};
                (SegmentKind::Leaf(WeightPiece::Polynomial(shared)),1usize,std::mem::size_of::<WeightPolynomial>())
            }
            (SegmentKind::Pair(al,ar),SegmentKind::Pair(bl,br)) if al.len==bl.len&&ar.len==br.len=>{
                let (l,n)=self.combine(al,bl)?;
                let (r,m)=self.combine(ar,br)?;
                (SegmentKind::Pair(l,r),n.checked_add(m)?,0usize)
            }
            _=>return None,
        };
        if leaves>PiecewiseWeights::MAX_SEGMENTS||self.memo.len()>=511{return None;}
        // Conservative retained allocation estimate; a shared result
        // certificate is counted even when it already existed.
        self.retained_bytes=self.retained_bytes.checked_add(std::mem::size_of::<SegmentNode>())?
            .checked_add(2*std::mem::size_of::<usize>())?.checked_add(extra)?;
        if self.retained_bytes>MAX_DAG_BYTES{return None;}
        let result=std::sync::Arc::new(SegmentNode{len:a.len,kind,limit:std::sync::OnceLock::new()});
        self.memo.insert(key,(result.clone(),leaves));Some((result,leaves))
    }
}
fn dag_binary(a:&Weight,b:&Weight,multiply:bool,logical:bool)->Option<Weight>{
    let (WeightLanes::Dag(x),WeightLanes::Dag(y))=(&a.0.as_ref()?.lanes,&b.0.as_ref()?.lanes)else{return None;};
    let (sa,sb)=if logical{(a.1,b.1)}else{(1,1)};
    let mut trial=DagArithmetic::new(multiply,sa,sb);
    let (root,leaves)=trial.combine(x,y)?;
    let flat=leaves.saturating_mul(std::mem::size_of::<WeightSegment>()).saturating_add(std::mem::size_of::<PiecewiseWeights>());
    if trial.hits==0||trial.retained_bytes.saturating_add(std::mem::size_of::<SegmentRef>()).saturating_mul(4)>flat.saturating_mul(3){
        return None;
    }
    Some(Weight(Some(std::sync::Arc::new(WeightPayload::dag(root))),1))
}
fn lane_scale_limit(v:ChannelValue)->u128{
    let cap=match v{
        ChannelValue::Natural(_)=>u128::MAX,
        ChannelValue::Signed(n) if n<0=>1u128<<127,
        ChannelValue::Signed(_)=>i128::MAX as u128,
    };
    let n=magnitude(v);if n==0{u128::MAX}else{cap/n}
}
#[derive(Clone,Debug)]
enum WeightLanes{Dense(Box<[ChannelValue]>),Polynomial(Box<WeightPolynomial>),Piecewise(Box<PiecewiseWeights>),Dag(SegmentRef)}
#[derive(Clone,Debug)]
struct WeightPayload{
    lanes:WeightLanes,
    max_scale:std::sync::OnceLock<u128>,
}
impl WeightPayload{
    fn new(v:Vec<ChannelValue>)->Self{Self{lanes:WeightLanes::Dense(v.into_boxed_slice()),max_scale:std::sync::OnceLock::new()}}
    fn polynomial(p:WeightPolynomial)->Self{Self{lanes:WeightLanes::Polynomial(Box::new(p)),max_scale:std::sync::OnceLock::new()}}
    fn piecewise(p:PiecewiseWeights)->Self{Self{lanes:WeightLanes::Piecewise(Box::new(p)),max_scale:std::sync::OnceLock::new()}}
    fn dag(p:SegmentRef)->Self{Self{lanes:WeightLanes::Dag(p),max_scale:std::sync::OnceLock::new()}}
    fn len(&self)->usize{match &self.lanes{WeightLanes::Dense(v)=>v.len(),WeightLanes::Polynomial(p)=>p.len,WeightLanes::Piecewise(p)=>p.len,WeightLanes::Dag(p)=>p.len}}
    fn get(&self,i:usize)->ChannelValue{match &self.lanes{WeightLanes::Dense(v)=>v[i],WeightLanes::Polynomial(p)=>p.get(i),WeightLanes::Piecewise(p)=>p.get(i),WeightLanes::Dag(p)=>p.get(i)}}
    fn iter(&self)->impl ExactSizeIterator<Item=ChannelValue>+'_ {(0..self.len()).map(move |i|self.get(i))}
    fn poly(&self)->Option<WeightPolynomial>{match &self.lanes{WeightLanes::Polynomial(p)=>Some(**p),_=>None}}
    fn matching_segment(&self,start:usize,end:usize,p:&WeightPolynomial)
        ->Option<std::sync::Arc<WeightPolynomial>>{
        if let WeightLanes::Dag(v)=&self.lanes{
            if start>=v.len{return None;}
            let (origin,piece)=v.leaf_at(start);
            let WeightPiece::Polynomial(old)=piece else{return None;};
            return (origin==start&&origin.checked_add(old.len)==Some(end)&&old.as_ref()==p).then(||old.clone());
        }
        let WeightLanes::Piecewise(v)=&self.lanes else{return None;};
        let j=v.segments.partition_point(|s|s.end<=start);
        let s=v.segments.get(j)?;
        let origin=if j==0{0}else{v.segments[j-1].end};
        if origin!=start||s.end!=end{return None;}
        let WeightPiece::Polynomial(old)=&s.piece else{return None;};
        (old.as_ref()==p).then(||old.clone())
    }
    fn boundary(&self,i:usize)->(usize,Option<WeightPolynomial>){
        match &self.lanes{
            WeightLanes::Piecewise(p)=>p.boundary(i),
            WeightLanes::Dag(p)=>p.boundary(i),
            WeightLanes::Polynomial(p)=>(p.len,p.restrict(i,p.len-i)),
            WeightLanes::Dense(v)=>(v.len(),None),
        }
    }
    fn limit(&self)->u128{
        *self.max_scale.get_or_init(||{
            match &self.lanes{
                WeightLanes::Polynomial(p)=>p.limit(),
                WeightLanes::Dag(p)=>p.limit(),
                WeightLanes::Dense(v)=>v.iter().copied().map(lane_scale_limit).min().unwrap_or(u128::MAX),
                WeightLanes::Piecewise(p)=>p.segments.iter().map(|s|match &s.piece{
                    WeightPiece::Polynomial(p)=>p.limit(),
                    WeightPiece::Dense(v)=>v.iter().copied().map(lane_scale_limit).min().unwrap_or(u128::MAX),
                }).min().unwrap_or(u128::MAX),
            }
        })
    }
}
impl PartialEq for WeightPayload{fn eq(&self,b:&Self)->bool{self.cmp(b).is_eq()}}
impl Eq for WeightPayload{}
impl PartialOrd for WeightPayload{fn partial_cmp(&self,b:&Self)->Option<std::cmp::Ordering>{Some(self.cmp(b))}}
impl Ord for WeightPayload{
    fn cmp(&self,b:&Self)->std::cmp::Ordering{
        if let (Some(a),Some(b))=(self.poly(),b.poly()){if a==b{return std::cmp::Ordering::Equal;}}
        if let (WeightLanes::Piecewise(a),WeightLanes::Piecewise(b))=(&self.lanes,&b.lanes){
            if a.same_storage(b){return std::cmp::Ordering::Equal;}
        }
        if let (WeightLanes::Dag(a),WeightLanes::Dag(b))=(&self.lanes,&b.lanes){
            if std::sync::Arc::ptr_eq(a,b){return std::cmp::Ordering::Equal;}
        }
        self.iter().cmp(b.iter())
    }
}
type WeightArc=std::sync::Arc<WeightPayload>;
#[derive(Clone,Debug)]
struct Weight(Option<WeightArc>,u128);
impl From<Vec<ChannelValue>> for Weight{
    fn from(v:Vec<ChannelValue>)->Self{
        Self(if v.is_empty(){None}else{Some(std::sync::Arc::new(WeightPayload::new(v)))},1)
    }
}
impl PartialEq for Weight{fn eq(&self,b:&Self)->bool{self.cmp(b).is_eq()}}
impl Eq for Weight{}
impl PartialOrd for Weight{fn partial_cmp(&self,b:&Self)->Option<std::cmp::Ordering>{Some(self.cmp(b))}}
impl Ord for Weight{
    fn cmp(&self,b:&Self)->std::cmp::Ordering{
        if self.1==b.1{
            if let (Some(a),Some(b))=(&self.0,&b.0){
                if std::sync::Arc::ptr_eq(a,b){return std::cmp::Ordering::Equal;}
                // The same positive scalar preserves typed
                // lexicographic order, including variant boundaries.
                return a.cmp(b);
            }
        }
        // Residual signatures compare the logical typed vector,
        // never the representation or the allocation address.
        self.iter().cmp(b.iter())
    }
}
impl Weight{
    fn from_poly(p:WeightPolynomial)->Self{
        Self(Some(std::sync::Arc::new(WeightPayload::polynomial(p))),1)
    }
    fn from_pieces(p:PiecewiseWeights)->Self{
        Self(Some(std::sync::Arc::new(WeightPayload::piecewise(p))),1)
    }
    fn is_piecewise(&self)->bool{self.0.as_ref().is_some_and(|p|matches!(&p.lanes,WeightLanes::Piecewise(_)|WeightLanes::Dag(_)))}
    fn compress_piecewise(&self,work:&mut usize)->Option<Self>{
        let p=self.0.as_ref()?;
        let WeightLanes::Dense(v)=&p.lanes else{return None;};
        Self::from_pieces(PiecewiseWeights::detect(v,work)?).at_scale(self.1)
    }
    // Merge the two segment directories, restricting certified
    // polynomials to the common local origin. Failed certificates
    // evaluate just the affected interval, not either whole input.
    fn piecewise_binary(&self,rhs:&Self,multiply:bool,logical:bool)->Result<Option<Self>,QueryError>{
        if self.len()!=rhs.len(){return Err(QueryError::InvalidBindings);}
        if !self.is_piecewise()&&!rhs.is_piecewise(){return Ok(None);}
        let (Some(a),Some(b))=(&self.0,&rhs.0)else{return Ok(None);};
        let (sa,sb)=if logical{(self.1,rhs.1)}else{(1,1)};
        let mut out=PiecewiseWeights{segments:Vec::new(),len:0};
        let mut i=0;let mut dense=Vec::new();
        while i<self.len(){
            let (ae,ap)=a.boundary(i);let (be,bp)=b.boundary(i);
            let end=ae.min(be);let n=end-i;
            let p=ap.and_then(|p|p.restrict(0,n)).and_then(|p|p.scaled(sa))
                .zip(bp.and_then(|p|p.restrict(0,n)).and_then(|p|p.scaled(sb)))
                .and_then(|(p,q)|if multiply{p.product(q)}else{p.add(q)});
            if let Some(p)=p{
                out.push_dense(std::mem::take(&mut dense));
                // A coefficient-level equality certificate is enough
                // to retain an existing immutable whole segment.
                if let Some(old)=a.matching_segment(i,end,&p).or_else(||b.matching_segment(i,end,&p)){
                    out.push_shared_poly(old);
                }else{out.push_poly(p);}
            }else{
                for j in i..end{
                    let av=scale_value(a.get(j),sa).expect("certified weight scale");
                    let bv=scale_value(b.get(j),sb).expect("certified weight scale");
                    dense.push(channel_combine(av,bv,multiply)?);
                }
            }
            if out.segments.len()>PiecewiseWeights::MAX_SEGMENTS{return Ok(None);}
            i=end;
        }
        out.push_dense(dense);
        out.segments.shrink_to_fit();
        if out.segments.len()>PiecewiseWeights::MAX_SEGMENTS||!out.worthwhile(){
            // The interval arithmetic has already succeeded. Return
            // its exact result densely rather than recomputing it.
            return Ok(Some(Self::from((0..out.len).map(|i|out.get(i)).collect::<Vec<_>>())));
        }
        Ok(Some(Self::from_pieces(out)))
    }
    fn base_iter(&self)->impl ExactSizeIterator<Item=ChannelValue>+'_{
        (0..self.len()).map(move |i|self.0.as_ref().expect("nonempty weight").get(i))
    }
    fn iter(&self)->impl ExactSizeIterator<Item=ChannelValue>+'_{
        self.base_iter().map(move |v|scale_value(v,self.1).expect("certified weight scale"))
    }
    fn len(&self)->usize{self.0.as_ref().map_or(0,|p|p.len())}
    fn poly(&self)->Option<WeightPolynomial>{self.0.as_ref()?.poly()}
    fn compress(&self,work:&mut usize)->Option<Self>{
        let p=self.0.as_ref()?;
        let WeightLanes::Dense(v)=&p.lanes else{return None;};
        let poly=WeightPolynomial::detect(v,work)?;
        Self::from_poly(poly).at_scale(self.1)
    }
    fn to_vec(&self)->Vec<ChannelValue>{self.iter().collect()}
    fn at_scale(&self,s:u128)->Option<Self>{
        if s==0{return None;}
        if let Some(a)=&self.0{
            if s!=1&&s>a.limit(){return None;}
        }
        Some(Self(self.0.clone(),s))
    }
    // Normalize only on the optional, charged dictionary path.
    // Euclid's algorithm is metered, including unsuccessful trials.
    fn primitive(&self,work:&mut usize)->Option<Self>{
        // For a certified Newton sequence the GCD of the first
        // three values equals the GCD of its integer coefficients.
        // Thus normalization need not traverse every polynomial lane.
        if let Some(p)=self.poly(){
            let mut gcd=0u128;
            for v in [p.a,p.b,p.c]{
                *work=work.checked_sub(1)?;
                let mut n=v.unsigned_abs();
                while n!=0{
                    *work=work.checked_sub(1)?;
                    let r=gcd%n;gcd=n;n=r;
                }
                if gcd==1{return None;}
            }
            if gcd<=1{return None;}
            *work=work.checked_sub(6)?;
            let scale=self.1.checked_mul(gcd)?;
            let div=|v:i128|signed_magnitude(v.unsigned_abs()/gcd,v<0);
            let primitive=WeightPolynomial::new(p.len,p.natural,div(p.a)?,div(p.b)?,div(p.c)?)?;
            return Self::from_poly(primitive).at_scale(scale);
        }
        let mut gcd=0u128;
        for v in self.base_iter(){
            *work=work.checked_sub(1)?;
            let mut n=magnitude(v);
            while n!=0{
                *work=work.checked_sub(1)?;
                let r=gcd%n;gcd=n;n=r;
            }
            if gcd==1{return None;}
        }
        if gcd<=1{return None;}
        let scale=self.1.checked_mul(gcd)?;
        // Every division is exact by the GCD construction.
        *work=work.checked_sub(self.len().saturating_mul(2))?;
        let base=Weight::from(self.base_iter().map(|v|divide_value(v,gcd)).collect::<Vec<_>>());
        base.at_scale(scale)
    }
    fn add(&mut self,rhs:&Self)->Result<(),QueryError>{
        if self.len()!=rhs.len(){return Err(QueryError::InvalidBindings);}
        if let (Some(a),Some(b))=(&self.0,&rhs.0){
            if std::sync::Arc::ptr_eq(a,b){
                if let Some(scale)=self.1.checked_add(rhs.1).and_then(|s|self.at_scale(s)){
                    *self=scale;return Ok(());
                }
            }
        }
        if let (Some(a),Some(b))=(self.poly(),rhs.poly()){
            if let Some(p)=a.scaled(self.1).and_then(|a|b.scaled(rhs.1).and_then(|b|a.add(b))){
                *self=Self::from_poly(p);return Ok(());
            }
        }
        if let Some(v)=dag_binary(self,rhs,false,true){*self=v;return Ok(());}
        if let Some(v)=self.piecewise_binary(rhs,false,true)?{*self=v;return Ok(());}
        if self.1==1&&self.0.as_ref().is_some_and(|p|matches!(&p.lanes,WeightLanes::Dense(_))){
            if let Some(a)=&mut self.0{
                let p=std::sync::Arc::make_mut(a);
                p.max_scale.take();
                if let WeightLanes::Dense(lanes)=&mut p.lanes{
                    for (dst,v) in lanes.iter_mut().zip(rhs.iter()){
                        *dst=channel_combine(*dst,v,false)?;
                    }
                }
            }
        }else{
            // Uncertified result: stream logical lanes. No decompressed
            // input allocation and no partial polynomial publication.
            let lanes=self.iter().zip(rhs.iter()).map(|(a,b)|channel_combine(a,b,false)).collect::<Result<Vec<_>,_>>()?;
            *self=Self::from(lanes);
        }
        Ok(())
    }
    fn shared_id(&self)->Option<usize>{
        let a=self.0.as_ref()?;
        (std::sync::Arc::strong_count(a)>1).then(||std::sync::Arc::as_ptr(a) as usize)
    }
}
fn base_product(a:&Weight,b:&Weight)->Result<Weight,QueryError>{
    if a.len()!=b.len(){return Err(QueryError::InvalidBindings);}
    if let (Some(a),Some(b))=(a.poly(),b.poly()){
        if let Some(p)=a.product(b){return Ok(Weight::from_poly(p));}
    }
    if let Some(v)=dag_binary(a,b,true,false){return Ok(v);}
    if let Some(v)=a.piecewise_binary(b,true,false)?{return Ok(v);}
    Ok(Weight::from(a.base_iter().zip(b.base_iter())
        .map(|(a,b)|channel_combine(a,b,true)).collect::<Result<Vec<_>,_>>()?))
}
fn scaled_product(base:&Weight,a:&Weight,b:&Weight,work:&mut usize)->Result<Weight,QueryError>{
    if let Some(s)=a.1.checked_mul(b.1){
        // Cache the admissible scale once for this immutable base.
        if s!=1&&base.0.as_ref().is_some_and(|p|p.max_scale.get().is_none()){
            graph_charge(work,if base.poly().is_some(){3}else{base.len()})?;
        }
        if let Some(v)=base.at_scale(s){return Ok(v);}
    }
    // E.g. an overflowing scale product multiplying an all-zero
    // base is still a valid logical zero vector. Preserve the actual
    // per-channel error semantics by evaluating the logical lanes.
    graph_charge(work,a.len())?;
    Ok(Weight::from(a.iter().zip(b.iter()).map(|(a,b)|channel_combine(a,b,true)).collect::<Result<Vec<_>,_>>()?))
}
type WeightRows=BTreeMap<Vec<Key>,Weight>;
const MAX_WEIGHT_POOL_ENTRIES:usize=4096;
const MAX_WEIGHT_POOL_CELLS:usize=65_536;
const MIN_WEIGHT_WIDTH:usize=4;
fn lookup_units(n:usize)->usize{
    (usize::BITS-(n.saturating_add(1)).leading_zeros()) as usize
}
// Bounded exact interning. BTreeSet compares the entire typed slice;
// equal signed and natural magnitudes are NOT interchangeable.
// Failed or unprofitable discovery is optional, never a correctness
// condition. Disable on low reuse to avoid a permanent second copy
// of a high-cardinality factor.
#[derive(Default)]
struct WeightPool{
    values:BTreeSet<WeightArc>,
    cells:usize,
    probes:usize,
    hits:usize,
    disabled:bool,
    changed:bool,
}
impl WeightPool{
    fn intern(&mut self,value:Weight,work:&mut usize)->Weight{
        let width=value.len();
        // Polynomial discovery is separate from dictionary hit rate:
        // unique vectors can still have a three-coefficient encoding.
        let value=if width>=8&&value.poly().is_none()&&!value.is_piecewise(){
            let mut trial=(*work/8).min(16_384);let before=trial;
            let compressed=value.compress(&mut trial).or_else(||value.compress_piecewise(&mut trial));
            *work-=before-trial;
            compressed.unwrap_or(value)
        }else{value};
        if self.disabled||width<MIN_WEIGHT_WIDTH||width>MAX_WEIGHT_POOL_CELLS{return value;}
        let cost=lookup_units(self.values.len()).saturating_mul(width);
        // Keep work for the mandatory sparse operation.
        if cost>*work/8{return value;}
        *work-=cost;
        self.probes+=1;
        let Some(a)=value.0.as_ref()else{return value;};
        if let Some(old)=self.values.get(a){
            self.hits+=1;return Weight(Some(old.clone()),value.1);
        }
        let mut trial=(*work/8).min(16_384);let before=trial;
        let normalized=value.primitive(&mut trial).map(|w|{
            // Preserve polynomial encoding after proportional division.
            let compressed=w.compress(&mut trial).or_else(||w.compress_piecewise(&mut trial));compressed.unwrap_or(w)
        });
        *work-=before-trial;
        // Exact base equality is sufficient even with different
        // scales. A normalization that exhausts its allowance leaves
        // the original representation untouched.
        let candidate=if let Some(normalized)=normalized{
            if cost<=*work/8{
                *work-=cost;
                if let Some(a)=normalized.0.as_ref(){
                    if let Some(old)=self.values.get(a){
                        self.hits+=1;return Weight(Some(old.clone()),normalized.1);
                    }
                }
                normalized
            }else{value.clone()}
        }else{value.clone()};
        let Some(a)=candidate.0.as_ref()else{return value;};
        if self.probes>=128&&self.hits.saturating_mul(16)<self.probes{
            self.values.clear();self.cells=0;self.disabled=true;return value;
        }
        if self.values.len()<MAX_WEIGHT_POOL_ENTRIES&&self.cells.saturating_add(width)<=MAX_WEIGHT_POOL_CELLS{
            self.cells+=width;self.values.insert(a.clone());return candidate;
        }
        value
    }
}
// Inputs to one sparse join are immutable and live for the complete
// cache lifetime. A pair of shared allocation identities is therefore
// an exact key, not a hash of the numerical payload. Only nonempty
// vectors with actual shared ownership are candidates.
#[derive(Default)]
struct ProductCache<'a>{values:BTreeMap<(usize,usize),(&'a Weight,&'a Weight,Weight)>,cells:usize}
impl<'a> ProductCache<'a>{
    fn multiply(&mut self,a:&'a Weight,b:&'a Weight,work:&mut usize)->Result<Weight,QueryError>{
        if a.len()!=b.len(){return Err(QueryError::InvalidBindings);}
        let width=a.len();
        let candidate=if width>=MIN_WEIGHT_WIDTH{
            a.shared_id().zip(b.shared_id())
        }else{None};
        let key=candidate.filter(|_|{
            let cost=lookup_units(self.values.len());
            cost<width&&cost<=*work/8
        });
        if let Some(k)=key{
            *work-=lookup_units(self.values.len());
            if let Some((_,_,v))=self.values.get(&k){
                // Base identity excludes the scale deliberately.
                // Bounds are checked for THIS pair of scalars.
                return scaled_product(v,a,b,work);
            }
        }
        graph_charge(work,width)?;
        let base=base_product(a,b)?;
        let value=scaled_product(&base,a,b,work)?;
        if let Some(k)=key{
            if self.values.len()<MAX_WEIGHT_POOL_ENTRIES&&self.cells.saturating_add(width)<=MAX_WEIGHT_POOL_CELLS{
                self.cells+=width;self.values.insert(k,(a,b,base));
            }
        }
        Ok(value)
    }
}
fn accumulate_channels(rows:&mut WeightRows,key:Vec<Key>,value:Weight,pool:&mut WeightPool,work:&mut usize)
    ->Result<(),QueryError>{
    use std::collections::btree_map::Entry;
    match rows.entry(key){
        Entry::Vacant(e)=>{e.insert(pool.intern(value,work));}
        Entry::Occupied(mut e)=>{e.get_mut().add(&value)?;pool.changed=true;}
    }
    Ok(())
}
// Accumulated rows may converge to identical weights. Re-intern them
// once after a projection/join, rather than retaining every obsolete
// intermediate accumulator in the dictionary.
fn finish_weights(rows:&mut WeightRows,pool:&mut WeightPool,work:&mut usize){
    if !pool.changed{return;}
    // Old accumulator versions are no longer relevant. Start a fresh
    // bounded dictionary so convergent outputs can still be shared
    // even if the insertion-phase heuristic had disabled interning.
    *pool=WeightPool::default();
    for value in rows.values_mut(){
        if pool.disabled||*work==0{break;}
        *work-=1;
        *value=pool.intern(value.clone(),work);
    }
}
struct Support{scope:Vec<Var>,rows:WeightRows}
type SupportIndex<'a>=BTreeMap<Vec<Key>,Vec<(&'a Vec<Key>,&'a Weight)>>;

// One bounded segment dictionary per projected_groups attempt.
// Intern payloads rather than absolute offsets, so the same exact
// local polynomial or dense residual can occur anywhere in a factor.
// No digest or sampled certificate establishes equality.
// Exact structural keys, with distinct leaf types. The dictionary
// owns every referenced child and leaf for the entire lookup lifetime;
// raw pointer identities cannot be recycled while a key is live.
#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
enum SegmentNodeKey{Dense(usize),Polynomial(usize),Pair(usize,usize)}
const MAX_DAG_NODES:usize=4096;
const MAX_DAG_BYTES:usize=2*1024*1024;
#[derive(Default)]
struct SegmentDagPool{nodes:BTreeMap<SegmentNodeKey,SegmentRef>,bytes:usize}
impl SegmentDagPool{
    fn node_bytes()->usize{
        std::mem::size_of::<SegmentNode>().saturating_add(std::mem::size_of::<SegmentNodeKey>())
            .saturating_add(std::mem::size_of::<SegmentRef>()).saturating_add(5*std::mem::size_of::<usize>())
    }
    fn intern(&self,stage:&mut BTreeMap<SegmentNodeKey,SegmentRef>,stage_bytes:&mut usize,key:SegmentNodeKey,len:usize,
        retained_leaf_bytes:usize,kind:impl FnOnce()->SegmentKind,work:&mut usize)->Option<SegmentRef>{
        *work=work.checked_sub(lookup_units(self.nodes.len()).saturating_add(lookup_units(stage.len())).saturating_add(3))?;
        if let Some(node)=self.nodes.get(&key).or_else(||stage.get(&key)){
            return (node.len==len).then(||node.clone());
        }
        let next=self.nodes.len().checked_add(stage.len())?.checked_add(1)?;
        let added=Self::node_bytes().checked_add(retained_leaf_bytes)?;
        let bytes=stage_bytes.checked_add(added)?;
        if next>MAX_DAG_NODES||self.bytes.checked_add(bytes)? > MAX_DAG_BYTES{return None;}
        let node=std::sync::Arc::new(SegmentNode{len,kind:kind(),limit:std::sync::OnceLock::new()});
        *stage_bytes=bytes;stage.insert(key,node.clone());Some(node)
    }
    fn build(&mut self,source:&PiecewiseWeights,work:&mut usize)->Option<SegmentRef>{
        if source.segments.len()<8||source.segments.len()>PiecewiseWeights::MAX_SEGMENTS{return None;}
        *work=work.checked_sub(source.segments.len())?;
        // Stage new nodes transactionally. Rejected layouts cannot fill
        // the persistent query-local dictionary with unprofitable nodes.
        let mut stage=BTreeMap::new();let mut stage_bytes=0usize;let mut level=Vec::with_capacity(source.segments.len());
        let mut previous=0;
        for segment in &source.segments{
            let len=segment.end.checked_sub(previous)?;
            // Conservatively count all retained leaf bytes even if
            // the segment dictionary also owns the same allocation.
            let (key,actual,leaf_bytes)=match &segment.piece{
                WeightPiece::Dense(v)=>(SegmentNodeKey::Dense(std::sync::Arc::as_ptr(v) as *const ChannelValue as usize),
                    v.len(),v.len().checked_mul(std::mem::size_of::<ChannelValue>())?),
                WeightPiece::Polynomial(p)=>(SegmentNodeKey::Polynomial(std::sync::Arc::as_ptr(p) as usize),
                    p.len,std::mem::size_of::<WeightPolynomial>()),
            };
            if len==0||actual!=len{return None;}
            level.push(self.intern(&mut stage,&mut stage_bytes,key,len,leaf_bytes,||SegmentKind::Leaf(segment.piece.clone()),work)?);
            previous=segment.end;
        }
        if previous!=source.len{return None;}
        // Pair adjacent blocks at each level, preserving order.
        // At most eight internal levels for the admitted 256 leaves.
        while level.len()>1{
            let mut next=Vec::with_capacity((level.len()+1)/2);
            for pair in level.chunks(2){
                if pair.len()==1{next.push(pair[0].clone());continue;}
                let (a,b)=(&pair[0],&pair[1]);
                let key=SegmentNodeKey::Pair(std::sync::Arc::as_ptr(a) as usize,std::sync::Arc::as_ptr(b) as usize);
                let len=a.len.checked_add(b.len)?;
                next.push(self.intern(&mut stage,&mut stage_bytes,key,len,0,||SegmentKind::Pair(a.clone(),b.clone()),work)?);
            }
            level=next;
        }
        let root=level.pop()?;
        // Include estimated node/map metadata; the shared leaf payloads
        // are unchanged. Require 25% directory-byte savings. This is
        // an incremental cost estimate, not peak allocator accounting.
        let flat=source.segments.capacity().saturating_mul(std::mem::size_of::<WeightSegment>())
            .saturating_add(std::mem::size_of::<PiecewiseWeights>());
        let added=stage.len().saturating_mul(Self::node_bytes()).saturating_add(std::mem::size_of::<SegmentRef>());
        if added.saturating_mul(4)>flat.saturating_mul(3){return None;}
        self.bytes+=stage_bytes;self.nodes.append(&mut stage);Some(root)
    }
}
const MAX_SHARED_SEGMENTS:usize=4096;
const MAX_SHARED_SEGMENT_BYTES:usize=2*1024*1024;
#[derive(Default)]
struct SegmentPool{
    dense:BTreeSet<std::sync::Arc<[ChannelValue]>>,
    polynomial:BTreeSet<std::sync::Arc<WeightPolynomial>>,
    bytes:usize,
    dag:SegmentDagPool,
}
impl SegmentPool{
    fn can_insert(&self,bytes:usize)->bool{
        self.dense.len().saturating_add(self.polynomial.len())<MAX_SHARED_SEGMENTS&&
            self.bytes.saturating_add(bytes)<=MAX_SHARED_SEGMENT_BYTES
    }
    fn intern(&mut self,piece:&WeightPiece,work:&mut usize)->Option<WeightPiece>{
        // Includes a conservative width-based comparison allowance.
        // Entries and retained payload bytes are separately capped.
        let overhead=std::mem::size_of::<WeightPiece>().saturating_add(2*std::mem::size_of::<usize>());
        match piece{
            WeightPiece::Dense(v)=>{
                if v.len()<4{return None;}
                let cost=lookup_units(self.dense.len()).saturating_mul(v.len()).saturating_add(1);
                *work=work.checked_sub(cost)?;
                if let Some(old)=self.dense.get::<[ChannelValue]>(v.as_ref()){
                    if !std::sync::Arc::ptr_eq(v,old){return Some(WeightPiece::Dense(old.clone()));}
                    return None;
                }
                let bytes=v.len().saturating_mul(std::mem::size_of::<ChannelValue>()).saturating_add(overhead);
                if self.can_insert(bytes){self.bytes+=bytes;self.dense.insert(v.clone());}
            }
            WeightPiece::Polynomial(p)=>{
                *work=work.checked_sub(lookup_units(self.polynomial.len()).saturating_mul(7).saturating_add(1))?;
                if let Some(old)=self.polynomial.get(p){
                    if !std::sync::Arc::ptr_eq(p,old){return Some(WeightPiece::Polynomial(old.clone()));}
                    return None;
                }
                let bytes=std::mem::size_of::<WeightPolynomial>().saturating_add(overhead);
                if self.can_insert(bytes){self.bytes+=bytes;self.polynomial.insert(p.clone());}
            }
        }
        None
    }
    fn share_payload(&mut self,source:&WeightArc,work:&mut usize)->Option<WeightArc>{
        let WeightLanes::Piecewise(p)=&source.lanes else{return None;};
        // Charge directory traversal and a possible shallow copy.
        *work=work.checked_sub(p.segments.len().saturating_mul(2))?;
        let mut replacement:Option<PiecewiseWeights>=None;
        for (i,s) in p.segments.iter().enumerate(){
            if let Some(piece)=self.intern(&s.piece,work){
                replacement.get_or_insert_with(||p.as_ref().clone()).segments[i].piece=piece;
            }
        }
        let canonical=replacement.as_ref().unwrap_or(p.as_ref());
        if let Some(root)=self.dag.build(canonical,work){
            return Some(std::sync::Arc::new(WeightPayload::dag(root)));
        }
        replacement.map(|p|std::sync::Arc::new(WeightPayload::piecewise(p)))
    }
}
// Preserve full-vector sharing as well as subsegment sharing.
// Keep source allocations alive until this factor's rewrite ends:
// allocation identities cannot be recycled during memoization.
fn share_factor_segments(factor:&mut Support,pool:&mut SegmentPool,work:&mut usize){
    let mut trial=(*work/8).min(65_536);let before=trial;
    let mut rewritten=BTreeMap::<usize,(WeightArc,WeightArc)>::new();
    for weight in factor.rows.values_mut(){
        if trial==0{break;}
        trial-=1;
        let Some(source)=weight.0.as_ref()else{continue;};
        if !matches!(&source.lanes,WeightLanes::Piecewise(_)){continue;}
        let cost=lookup_units(rewritten.len());
        let Some(remaining)=trial.checked_sub(cost)else{break;};
        trial=remaining;
        let key=std::sync::Arc::as_ptr(source) as usize;
        if let Some((_,target))=rewritten.get(&key){
            weight.0=Some(target.clone());continue;
        }
        if rewritten.len()>=MAX_SHARED_SEGMENTS{continue;}
        let target=pool.share_payload(source,&mut trial).unwrap_or_else(||source.clone());
        rewritten.insert(key,(source.clone(),target.clone()));
        weight.0=Some(target);
    }
    *work-=before-trial;
}

// Exact observational quotient of the eliminated interface.
// A right fiber is the complete residual support AND every weight
// vector, not a histogram, rank estimate or unverified fingerprint.
// Only coordinates in the eliminated interface may be removed.
fn fiber_quotient(a:&Support,b:&Support,shared:&[(usize,usize)],scope:&[Var],
    projection:&[(bool,usize)],omit:&[Var],index:&SupportIndex<'_>,work:&mut usize)
    ->Result<Option<WeightRows>,QueryError>{
    if omit.is_empty()||index.len()<2{return Ok(None);}
    if omit.iter().any(|v|match (a.scope.binary_search(v),b.scope.binary_search(v)){
        (Ok(i),Ok(j))=>!shared.contains(&(i,j)),_=>true
    }){return Ok(None);}
    let before=*work;
    graph_charge(work,a.scope.len().saturating_add(b.scope.len()).saturating_add(shared.len())
        .saturating_add(projection.len()).saturating_add(omit.len()))?;
    let keep_a=a.scope.iter().enumerate().filter_map(|(i,v)|omit.binary_search(v).is_err().then_some(i)).collect::<Vec<_>>();
    let keep_b=b.scope.iter().enumerate().filter_map(|(i,v)|omit.binary_search(v).is_err().then_some(i)).collect::<Vec<_>>();
    let residual_projection=projection.iter().map(|&(left,i)|{
        let keep=if left{&keep_a}else{&keep_b};
        keep.binary_search(&i).map(|p|(left,p)).map_err(|_|QueryError::InvalidBindings)
    }).collect::<Result<Vec<_>,_>>()?;
    let width=a.rows.values().next().map_or(0,Weight::len);
    // Exact ordered signatures: residual keys and borrowed weight
    // vectors. Key equality cannot erase zero-valued support.
    type Signature<'a>=Vec<(Vec<Key>,&'a Weight)>;
    let mut classes=BTreeMap::<Signature<'_>,usize>::new();
    let mut membership=BTreeMap::<&[Key],usize>::new();
    for (key,fiber) in index{
        graph_charge(work,fiber.len().saturating_mul(b.scope.len().saturating_add(width).saturating_add(1)))?;
        let signature=fiber.iter().map(|(row,value)|{
            let residual=keep_b.iter().map(|&i|row[i]).collect();
            (residual,*value)
        }).collect::<Vec<_>>();
        let next=classes.len();
        let id=*classes.entry(signature).or_insert(next);
        membership.insert(key.as_slice(),id);
    }
    if classes.len()==index.len(){return Ok(None);}
    let mut fibers=vec![None;classes.len()];
    for (signature,&id) in &classes{fibers[id]=Some(signature);}
    // Distributivity: within an equal right-residual class, sum left
    // weights at the same retained coordinates before multiplication.
    let mut left=BTreeMap::<(usize,Vec<Key>),Weight>::new();
    let mut original_pairs=0usize;
    for (row,value) in &a.rows{
        graph_charge(work,shared.len().saturating_add(1))?;
        let key=shared.iter().map(|&(i,_)|row[i]).collect::<Vec<_>>();
        let Some(&class)=membership.get(key.as_slice())else{continue;};
        let fiber=fibers[class].ok_or(QueryError::InvalidBindings)?;
        original_pairs=original_pairs.saturating_add(fiber.len());
        graph_charge(work,a.scope.len().saturating_add(width).saturating_add(1))?;
        let residual=keep_a.iter().map(|&i|row[i]).collect();
        use std::collections::btree_map::Entry;
        match left.entry((class,residual)){
            Entry::Vacant(e)=>{e.insert(value.clone());}
            Entry::Occupied(mut e)=>{e.get_mut().add(value)?;}
        }
    }
    let reduced_pairs=left.keys().fold(0usize,|n,(class,_)|
        n.saturating_add(fibers[*class].map_or(0,Vec::len)));
    let pair_cost=scope.len().saturating_add(1).saturating_add(width.saturating_mul(2));
    // Include failed discovery and left pre-aggregation work. Do not
    // replace the ordinary path merely because two signatures match.
    let saved=original_pairs.saturating_sub(reduced_pairs).saturating_mul(pair_cost);
    if saved<=before-*work{return Ok(None);}
    let mut rows=BTreeMap::new();let mut pool=WeightPool::default();
    for ((class,l),lv) in left{
        let fiber=fibers[class].ok_or(QueryError::InvalidBindings)?;
        graph_charge(work,fiber.len().saturating_mul(pair_cost))?;
        for (r,rv) in fiber{
            if lv.len()!=rv.len(){return Err(QueryError::InvalidBindings);}
            let values=scaled_product(&base_product(&lv,rv)?,&lv,rv,work)?;
            let key=residual_projection.iter().map(|&(is_left,i)|if is_left{l[i]}else{r[i]}).collect();
            accumulate_channels(&mut rows,key,values,&mut pool,work)?;
        }
    }
    finish_weights(&mut rows,&mut pool,work);
    Ok(Some(rows))
}
impl Support{
    // The omitted coordinates are a sorted, unique subset of scope.
    // Eliminate them in a single pass rather than allocating a factor
    // for every prefix of the projected interface.
    fn project(self,omit:&[Var],work:&mut usize)->Result<Self,QueryError>{
        if omit.windows(2).any(|p|p[0]>=p[1])||omit.iter().any(|v|self.scope.binary_search(v).is_err()){
            return Err(QueryError::InvalidBindings);
        }
        if omit.is_empty(){return Ok(self);}
        graph_charge(work,self.rows.len().saturating_mul(self.scope.len().saturating_add(1)))?;
        let keep=self.scope.iter().enumerate().filter_map(|(i,v)|omit.binary_search(v).is_err().then_some(i)).collect::<Vec<_>>();
        let scope=keep.iter().map(|&i|self.scope[i]).collect();
        let mut rows=BTreeMap::new();let mut pool=WeightPool::default();
        for (key,values) in self.rows{
            graph_charge(work,values.len())?;
            let residual=keep.iter().map(|&i|key[i]).collect();
            accumulate_channels(&mut rows,residual,values,&mut pool,work)?;
        }
        finish_weights(&mut rows,&mut pool,work);
        Ok(Self{scope,rows})
    }
    fn join(self,rhs:Self,omit:&[Var],work:&mut usize)->Result<Self,QueryError>{
        if omit.windows(2).any(|p|p[0]>=p[1])||omit.iter().any(|v|
            self.scope.binary_search(v).is_err()||rhs.scope.binary_search(v).is_err()){
            return Err(QueryError::InvalidBindings);
        }
        let (a,b)=if self.rows.len()>=rhs.rows.len(){(self,rhs)}else{(rhs,self)};
        let shared=a.scope.iter().enumerate().filter_map(|(i,v)|b.scope.binary_search(v).ok().map(|j|(i,j))).collect::<Vec<_>>();
        let scope=a.scope.iter().chain(&b.scope).copied().filter(|v|omit.binary_search(v).is_err())
            .collect::<BTreeSet<_>>().into_iter().collect::<Vec<_>>();
        let projection=scope.iter().map(|v|match a.scope.binary_search(v){
            Ok(i)=>(true,i),Err(_)=>(false,b.scope.binary_search(v).expect("union scope"))
        }).collect::<Vec<_>>();
        graph_charge(work,a.rows.len().saturating_add(b.rows.len()).saturating_mul(shared.len().saturating_add(1)))?;
        let mut index=SupportIndex::new();
        for (row,v) in &b.rows{
            index.entry(shared.iter().map(|&(_,j)|row[j]).collect()).or_default().push((row,v));
        }
        // Only a fused elimination can identify different shared
        // keys. The ordinary sparse join remains the exact fallback.
        if !omit.is_empty(){
            let mut trial=*work/2;let before=trial;
            let attempt=fiber_quotient(&a,&b,&shared,&scope,&projection,omit,&index,&mut trial);
            *work-=before-trial;
            match attempt{
                Ok(Some(rows))=>return Ok(Self{scope,rows}),
                Ok(None)|Err(QueryError::InputFactorLimit|QueryError::UncertifiedExpression|QueryError::Overflow)=>{},
                Err(e)=>return Err(e),
            }
        }
        // The equal-fiber quotient above is preferable for repeated
        // residuals. For nonidentical fibers, try a certified common
        // Newton basis along a single eliminated equality coordinate.
        if shared.len()==1&&omit.len()==1&&index.len()>=8{
            let mut trial=(*work/2).min(2_000_000);let before=trial;
            let attempt=interface::contract(&a,&b,shared[0],&scope,&projection,omit[0],&mut trial);
            *work-=before-trial;
            if let Some(rows)=attempt{return Ok(Self{scope,rows});}
        }
        // Tensor-product Newton elimination of a complete composite
        // hidden interface. Shared retained coordinates are excluded.
        if (2..=3).contains(&shared.len())&&shared.len()==omit.len()&&index.len()>=9{
            let mut trial=(*work/2).min(2_000_000);let before=trial;
            let attempt=interface::product::contract(&a,&b,&shared,&scope,&projection,omit,&mut trial);
            *work-=before-trial;
            if let Some(rows)=attempt{return Ok(Self{scope,rows});}
        }
        let mut rows=BTreeMap::new();let mut pool=WeightPool::default();let mut products=ProductCache::default();
        for (l,lv) in &a.rows{
            let key=shared.iter().map(|&(i,_)|l[i]).collect::<Vec<_>>();
            if let Some(matches)=index.get(&key){
                graph_charge(work,matches.len().saturating_mul(scope.len().saturating_add(1).saturating_add(lv.len())))?;
                for &(r,rv) in matches{
                    let values=products.multiply(lv,rv,work)?;
                    let key=projection.iter().map(|&(left,i)|if left{l[i]}else{r[i]}).collect();
                    accumulate_channels(&mut rows,key,values,&mut pool,work)?;
                }
            }
        }
        finish_weights(&mut rows,&mut pool,work);
        Ok(Self{scope,rows})
    }
}
fn support_join_order(bucket:&mut Vec<Support>,omit:&[Var],segments:&mut SegmentPool,work:&mut usize)->Result<Support,QueryError>{
    // Prefer a small connected pair. Scope-only planning is bounded
    // because the number of input factors never exceeds MAX_AXES.
    while bucket.len()>1{
        let mut best=None;
        for i in 0..bucket.len(){for j in i+1..bucket.len(){
            let a=&bucket[i];let b=&bucket[j];
            let connected=a.scope.iter().any(|v|b.scope.binary_search(v).is_ok());
            let score=(!connected,a.rows.len().saturating_mul(b.rows.len()),i,j);
            if best.map_or(true,|old|score<old){best=Some(score);}
        }}
        let (_,_,i,j)=best.ok_or(QueryError::InvalidBindings)?;
        let b=bucket.remove(j);let a=bucket.remove(i);
        let drop=if bucket.is_empty(){omit}else{&[]};
        let mut joined=a.join(b,drop,work)?;
        share_factor_segments(&mut joined,segments,work);
        bucket.push(joined);
    }
    bucket.pop().ok_or(QueryError::InvalidBindings)
}
// Group variables by their exact incidence in the current factor
// hypergraph. Classes are recomputed after each elimination; this
// allows newly identical interfaces to coalesce without a guess.
fn hidden_interfaces(factors:&[Support],first:Var,work:&mut usize)
    ->Result<BTreeMap<Vec<usize>,Vec<Var>>,QueryError>{
    let hidden=factors.iter().flat_map(|f|f.scope.iter().copied()).filter(|v|*v<first)
        .collect::<BTreeSet<_>>();
    graph_charge(work,hidden.len().saturating_mul(factors.len().saturating_add(1)))?;
    let mut classes=BTreeMap::<Vec<usize>,Vec<Var>>::new();
    for var in hidden{
        let ids=factors.iter().enumerate().filter_map(|(i,f)|f.scope.binary_search(&var).is_ok().then_some(i)).collect();
        classes.entry(ids).or_default().push(var);
    }
    Ok(classes)
}
fn projected_groups(axes:&[Vec<GraphInput<'_>>],max_groups:usize,work:&mut usize,
    channel_width:usize,mut observe:impl FnMut(usize,&Profile)->Result<Vec<ChannelValue>,QueryError>)
    ->Result<Vec<(Vec<usize>,Vec<ChannelValue>)>,QueryError>{
    if axes.is_empty()||axes.iter().any(Vec::is_empty){return Ok(Vec::new());}
    let first=axes.iter().flat_map(|a|a[0].scope.iter().copied()).max().map_or(Ok(0),|v|v.checked_add(1).ok_or(QueryError::Overflow))?;
    let mut group_vars=Vec::new();let mut factors=Vec::new();let mut segments=SegmentPool::default();
    for (i,axis) in axes.iter().enumerate(){
        let var=first.checked_add(u32::try_from(i).map_err(|_|QueryError::Overflow)?).ok_or(QueryError::Overflow)?;
        let retain=axis.len()>1;
        if retain{group_vars.push(var);}
        let mut scope=axis[0].scope.clone();if retain{scope.push(var);}
        let mut rows=BTreeMap::new();let mut pool=WeightPool::default();
        for (group,input) in axis.iter().enumerate(){
            if input.scope!=axis[0].scope{return Err(QueryError::InvalidBindings);}
            graph_charge(work,input.rows.len().saturating_mul(scope.len().saturating_add(1).saturating_add(channel_width)))?;
            let group=Key::try_from(group).map_err(|_|QueryError::Overflow)?;
            for (key,p) in &input.rows{
                let mut key=key.clone();if retain{key.push(group);}
                let value=observe(i,p)?;
                if value.len()!=channel_width{return Err(QueryError::InvalidBindings);}
                accumulate_channels(&mut rows,key,Weight::from(value),&mut pool,work)?;
            }
        }
        finish_weights(&mut rows,&mut pool,work);
        let mut factor=Support{scope,rows};
        share_factor_segments(&mut factor,&mut segments,work);
        factors.push(factor);
    }
    // Eliminate hidden variables with identical current factor
    // incidence together. No other factor can observe any coordinate
    // in the class, so their joint sum/projection is distributive.
    // Retained group coordinates are never candidates.
    loop{
        let classes=hidden_interfaces(&factors,first,work)?;
        if classes.is_empty(){break;}
        let (incidence,omit)=classes.into_iter().min_by_key(|(ids,vars)|{
            let (size,width)=ids.iter().fold((1usize,0usize),|(n,w),&i|
                (n.saturating_mul(factors[i].rows.len()),w.saturating_add(factors[i].scope.len())));
            (size,width,std::cmp::Reverse(vars.len()),vars[0])
        }).ok_or(QueryError::InvalidBindings)?;
        let mut bucket=Vec::new();let mut rest=Vec::new();
        for (i,f) in factors.into_iter().enumerate(){
            if incidence.binary_search(&i).is_ok(){bucket.push(f);}else{rest.push(f);}
        }
        factors=rest;
        let reduced=if bucket.len()==1{
            let mut factor=bucket.pop().expect("nonempty bucket").project(&omit,work)?;
            share_factor_segments(&mut factor,&mut segments,work);factor
        }else{support_join_order(&mut bucket,&omit,&mut segments,work)?};
        if reduced.rows.is_empty(){return Ok(Vec::new());}
        factors.push(reduced);
    }
    let final_support=support_join_order(&mut factors,&[],&mut segments,work)?;
    if final_support.scope!=group_vars{return Err(QueryError::InvalidBindings);}
    if final_support.rows.len()>max_groups{return Err(QueryError::GroupLimit);}
    graph_charge(work,final_support.rows.len().saturating_mul(axes.len().saturating_add(1).saturating_add(channel_width)))?;
    final_support.rows.into_iter().map(|(row,values)|{
        let mut pos=0;
        let ix=axes.iter().map(|axis|{
            if axis.len()==1{return Ok(0);}
            let i=usize::try_from(row[pos]).map_err(|_|QueryError::Overflow)?;pos+=1;
            if i>=axis.len(){return Err(QueryError::InvalidBindings);}Ok(i)
        }).collect::<Result<Vec<_>,QueryError>>()?;
        Ok((ix,values.to_vec()))
    }).collect()
}
fn reachable_groups(axes:&[Vec<GraphInput<'_>>],max_groups:usize,work:&mut usize)->Result<Vec<Vec<usize>>,QueryError>{
    Ok(projected_groups(axes,max_groups,work,0,|_,_|Ok(Vec::new()))?.into_iter().map(|(ix,_)|ix).collect())
}

// An observation is a separable product of local profile statistics.
// Intern exact vectors of local requests, so identical products across
// SUM, COUNT, AVG and repeated outputs need only one channel.
#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
enum Observation{Rows,Valid(usize),Moment(usize,usize)}
#[derive(Clone)]
enum ProjectedOutput{Star(usize),Expression{kind:Agg,valid:usize,terms:Vec<(i128,usize)>}}
fn intern_observation(channels:&mut Vec<Vec<Observation>>,ids:&mut BTreeMap<Vec<Observation>,usize>,
    key:Vec<Observation>,work:&mut usize)->Result<usize,QueryError>{
    graph_charge(work,key.len().saturating_add(1))?;
    if let Some(&i)=ids.get(&key){return Ok(i);}
    if channels.len()>=1024{return Err(QueryError::InputFactorLimit);}
    let i=channels.len();ids.insert(key.clone(),i);channels.push(key);Ok(i)
}
fn natural(v:&[ChannelValue],i:usize)->Result<u128,QueryError>{
    match v.get(i){Some(ChannelValue::Natural(n))=>Ok(*n),_=>Err(QueryError::InvalidBindings)}
}
fn signed(v:&[ChannelValue],i:usize)->Result<i128,QueryError>{
    match v.get(i){Some(ChannelValue::Signed(n))=>Ok(*n),_=>Err(QueryError::InvalidBindings)}
}
// Exact local integer rank quotient. Rows are signed observation
// channels, columns are ALL profiles on one axis. Elementary row
// operations are compensated by inverse column operations on U:
// original = U * basis. No sampled or floating rank is admitted.
pub(in crate::database::factorized_join) fn observation_basis(matrix:Vec<Vec<i128>>,work:&mut usize)->Result<Option<(Vec<Vec<i128>>,Vec<Vec<i128>>)>,QueryError>{
    let m=matrix.len();let n=matrix.first().map_or(0,Vec::len);
    if !(2..=crate::tensor::MAX_DIM).contains(&m)||n==0||matrix.iter().any(|r|r.len()!=n){return Ok(None);}
    graph_charge(work,m.saturating_mul(n).saturating_add(m.saturating_mul(m)))?;
    let mut v=matrix.clone();
    let mut u=vec![vec![0i128;m];m];
    for i in 0..m{u[i][i]=1;}
    let mut rank=0;
    for col in 0..n{
        if rank==m{return Ok(None);}
        graph_charge(work,m-rank)?;
        let Some(p)=(rank..m).find(|&i|v[i][col]!=0)else{continue;};
        graph_charge(work,m.saturating_add(1))?;
        v.swap(rank,p);for row in &mut u{row.swap(rank,p);}
        for i in rank+1..m{
            while v[i][col]!=0{
                graph_charge(work,m.saturating_add(n).saturating_add(m).saturating_add(1))?;
                let q=v[i][col].checked_div(v[rank][col]).ok_or(QueryError::UncertifiedExpression)?;
                for j in 0..n{
                    let delta=q.checked_mul(v[rank][j]).ok_or(QueryError::UncertifiedExpression)?;
                    v[i][j]=v[i][j].checked_sub(delta).ok_or(QueryError::UncertifiedExpression)?;
                }
                for row in &mut u{
                    let delta=q.checked_mul(row[i]).ok_or(QueryError::UncertifiedExpression)?;
                    row[rank]=row[rank].checked_add(delta).ok_or(QueryError::UncertifiedExpression)?;
                }
                if v[i][col]!=0{v.swap(rank,i);for row in &mut u{row.swap(rank,i);}}
            }
        }
        rank+=1;
    }
    if rank==m{return Ok(None);}
    graph_charge(work,m.saturating_mul(n).saturating_mul(rank.saturating_add(2)))?;
    if v[rank..].iter().any(|r|r.iter().any(|&x|x!=0)){return Err(QueryError::UncertifiedExpression);}
    v.truncate(rank);for row in &mut u{row.truncate(rank);}
    // Independent checked reconstruction across the complete snapshot,
    // including zero rows and all local grouping partitions.
    for i in 0..m{for j in 0..n{
        let mut sum=0i128;
        for k in 0..rank{
            sum=sum.checked_add(u[i][k].checked_mul(v[k][j]).ok_or(QueryError::UncertifiedExpression)?)
                .ok_or(QueryError::UncertifiedExpression)?;
        }
        if sum!=matrix[i][j]{return Err(QueryError::UncertifiedExpression);}
    }}
    Ok(Some((u,v)))
}
fn observe_channel(c:Observation,p:&Profile)->Result<ChannelValue,QueryError>{
    Ok(match c{
        Observation::Rows=>ChannelValue::Natural(p.n),
        Observation::Valid(s)=>ChannelValue::Natural(p.moments[s].n),
        Observation::Moment(s,i)=>{
            let m=&p.moments[s];
            ChannelValue::Signed(if m.n==0{0}else{m.sums[i].ok_or(QueryError::UncertifiedExpression)?})
        }
    })
}
// A channel retains a local coordinate on every axis. Basis IDs
// are axis-local; an immutable certified row can be reused by many
// separable products. COUNT/support never enter a signed basis.
#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
enum RankCoordinate{Original(Observation),Basis(usize)}
impl RankCoordinate{
    fn signed(self)->bool{matches!(self,Self::Basis(_)|Self::Original(Observation::Moment(..)))}
}
struct RankedObservations{
    channels:Vec<Vec<RankCoordinate>>,
    basis:Vec<Vec<std::sync::Arc<[i128]>>>,
    requests:Vec<ProjectedOutput>,
    reduced_axes:Vec<usize>,
}
impl RankedObservations{
    fn original(observations:&[Vec<Observation>],requests:&[ProjectedOutput],axes:usize)->Self{
        Self{
            channels:observations.iter().map(|c|c.iter().copied().map(RankCoordinate::Original).collect()).collect(),
            basis:vec![Vec::new();axes],requests:requests.to_vec(),reduced_axes:Vec::new(),
        }
    }
    fn observe(&self,axis:usize,c:RankCoordinate,row:usize,p:&Profile)->Result<ChannelValue,QueryError>{
        match c{
            RankCoordinate::Original(o)=>observe_channel(o,p),
            RankCoordinate::Basis(i)=>self.basis[axis].get(i).and_then(|b|b.get(row)).copied()
                .map(ChannelValue::Signed).ok_or(QueryError::InvalidBindings),
        }
    }
}
fn rewrite_observations(requests:&[ProjectedOutput],map:&[Vec<(i128,usize)>],work:&mut usize)
    ->Result<Vec<ProjectedOutput>,QueryError>{
    let direct=|i:usize|match map[i].as_slice(){[(1,id)]=>Ok(*id),_=>Err(QueryError::InvalidBindings)};
    requests.iter().map(|r|Ok(match r{
        ProjectedOutput::Star(i)=>ProjectedOutput::Star(direct(*i)?),
        ProjectedOutput::Expression{kind,valid,terms}=>{
            let mut out=BTreeMap::<usize,i128>::new();
            for &(c,i) in terms{
                graph_charge(work,map[i].len().saturating_add(1))?;
                for &(a,j) in &map[i]{
                    let delta=c.checked_mul(a).ok_or(QueryError::UncertifiedExpression)?;
                    let sum=out.get(&j).copied().unwrap_or(0).checked_add(delta).ok_or(QueryError::UncertifiedExpression)?;
                    if sum==0{out.remove(&j);}else{out.insert(j,sum);}
                }
            }
            ProjectedOutput::Expression{kind:*kind,valid:direct(*valid)?,terms:out.into_iter().map(|(i,c)|(c,i)).collect()}
        }
    })).collect()
}
fn rank_buckets(plan:&RankedObservations,axis:usize,work:&mut usize)
    ->Result<Vec<Vec<usize>>,QueryError>{
    let mut buckets=BTreeMap::<Vec<RankCoordinate>,Vec<usize>>::new();
    for (i,c) in plan.channels.iter().enumerate(){
        graph_charge(work,c.len().saturating_add(1))?;
        if !c.iter().all(|v|v.signed()){continue;}
        let key=c.iter().enumerate().filter_map(|(j,&v)|(j!=axis).then_some(v)).collect();
        buckets.entry(key).or_default().push(i);
    }
    let mut groups=buckets.into_values().filter(|v|v.len()>1).collect::<Vec<_>>();
    // Canonical ordering makes the same local family reusable across
    // different other-axis multipliers, including transformed ones.
    for block in &mut groups{block.sort_by_key(|&i|plan.channels[i][axis]);}
    Ok(groups)
}
type LocalCertificate=(Vec<Vec<i128>>,Vec<usize>);
fn rank_stage(axes:&[Vec<GraphInput<'_>>],plan:&RankedObservations,axis:usize,
    groups:Vec<Vec<usize>>,work:&mut usize)->Result<Option<RankedObservations>,QueryError>{
    if groups.is_empty(){return Ok(None);}
    let n=axes[axis].iter().map(|a|a.rows.len()).sum::<usize>();
    graph_charge(work,plan.channels.len().saturating_mul(axes.len().saturating_add(1))
        .saturating_add(plan.basis.iter().map(Vec::len).sum::<usize>()))?;
    let mut basis=plan.basis.clone();
    let mut channels=Vec::new();let mut map=vec![Vec::new();plan.channels.len()];
    let mut handled=vec![false;plan.channels.len()];
    let mut cache=BTreeMap::<Vec<RankCoordinate>,Option<LocalCertificate>>::new();
    for group in groups{
        for block in group.chunks(crate::tensor::MAX_DIM){
            if block.len()<2{continue;}
            graph_charge(work,block.len().saturating_mul(2))?;
            let key=block.iter().map(|&i|plan.channels[i][axis]).collect::<Vec<_>>();
            if !cache.contains_key(&key){
                graph_charge(work,key.len().saturating_mul(n))?;
                let matrix=key.iter().map(|&c|axes[axis].iter().flat_map(|a|a.rows.iter()).enumerate().map(|(row,(_,p))|
                    match plan.observe(axis,c,row,p)?{
                        ChannelValue::Signed(v)=>Ok(v),_=>Err(QueryError::InvalidBindings)
                    }).collect::<Result<Vec<_>,QueryError>>()).collect::<Result<Vec<_>,QueryError>>()?;
                let certificate=if let Some((u,rows))=observation_basis(matrix,work)?{
                    let mut ids=Vec::new();
                    for row in rows{
                        let id=basis[axis].len();
                        basis[axis].push(std::sync::Arc::from(row));ids.push(id);
                    }
                    Some((u,ids))
                }else{None};
                cache.insert(key.clone(),certificate);
            }
            if let Some((u,ids))=cache.get(&key).and_then(Option::as_ref){
                graph_charge(work,ids.len().saturating_mul(axes.len()).saturating_add(block.len().saturating_mul(ids.len().saturating_add(1))))?;
                let start=channels.len();
                for &id in ids{
                    let mut c=plan.channels[block[0]].clone();c[axis]=RankCoordinate::Basis(id);channels.push(c);
                }
                for (j,&i) in block.iter().enumerate(){
                    handled[i]=true;
                    map[i]=u[j].iter().enumerate().filter_map(|(k,&c)|(c!=0).then_some((c,start+k))).collect();
                }
            }
        }
    }
    for i in 0..plan.channels.len(){if !handled[i]{
        let j=channels.len();channels.push(plan.channels[i].clone());map[i].push((1,j));
    }}
    if channels.len()>=plan.channels.len(){return Ok(None);}
    let requests=rewrite_observations(&plan.requests,&map,work)?;
    let mut reduced_axes=plan.reduced_axes.clone();reduced_axes.push(axis);
    Ok(Some(RankedObservations{channels,basis,requests,reduced_axes}))
}
fn projected_term_count(requests:&[ProjectedOutput])->usize{
    requests.iter().fold(0usize,|n,v|n.saturating_add(match v{
        ProjectedOutput::Star(_)=>1,ProjectedOutput::Expression{terms,..}=>terms.len().saturating_add(1)
    }))
}
fn rank_observations(axes:&[Vec<GraphInput<'_>>],observations:&[Vec<Observation>],
    requests:&[ProjectedOutput],max_groups:usize,work:&mut usize)->Result<Option<RankedObservations>,QueryError>{
    if observations.len()<2||axes.is_empty(){return Ok(None);}
    let before=*work;
    let input=axes.iter().flat_map(|a|a.iter()).map(|a|a.rows.len()).sum::<usize>();
    let groups=axes.iter().fold(1usize,|n,a|n.saturating_mul(a.len())).min(max_groups);
    let old=projected_term_count(requests);
    graph_charge(work,observations.len().saturating_mul(axes.len().saturating_add(1)).saturating_add(old))?;
    let mut plan=RankedObservations::original(observations,requests,axes.len());
    // Each admitted stage strictly reduces channel width. Re-score
    // after each stage: a common basis can expose dependencies on
    // another axis which did not share original observation IDs.
    // Two sweeps bound discovery even when many axes are eligible.
    'sweeps: for _ in 0..2{
        let start=plan.channels.len();
        let mut pending=(0..axes.len()).collect::<BTreeSet<_>>();
        while !pending.is_empty(){
            let mut best=None;
            for &axis in &pending{
                let buckets=match rank_buckets(&plan,axis,work){
                    Ok(v)=>v,Err(QueryError::InputFactorLimit)=>break 'sweeps,Err(e)=>return Err(e),
                };
                let score=buckets.iter().map(|v|v.len()-1).sum::<usize>();
                let size=axes[axis].iter().map(|a|a.rows.len()).sum::<usize>();
                let key=(score,std::cmp::Reverse(size),std::cmp::Reverse(axis));
                if score>0&&best.as_ref().map_or(true,|(old,_,_)|key>*old){best=Some((key,axis,buckets));}
            }
            let Some((_,axis,buckets))=best else{break;};
            pending.remove(&axis);
            match rank_stage(axes,&plan,axis,buckets,work){
                Ok(Some(next))=>plan=next,
                Ok(None)|Err(QueryError::UncertifiedExpression|QueryError::Overflow)=>{},
                Err(QueryError::InputFactorLimit)=>break 'sweeps,
                Err(e)=>return Err(e),
            }
        }
        if plan.channels.len()==start{break;}
    }
    if plan.channels.len()>=observations.len(){return Ok(None);}
    // Full discovery and coefficient rewrite costs are charged even
    // when an attempted stage was discarded. This is a conservative
    // logical admission estimate, not a measured runtime guarantee.
    let new=projected_term_count(&plan.requests);
    let savings=(observations.len()-plan.channels.len()).saturating_mul(input.saturating_add(groups));
    let gain=savings.saturating_add(old.saturating_sub(new).saturating_mul(groups));
    let cost=(before-*work).saturating_add(new.saturating_sub(old).saturating_mul(groups));
    if gain<=cost{return Ok(None);}
    Ok(Some(plan))
}
fn contract_observations(axes:&[Vec<GraphInput<'_>>],observations:&[Vec<Observation>],
    ranked:Option<&RankedObservations>,max_groups:usize,work:&mut usize)
    ->Result<Vec<(Vec<usize>,Vec<ChannelValue>)>,QueryError>{
    if let Some(plan)=ranked{
        let mut ordinal=vec![0usize;axes.len()];
        projected_groups(axes,max_groups,work,plan.channels.len(),|axis,p|{
            let row=ordinal[axis];ordinal[axis]+=1;
            plan.channels.iter().map(|c|plan.observe(axis,c[axis],row,p)).collect()
        })
    }else{
        let signed_channels=observations.iter().map(|c|c.iter().any(|o|matches!(o,Observation::Moment(..)))).collect::<Vec<_>>();
        projected_groups(axes,max_groups,work,observations.len(),|axis,p|
            observations.iter().zip(&signed_channels).map(|(c,&signed)|{
                let value=observe_channel(c[axis],p)?;
                match value{
                    ChannelValue::Natural(n) if signed=>Ok(ChannelValue::Signed(i128::try_from(n).map_err(|_|QueryError::Overflow)?)),
                    v=>Ok(v),
                }
            }).collect())
    }
}
fn unified_grouped(axes:&[Vec<GraphInput<'_>>],plans:&[MultiOp],kinds:&[Agg],outputs:&[GroupOutput],
    ops:&[Vec<LocalOp>],max_groups:usize,limit:usize,work:&mut usize)->Result<Vec<Vec<Value>>,QueryError>{
    if axes.iter().any(Vec::is_empty){return Ok(Vec::new());}
    // One conservative scalar certificate for the whole query. If it
    // fails, the existing narrower per-group guards may still succeed.
    let mut bounds=Vec::new();
    for (axis,ops) in axes.iter().zip(ops){
        let mut stats=ops.iter().map(|op|initial(op.kind)).collect::<Vec<_>>();
        for input in axis{
            graph_charge(work,input.rows.len().saturating_mul(ops.len().saturating_add(1)))?;
            for (_,profile) in &input.rows{
                for ((dst,op),v) in stats.iter_mut().zip(ops).zip(&profile.stats){
                    weighted(dst,op.kind,v,1)?;
                }
            }
        }
        bounds.push(Profile{pairs:Vec::new(),n:0,groups:Vec::new(),stats,moments:Vec::new()});
    }
    let refs=bounds.iter().collect::<Vec<_>>();
    let mut channels=Vec::new();let mut ids=BTreeMap::new();let mut requests=Vec::new();
    for plan in plans{
        requests.push(match plan{
            MultiOp::Star=>ProjectedOutput::Star(intern_observation(&mut channels,&mut ids,vec![Observation::Rows;axes.len()],work)?),
            MultiOp::Expression{kind,guard,slots,terms,..}=>{
                range(guard,&refs)?;
                let valid=intern_observation(&mut channels,&mut ids,slots.iter().copied().map(Observation::Valid).collect(),work)?;
                let terms=terms.iter().map(|t|{
                    let key=slots.iter().zip(&t.indices).map(|(&s,&i)|Observation::Moment(s,i)).collect();
                    Ok((t.coefficient,intern_observation(&mut channels,&mut ids,key,work)?))
                }).collect::<Result<Vec<_>,QueryError>>()?;
                ProjectedOutput::Expression{kind:*kind,valid,terms}
            }
        });
    }
    // Discovery is optional and charged, including unsuccessful
    // attempts. Reserve the majority of the weighted path's budget.
    let mut trial=(*work/4).min(1_048_576);let before=trial;
    let ranked=match rank_observations(axes,&channels,&requests,max_groups,&mut trial){
        Ok(v)=>v,
        Err(QueryError::InputFactorLimit|QueryError::UncertifiedExpression|QueryError::Overflow)=>None,
        Err(e)=>return Err(e),
    };
    *work-=before-trial;
    // Include final coefficient reconstruction in the speculative
    // transaction. Overflow there must also retry the original weighted
    // plan, not unnecessarily discard it for a per-group fallback.
    if let Some(plan)=ranked.as_ref(){
        let mut trial=*work/2;let before=trial;
        let result=contract_observations(axes,&channels,Some(plan),max_groups,&mut trial)
            .and_then(|rows|finalize_observations(axes,plans,kinds,outputs,&plan.requests,rows,limit,&mut trial));
        *work-=before-trial;
        match result{
            Ok(rows)=>return Ok(rows),
            Err(QueryError::InputFactorLimit|QueryError::UncertifiedExpression|QueryError::Overflow)=>{},
            Err(e)=>return Err(e),
        }
    }
    let result=contract_observations(axes,&channels,None,max_groups,work)?;
    finalize_observations(axes,plans,kinds,outputs,&requests,result,limit,work)
}
fn finalize_observations(axes:&[Vec<GraphInput<'_>>],plans:&[MultiOp],kinds:&[Agg],outputs:&[GroupOutput],
    requests:&[ProjectedOutput],result:Vec<(Vec<usize>,Vec<ChannelValue>)>,limit:usize,work:&mut usize)
    ->Result<Vec<Vec<Value>>,QueryError>{
    if result.len()>limit{return Err(QueryError::InputFactorLimit);}
    let mut rows=Vec::with_capacity(result.len());
    for (ix,values) in result{
        graph_charge(work,outputs.len().saturating_add(axes.len()).saturating_add(requests.iter().map(|r|match r{
            ProjectedOutput::Star(_)=>1,ProjectedOutput::Expression{terms,..}=>terms.len().saturating_add(1)
        }).sum::<usize>()).max(1))?;
        let keys=ix.iter().enumerate().flat_map(|(s,&i)|axes[s][i].rows[0].1.groups.iter().cloned()).collect::<Vec<_>>();
        let mut states=fresh_states(kinds);
        for (state,request) in states.iter_mut().zip(requests){
            match request{
                ProjectedOutput::Star(i)=>state.value=Value::Count(natural(&values,*i)?),
                ProjectedOutput::Expression{kind,valid,terms}=>{
                    let n=natural(&values,*valid)?;
                    if *kind==Agg::Count{state.value=Value::Count(n);continue;}
                    if n==0{continue;}
                    let sum=terms.iter().try_fold(0i128,|sum,(c,i)|{
                        let delta=c.checked_mul(signed(&values,*i)?).ok_or(QueryError::UncertifiedExpression)?;
                        sum.checked_add(delta).ok_or(QueryError::UncertifiedExpression)
                    })?;
                    state.value=Value::Integer(sum);
                    if *kind==Agg::Avg{state.valid=n;}
                }
            }
        }
        rows.push(output_row(&keys,states,plans,outputs)?);
    }
    Ok(rows)
}

// General equality graph: restrict each local factor to its selected
// group partition, then run the ordinary forest/separator/network
// contraction. A group exists iff its independent row-count channel
// is nonzero, even when every measure is NULL or cancels to zero.
fn grouped_graph(sides:&[Side],layout:&GraphLayout,plans:&[MultiOp],kinds:&[Agg],outputs:&[GroupOutput],
    ops:&[Vec<LocalOp>],max_groups:usize,limit:usize)->Result<Vec<Vec<Value>>,QueryError>
{
    let mut work=MAX_GRAPH_WORK;
    let axes=grouped_graph_inputs(sides,layout,&mut work)?;
    // The projected weighted plan is speculative. Keep the existing
    // per-group rank/separator path if its global guards or work fail.
    if !plans.is_empty(){
        let mut optional=work/2;let before=optional;
        let result=unified_grouped(&axes,plans,kinds,outputs,ops,max_groups,limit,&mut optional);
        work-=before-optional;
        match result{
            Ok(rows)=>return Ok(rows),
            Err(QueryError::InputFactorLimit|QueryError::UncertifiedExpression|QueryError::Overflow)=>{},
            Err(e)=>return Err(e),
        }
    }
    let mut rows=Vec::new();
    // Reserve half the available allowance when the old bounded path
    // is admissible. Failed optional support discovery is charged.
    let candidate_bound=axes.iter().try_fold(1usize,|n,a|n.checked_mul(a.len()));
    let fallback=candidate_bound.is_some_and(|n|n<=limit);
    let mut optional=if fallback{work/2}else{work};
    let before=optional;
    let support=reachable_groups(&axes,max_groups,&mut optional);
    work-=before-optional;
    let mut emit=|ix:&[usize],known_support:bool|->Result<(),QueryError>{
        let inputs=ix.iter().enumerate().map(|(s,&i)|&axes[s][i]).collect::<Vec<_>>();
        if known_support&&plans.is_empty(){
            graph_charge(&mut work,outputs.len().saturating_add(inputs.len()).max(1))?;
        }else{
            graph_charge(&mut work,inputs.iter().zip(ops).fold(1usize,|n,(input,ops)|
                n.saturating_add(input.rows.len().saturating_mul(ops.len().saturating_add(1)))))?;
        }
        let mut states=fresh_states(kinds);
        if graph_aggregate(plans,&mut states,&inputs,ops,limit,&mut work,known_support)?{
            if rows.len()>=max_groups{return Err(QueryError::GroupLimit);}
            let keys=inputs.iter().flat_map(|input|input.rows[0].1.groups.iter().cloned()).collect::<Vec<_>>();
            rows.push(output_row(&keys,states,plans,outputs)?);
        }
        Ok(())
    };
    match support{
        Ok(groups)=>{
            if groups.len()>limit{return Err(QueryError::InputFactorLimit);}
            for ix in groups{emit(&ix,true)?;}
        },
        Err(QueryError::InputFactorLimit) if fallback=>{
            let mut remaining=limit;choices(&axes,&mut remaining,|ix|emit(ix,false))?;
        }
        Err(e)=>return Err(e),
    }
    Ok(rows)
}

pub(in crate::database::factorized_join) fn select(db:&Database,s:&Select,domains:&[Vec<LogicalType>],
    dictionaries:&[Dictionary],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
    filters:&[Option<Predicate>],equalities:&[(ColumnRef,ColumnRef)],recodes:&KeyRecodes)
    ->Result<ResultSet,DatabaseError>
{
    if crate::database::statistical_aggregate::has_statistics(s){
        return select_statistical_graph(db,s,domains,dictionaries,bind,filters,equalities,recodes);
    }
    let mut applied=false;
    match select_impl(db,s,domains,dictionaries,bind,filters,equalities,recodes,true,&mut applied){
        Err(DatabaseError::Query(QueryError::UncertifiedExpression|QueryError::Overflow|QueryError::InputFactorLimit)) if applied=>{
            // A transformed observation can exceed checked integer or
            // profile limits even when the previous plan succeeds.
            // Replan once without this optional elimination, from the
            // same read-only snapshot. No partial result is published.
            let mut ignored=false;
            select_impl(db,s,domains,dictionaries,bind,filters,equalities,recodes,false,&mut ignored)
        }
        result=>result,
    }
}

fn select_impl(db:&Database,s:&Select,domains:&[Vec<LogicalType>],
    dictionaries:&[Dictionary],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
    filters:&[Option<Predicate>],equalities:&[(ColumnRef,ColumnRef)],recodes:&KeyRecodes,
    eliminate:bool,applied:&mut bool)->Result<ResultSet,DatabaseError>
{
    let n=domains.len();
    if !(3..=MAX_AXES).contains(&n)||s.joins.iter().any(|j|*j!=JoinType::Inner){
        return Err(error("multiway tensor aggregation requires 3–8 inner inputs"));
    }
    let mut groups=vec![Vec::<usize>::new();n];
    for name in &s.groups{
        let c=bind(name)?;
        if !groups[c.relation].contains(&c.column){groups[c.relation].push(c.column);}
    }
    let grouped=groups.iter().any(|g|!g.is_empty());
    let group_pos=|c:ColumnRef|->Result<usize,DatabaseError>{
        groups[c.relation].iter().position(|&i|i==c.column)
            .map(|i|i+groups[..c.relation].iter().map(Vec::len).sum::<usize>())
            .ok_or_else(||error("column must appear in GROUP BY"))
    };
    let common=common_keys(n,equalities,recodes).ok();
    let layout=if common.is_none(){Some(graph_layout(n,equalities,recodes)?)}else{None};
    let keys=if let Some(keys)=&common{keys}else{&layout.as_ref().expect("graph layout").keys};
    let mut ops=vec![Vec::new();n];let mut specs=vec![Vec::new();n];
    let mut plans=Vec::new();let mut headings=Vec::new();let mut kinds=Vec::new();let mut outputs=Vec::new();
    for (item,alias) in s.items.iter().zip(&s.aliases){
        if let Item::Column(name)=item{
            outputs.push(GroupOutput::Key(group_pos(bind(name)?)?));
            headings.push(alias.clone().unwrap_or_else(||name.column.clone()));
            continue;
        }
        let (kind,plan,label)=match item{
            Item::Aggregate(Agg::Count,None)=>(Agg::Count,MultiOp::Star,"count(*)".to_string()),
            Item::Aggregate(a,Some(name))=>{
                let e=Scalar::Column(name.clone());
                let label=match a{Agg::Count=>"count",Agg::Avg=>"avg",_=>"sum"};
                (*a,MultiOp::bind(*a,&e,domains,bind,&mut ops,&mut specs,eliminate,applied)?,
                    format!("{label}({})",name.column))
            }
            Item::AggregateExpression(a,e)=>{
                let label=match a{Agg::Count=>"count",Agg::Avg=>"avg",_=>"sum"};
                (*a,MultiOp::bind(*a,e,domains,bind,&mut ops,&mut specs,eliminate,applied)?,
                    format!("{label}({})",e.label()))
            }
            _=>return Err(error("multiway algebraic join requires scalar SUM, COUNT or AVG outputs")),
        };
        outputs.push(GroupOutput::Agg(plans.len()));
        plans.push(plan);headings.push(alias.clone().unwrap_or(label));kinds.push(kind);
    }
    let order=bind_order(&s.order,&headings,|name|{
        let k=group_pos(bind(name)?)?;
        if let Some(i)=outputs.iter().position(|o|matches!(o,GroupOutput::Key(i) if *i==k)){return Ok(i);}
        let i=outputs.len();outputs.push(GroupOutput::Key(k));Ok(i)
    })?;
    // Bound result-state accounting including hidden ORDER BY columns.
    let width=outputs.len().saturating_add(plans.len().saturating_mul(3)).max(1);
    let max_groups=db.limits.max_groups.min(MAX_GRAPH_WORK/width);
    if !grouped&&max_groups==0{return Err(QueryError::GroupLimit.into());}
    let mut sides=Vec::with_capacity(n);
    let mut remaining=db.limits.max_factor_rows;
    for i in 0..n{
        let mut table=db.catalog[&s.relations[i].table].table.query_view(cache_limit())?;
        let side=collect(&mut table,&domains[i],&dictionaries[i],filters[i].as_ref(),&keys[i],
            &groups[i],&ops[i],&specs[i],false,remaining,&[])?;
        let profiles=side.profiles.values().try_fold(0usize,|n,b|n.checked_add(b.len())).ok_or(QueryError::Overflow)?;
        remaining=remaining.checked_sub(profiles).ok_or(QueryError::InputFactorLimit)?;
        sides.push(side);
    }
    if grouped{
        let rows=if let Some(layout)=&layout{
            grouped_graph(&sides,layout,&plans,&kinds,&outputs,&ops,max_groups,db.limits.max_factor_rows)?
        }else{
            grouped_common(&sides,&plans,&kinds,&outputs,max_groups,db.limits.max_factor_rows)?
        };
        return finish_rows(rows,headings,&order,s.offset,s.limit,db.limits.max_result_rows);
    }
    let mut values=fresh_states(&kinds);
    if let Some(layout)=layout{
        let inputs=graph_inputs(&sides,&layout)?;
        let refs=inputs.iter().collect::<Vec<_>>();
        let mut work=MAX_GRAPH_WORK;
        graph_aggregate(&plans,&mut values,&refs,&ops,db.limits.max_factor_rows,&mut work,false)?;
        let row=output_row(&[],values,&plans,&outputs)?;
        return finish_rows(vec![row],headings,&order,s.offset,s.limit,db.limits.max_result_rows);
    }
    let anchor=(0..n).min_by_key(|&i|sides[i].profiles.len()).expect("multiway inputs");
    let empty:GroupKey=Vec::new();
    // Batch only matching key profiles, not joined row tuples. Each
    // certificate expires at the batch boundary; no cross-query reuse.
    let mut batch=Vec::with_capacity(REACHABLE_BATCH);
    for k in sides[anchor].profiles.keys(){
        if k.is_none(){continue;}
        let profiles:Option<Vec<&Profile>>=sides.iter().map(|side|
            side.profiles.get(k)?.get(&empty)).collect();
        if let Some(profiles)=profiles{
            batch.push(profiles);
            if batch.len()==REACHABLE_BATCH{
                for (p,v) in plans.iter().zip(&mut values){p.merge_batch(v,&batch)?;}
                batch.clear();
            }
        }
    }
    if !batch.is_empty(){
        for (p,v) in plans.iter().zip(&mut values){p.merge_batch(v,&batch)?;}
    }
    let row=output_row(&[],values,&plans,&outputs)?;
    finish_rows(vec![row],headings,&order,s.offset,s.limit,db.limits.max_result_rows)
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn reachable_basis_reduces_actual_interfaces_exactly(){
        let axes=4;let rows=16;
        // Full local width four, but every actual row on every axis
        // belongs to a one-dimensional integer span.
        let matrices:Vec<Vec<Vec<i128>>>=(0..axes).map(|s|(0..rows).map(|r|
            (0..4).map(|i|(r as i128+1)*(i as i128+1)*(s as i128+1)).collect()
        ).collect()).collect();
        let terms:Vec<_>=(0..128).map(|i|MultiTerm{
            coefficient:if i%3==0{-2}else{1},
            indices:vec![i/64,(i/16)%4,(i/4)%4,i%4],
        }).collect();
        let plan=reachable_plan(matrices.clone(),&terms,None).expect("profitable reachable basis");
        assert!(plan.terms.len()<=1);
        assert!(plan.coordinates.iter().all(|m|m.iter().all(|r|r.len()==1)));
        for row in 0..rows{
            let direct:i128=terms.iter().map(|t|
                t.indices.iter().enumerate().fold(t.coefficient,|v,(s,&i)|v*matrices[s][row][i])
            ).sum();
            assert_eq!(plan.contract(row),Some(direct));
        }
    }
    #[test]
    fn reachable_rejects_small_or_invalid_batches(){
        let terms:Vec<_>=(0..4).map(|i|MultiTerm{coefficient:1,indices:vec![i,i,i]}).collect();
        assert!(reachable_plan(vec![vec![vec![1;4];3];3],&terms,None).is_none());
        let mut bad=vec![vec![vec![1;4];4];3];bad[0][2].pop();
        assert!(reachable_plan(bad,&terms,None).is_none());
    }
    #[test]
    fn multiway_observation_batches_preserve_sql_results(){
        let mut db=Database::new(Limits::default());
        for t in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {t} (k BIGINT,x BIGINT,y BIGINT)")).unwrap();
            let rows=(1..=35).map(|k|format!("({k},1,2),({k},NULL,3)")).collect::<Vec<_>>().join(",");
            db.execute(&format!("INSERT INTO {t} VALUES {rows}")).unwrap();
        }
        let q="SELECT SUM(a.x*b.x*c.x+a.y*b.y*c.y), COUNT(a.x*b.x*c.x), COUNT(*) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(315),Value::Count(35),Value::Count(280)]]);
        let q="SELECT SUM(a.x*b.x*c.x+a.y*b.y*c.y), COUNT(a.x*b.x*c.x) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k WHERE a.k>32";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(27),Value::Count(3)]]);
    }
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
    fn pre_scan_observation_elimination_preserves_strict_sql_semantics(){
        let mut db=Database::new(Limits::default());
        for t in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {t} (k BIGINT,x BIGINT)")).unwrap();
        }
        db.execute("INSERT INTO a VALUES (1,2),(1,3),(1,NULL),(2,5)").unwrap();
        db.execute("INSERT INTO b VALUES (1,4),(1,6),(1,NULL)").unwrap();
        db.execute("INSERT INTO c VALUES (1,7),(1,8),(1,NULL)").unwrap();
        let join="FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k";
        let e="(2*a.x)*b.x+(3*a.x)*c.x";
        let q=format!("SELECT SUM({e}), COUNT({e}), COUNT(*) {join}");
        let ResultSet::Rows{rows,..}=db.execute(&q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(650),Value::Count(8),Value::Count(27)]]);
        let e="(a.x-a.x)*b.x+((a.x-a.x)*2)*c.x";
        let q=format!("SELECT SUM({e}), COUNT({e}) {join}");
        let ResultSet::Rows{rows,..}=db.execute(&q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(0),Value::Count(8)]]);
        let q=format!("SELECT SUM({e}), COUNT({e}) {join} WHERE a.k=2");
        let ResultSet::Rows{rows,..}=db.execute(&q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Null,Value::Count(0)]]);
    }
    #[test]
    fn recursive_interfaces_preserve_local_products_and_nulls(){
        let mut db=Database::new(Limits::default());
        for t in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {t} (k BIGINT,x BIGINT,y BIGINT)")).unwrap();
        }
        db.execute("INSERT INTO a VALUES (1,2,1),(1,3,2),(1,4,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,1,7),(1,2,8)").unwrap();
        db.execute("INSERT INTO c VALUES (1,2,0),(1,3,0)").unwrap();
        let e="((a.x+a.y)*b.x+(a.x-a.y)*(b.x+0))*c.x";
        let q=format!("SELECT SUM(({e})*({e})), COUNT({e}), COUNT(*) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k");
        let ResultSet::Rows{rows,..}=db.execute(&q).unwrap()else{panic!("expected rows")};
        // (2*a.x*b.x*c.x)^2 on the original joint validity mask.
        assert_eq!(rows,vec![vec![Value::Integer(3380),Value::Count(8),Value::Count(12)]]);
    }
    #[test]
    fn graph_chain_aggregates_without_shared_global_key(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE a (k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b (k BIGINT,j BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE c (j BIGINT,x BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,2),(1,3),(2,9),(NULL,99)").unwrap();
        db.execute("INSERT INTO b VALUES (1,10,4),(1,20,5),(2,30,7),(1,10,NULL)").unwrap();
        db.execute("INSERT INTO c VALUES (10,6),(10,-1),(20,2),(30,NULL)").unwrap();
        let q="SELECT SUM(a.x*b.x*c.x), COUNT(a.x*b.x*c.x), COUNT(*) FROM a JOIN b ON a.k=b.k JOIN c ON b.j=c.j";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(150),Value::Count(6),Value::Count(11)]]);
        let q="SELECT SUM(a.x*b.x*c.x), COUNT(a.x*b.x*c.x), COUNT(*) FROM a JOIN b ON a.k=b.k JOIN c ON b.j=c.j WHERE c.j=30";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Null,Value::Count(0),Value::Count(1)]]);
    }
    #[test]
    fn graph_cycle_and_zero_sum_remain_distinct_from_empty(){
        let mut db=Database::new(Limits::default());
        for t in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {t} (k BIGINT,j BIGINT,x BIGINT)")).unwrap();
        }
        db.execute("INSERT INTO a VALUES (1,2,1),(1,2,-1),(9,2,7)").unwrap();
        db.execute("INSERT INTO b VALUES (2,3,2),(2,4,8)").unwrap();
        db.execute("INSERT INTO c VALUES (3,1,3),(4,9,5)").unwrap();
        let q="SELECT SUM(a.x*b.x*c.x), COUNT(a.x*b.x*c.x), COUNT(*) FROM a JOIN b ON a.j=b.k JOIN c ON b.j=c.k AND c.j=a.k";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(280),Value::Count(3),Value::Count(3)]]);
        let q="SELECT SUM(a.x*b.x*c.x), COUNT(a.x*b.x*c.x) FROM a JOIN b ON a.j=b.k JOIN c ON b.j=c.k AND c.j=a.k WHERE a.k=1";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(0),Value::Count(2)]]);
    }
    #[test]
    fn graph_forest_contracts_beyond_cartesian_profile_budget(){
        let mut limits=Limits::default();limits.max_factor_rows=41;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE a (k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b (k BIGINT,j BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE c (j BIGINT,x BIGINT)").unwrap();
        let a=(0..20).map(|k|format!("({k},2)")).collect::<Vec<_>>().join(",");
        let b=(0..20).map(|k|format!("({k},1,3)")).collect::<Vec<_>>().join(",");
        let c=vec!["(1,4)";20].join(",");
        db.execute(&format!("INSERT INTO a VALUES {a}")).unwrap();
        db.execute(&format!("INSERT INTO b VALUES {b}")).unwrap();
        db.execute(&format!("INSERT INTO c VALUES {c}")).unwrap();
        let q="SELECT SUM(a.x*b.x*c.x), COUNT(*) FROM a JOIN b ON a.k=b.k JOIN c ON b.j=c.j";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(9600),Value::Count(400)]]);
    }
    #[test]
    fn graph_text_keys_and_local_equality_use_canonical_coordinates(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE a (k VARCHAR,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b (k VARCHAR,j VARCHAR,x BIGINT)").unwrap();
        db.execute("CREATE TABLE c (j VARCHAR,x BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES ('red',2),('blue',5),('red',3)").unwrap();
        db.execute("INSERT INTO b VALUES ('blue','blue',4),('red','blue',100),('red','red',6),('red',NULL,99)").unwrap();
        db.execute("INSERT INTO c VALUES ('blue',7),('red',2)").unwrap();
        let q="SELECT SUM(a.x*b.x*c.x), COUNT(a.x*b.x*c.x), COUNT(*) FROM a JOIN b ON a.k=b.k AND a.k=b.j JOIN c ON b.j=c.j";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(200),Value::Count(3),Value::Count(3)]]);
    }
    #[test]
    fn cyclic_sql_graph_contracts_above_cartesian_support_cap(){
        let mut limits=Limits::default();limits.max_factor_rows=192;
        let mut db=Database::new(limits);
        for t in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {t} (k BIGINT,j BIGINT,x BIGINT)")).unwrap();
            let rows=(0..8).flat_map(|k|(0..8).map(move|j|format!("({k},{j},2)")))
                .collect::<Vec<_>>().join(",");
            db.execute(&format!("INSERT INTO {t} VALUES {rows}")).unwrap();
        }
        let q="SELECT SUM(a.x*b.x*c.x), COUNT(a.x*b.x*c.x), COUNT(*) FROM a JOIN b ON a.j=b.k JOIN c ON b.j=c.k AND c.j=a.k";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        // 64 profiles per input, Cartesian profile bound 64^3, actual
        // cycle support 8^3, all three local matrices have rank one.
        assert_eq!(rows,vec![vec![Value::Integer(4096),Value::Count(512),Value::Count(512)]]);
    }
    #[test]
    fn cyclic_full_rank_observations_use_ordinary_separator(){
        let mut limits=Limits::default();limits.max_factor_rows=192;
        let mut db=Database::new(limits);
        for t in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {t} (k BIGINT,j BIGINT,x BIGINT)")).unwrap();
            let rows=(0..8).flat_map(|k|(0..8).map(move|j|
                format!("({k},{j},{})",if k==j{2}else{1})))
                .collect::<Vec<_>>().join(",");
            db.execute(&format!("INSERT INTO {t} VALUES {rows}")).unwrap();
        }
        let q="SELECT SUM(a.x*b.x*c.x), COUNT(*) FROM a JOIN b ON a.j=b.k JOIN c ON b.j=c.k AND c.j=a.k";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        // trace((I+J)^3) = 9^3+7, all signed matrices have full rank.
        assert_eq!(rows,vec![vec![Value::Integer(736),Value::Count(512)]]);
    }
    #[test]
    fn multi_separator_sql_graph_above_cartesian_cap(){
        let mut limits=Limits::default();limits.max_factor_rows=32;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE a (k BIGINT,j BIGINT,l BIGINT,m BIGINT,x BIGINT)").unwrap();
        let mut rows=Vec::new();
        for k in 0..2{for j in 0..2{for l in 0..2{for m in 0..2{
            rows.push(format!("({k},{j},{l},{m},2)"));
        }}}}
        db.execute(&format!("INSERT INTO a VALUES {}",rows.join(","))).unwrap();
        for t in ["b","c","d","e"]{
            db.execute(&format!("CREATE TABLE {t} (k BIGINT,j BIGINT,x BIGINT)")).unwrap();
            db.execute(&format!("INSERT INTO {t} VALUES (0,0,2),(0,1,2),(1,0,2),(1,1,2)")).unwrap();
        }
        let join="FROM a JOIN b ON a.k=b.k JOIN c ON a.j=c.k AND b.j=c.j JOIN d ON a.l=d.k JOIN e ON a.m=e.k AND d.j=e.j";
        let q=format!("SELECT SUM(a.x*b.x*c.x*d.x*e.x), COUNT(a.x*b.x*c.x*d.x*e.x), COUNT(*) {join}");
        let ResultSet::Rows{rows,..}=db.execute(&q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(2048),Value::Count(64),Value::Count(64)]]);
    }

    #[test]
    fn graph_class_enforces_multiple_local_coordinates(){
        let a=ColumnRef{relation:0,column:0};
        let b=ColumnRef{relation:1,column:0};
        let b2=ColumnRef{relation:1,column:1};
        let c=ColumnRef{relation:2,column:0};
        let l=graph_layout(3,&[(a,b),(b,c),(b2,c)],&KeyRecodes::new()).unwrap();
        assert_eq!(l.classes,vec![vec![0],vec![0,0],vec![0]]);
    }
    #[test]
    fn rejects_nonshared_join_coordinates(){
        let a=ColumnRef{relation:0,column:0};let b=ColumnRef{relation:1,column:0};
        let b2=ColumnRef{relation:1,column:1};let c=ColumnRef{relation:2,column:0};
        assert!(common_keys(3,&[(a,b),(b2,c)],&KeyRecodes::new()).is_err());
    }
}


#[cfg(test)]
mod multiway_avg_tests{
    use super::*;
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn shared_key_avg_strict_masks_and_cancellation(){
        let mut db=Database::new(Limits::default());
        for t in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {t}(k BIGINT,v BIGINT)")).unwrap();
        }
        db.execute("INSERT INTO a VALUES (1,2),(1,4),(1,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,3),(1,5)").unwrap();
        db.execute("INSERT INTO c VALUES (1,1),(1,2),(1,NULL)").unwrap();
        let join="FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k";
        let q=format!("SELECT AVG(a.v),AVG(a.v*b.v*c.v),AVG((a.v+b.v)*c.v),AVG(a.v-a.v),COUNT(*) {join}");
        assert_eq!(rows(db.execute(&q).unwrap()),vec![vec![Value::float(3.0),
            Value::float(18.0),Value::float(10.5),Value::float(0.0),Value::Count(18)]]);
        let q=format!("SELECT AVG(a.v*b.v*c.v),COUNT(*) {join} WHERE a.k=9");
        assert_eq!(rows(db.execute(&q).unwrap()),vec![vec![Value::Null,Value::Count(0)]]);
    }
    #[test]
    fn graph_chain_avg_and_unused_axis_multiplicity(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE a(k BIGINT,v BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,j BIGINT,v BIGINT)").unwrap();
        db.execute("CREATE TABLE c(j BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,2),(1,4)").unwrap();
        db.execute("INSERT INTO b VALUES (1,7,3),(1,7,5),(1,8,NULL)").unwrap();
        db.execute("INSERT INTO c VALUES (7,2),(7,4),(8,100)").unwrap();
        let q="SELECT AVG(a.v*b.v*c.v),AVG(c.v),COUNT(*) FROM a JOIN b ON a.k=b.k JOIN c ON b.j=c.j";
        assert_eq!(rows(db.execute(q).unwrap()),vec![vec![Value::float(36.0),Value::float(22.4),Value::Count(10)]]);
    }
    #[test]
    fn cyclic_graph_avg_and_ctas(){
        let mut db=Database::new(Limits::default());
        for t in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {t}(k BIGINT,j BIGINT,v BIGINT)")).unwrap();
        }
        db.execute("INSERT INTO a VALUES (1,2,2),(1,2,4),(1,3,100)").unwrap();
        db.execute("INSERT INTO b VALUES (2,3,3),(2,3,5),(3,3,NULL)").unwrap();
        db.execute("INSERT INTO c VALUES (3,1,2),(3,1,4),(3,2,100)").unwrap();
        let q="CREATE TABLE result AS SELECT AVG(a.v*b.v*c.v) AS mean FROM a JOIN b ON a.j=b.k JOIN c ON b.j=c.k AND c.j=a.k";
        db.execute(q).unwrap();
        assert_eq!(db.column_types("result"),Some([LogicalType::Double].as_slice()));
        assert_eq!(rows(db.execute("SELECT mean FROM result").unwrap()),vec![vec![Value::float(36.0)]]);
    }
}


#[cfg(test)]
mod grouped_multiway_tests{
    use super::*;
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    fn text(s:&str)->Value{Value::Text(s.into())}
    #[test]
    fn common_key_group_profiles_accumulate_across_keys(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE a(k BIGINT,g VARCHAR,v BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,g VARCHAR,v BIGINT)").unwrap();
        db.execute("CREATE TABLE c(k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,'x',2),(1,'x',4),(1,NULL,NULL),(2,'x',10)").unwrap();
        db.execute("INSERT INTO b VALUES (1,'p',3),(1,'q',5),(2,'p',2),(2,'p',NULL)").unwrap();
        db.execute("INSERT INTO c VALUES (1,1),(1,2),(2,3)").unwrap();
        let q="SELECT a.g,b.g,SUM(a.v*b.v*c.v),AVG(a.v*b.v*c.v),COUNT(a.v*b.v*c.v),COUNT(*) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k GROUP BY a.g,b.g ORDER BY a.g,b.g";
        assert_eq!(rows(db.execute(q).unwrap()),vec![
            vec![text("x"),text("p"),Value::Integer(114),Value::float(22.8),Value::Count(5),Value::Count(6)],
            vec![text("x"),text("q"),Value::Integer(90),Value::float(22.5),Value::Count(4),Value::Count(4)],
            vec![Value::Null,text("p"),Value::Null,Value::Null,Value::Count(0),Value::Count(2)],
            vec![Value::Null,text("q"),Value::Null,Value::Null,Value::Count(0),Value::Count(2)]
        ]);
    }
    #[test]
    fn graph_group_partitions_hidden_order_and_ctas(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE a(k BIGINT,g VARCHAR,v BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,j BIGINT,v BIGINT)").unwrap();
        db.execute("CREATE TABLE c(j BIGINT,g VARCHAR,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,'A',2),(1,'A',4),(2,'B',9),(3,'C',7)").unwrap();
        db.execute("INSERT INTO b VALUES (1,7,3),(1,8,NULL),(2,7,-1),(2,9,10),(4,7,100)").unwrap();
        db.execute("INSERT INTO c VALUES (7,'X',2),(7,'X',4),(8,'Y',10),(9,'Z',NULL)").unwrap();
        let join="FROM a JOIN b ON a.k=b.k JOIN c ON b.j=c.j GROUP BY a.g,c.g";
        let q=format!("CREATE TABLE result AS SELECT a.g AS ga,c.g AS gc,AVG(a.v*b.v*c.v) AS mean,COUNT(*) AS n {join}");
        db.execute(&q).unwrap();
        assert_eq!(db.column_types("result"),Some([LogicalType::Varchar,LogicalType::Varchar,LogicalType::Double,LogicalType::BigInt].as_slice()));
        assert_eq!(rows(db.execute("SELECT ga,gc,mean,n FROM result ORDER BY ga,gc").unwrap()),vec![
            vec![text("A"),text("X"),Value::float(27.0),Value::Integer(4)],
            vec![text("A"),text("Y"),Value::Null,Value::Integer(2)],
            vec![text("B"),text("X"),Value::float(-27.0),Value::Integer(2)],
            vec![text("B"),text("Z"),Value::Null,Value::Integer(1)],
        ]);
        let q=format!("SELECT a.g {join} ORDER BY c.g,a.g");
        assert_eq!(rows(db.execute(&q).unwrap()),vec![vec![text("A")],vec![text("B")],vec![text("A")],vec![text("B")]]);
    }
    #[test]
    fn cyclic_group_validity_distinguishes_empty_and_null(){
        let mut db=Database::new(Limits::default());
        for t in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {t}(k BIGINT,j BIGINT,v BIGINT)")).unwrap();
        }
        db.execute("INSERT INTO a VALUES (1,2,2),(1,2,4),(1,3,100)").unwrap();
        db.execute("INSERT INTO b VALUES (2,3,3),(2,3,5),(3,3,NULL)").unwrap();
        db.execute("INSERT INTO c VALUES (3,1,2),(3,1,4),(3,2,100)").unwrap();
        let join="FROM a JOIN b ON a.j=b.k JOIN c ON b.j=c.k AND c.j=a.k";
        let q=format!("SELECT a.j,AVG(a.v*b.v*c.v),COUNT(*) {join} GROUP BY a.j ORDER BY a.j");
        assert_eq!(rows(db.execute(&q).unwrap()),vec![
            vec![Value::Integer(2),Value::float(36.0),Value::Count(8)],
            vec![Value::Integer(3),Value::Null,Value::Count(2)]
        ]);
        let q=format!("SELECT a.j,AVG(a.v*b.v*c.v) {join} WHERE a.j=99 GROUP BY a.j");
        assert!(rows(db.execute(&q).unwrap()).is_empty());
    }
    #[test]
    fn grouped_common_admission_caps_combinations_and_groups(){
        let mut db=Database::new(Limits{max_groups:1,..Limits::default()});
        for t in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {t}(k BIGINT,v BIGINT)")).unwrap();
            db.execute(&format!("INSERT INTO {t} VALUES(1,1),(1,2)")).unwrap();
        }
        let q="SELECT a.v,AVG(b.v*c.v) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k GROUP BY a.v";
        assert!(matches!(db.execute(q),Err(DatabaseError::Query(QueryError::GroupLimit))));
        let mut remaining=1;
        assert!(matches!(choices(&[vec![1,2],vec![3]],&mut remaining,|_|Ok(())),Err(QueryError::InputFactorLimit)));
    }
}


#[cfg(test)]
mod reachable_group_projection_tests{
    use super::*;
    #[test]
    fn diagonal_chain_rejects_cartesian_candidate_explosion(){
        let m=1000usize;
        let p=Profile{pairs:Vec::new(),n:1,groups:Vec::new(),stats:Vec::new(),moments:Vec::new()};
        let axes:Vec<Vec<GraphInput<'_>>>=(0..5).map(|s|{
            let scope=if s==0{vec![0]}else if s==4{vec![3]}else{vec![s as Var-1,s as Var]};
            (0..m).map(|g|GraphInput{scope:scope.clone(),
                rows:vec![(vec![g as Key;scope.len()],&p)]}).collect()
        }).collect();
        let mut work=MAX_GRAPH_WORK;
        let result=reachable_groups(&axes,m,&mut work).unwrap();
        assert_eq!(result.len(),m);
        assert!(result.iter().enumerate().all(|(g,k)|*k==vec![g;5]));
        assert!(work>0);
        let mut work=MAX_GRAPH_WORK;
        assert!(matches!(reachable_groups(&axes,m-1,&mut work),Err(QueryError::GroupLimit)));
        let mut work=1;
        assert!(matches!(reachable_groups(&axes,m,&mut work),Err(QueryError::InputFactorLimit)));
    }
    #[test]
    fn cyclic_support_requires_global_consistency(){
        let p=Profile{pairs:Vec::new(),n:1,groups:Vec::new(),stats:Vec::new(),moments:Vec::new()};
        // All pairwise projections are nonempty; the cycle is impossible.
        let axes=vec![
            vec![GraphInput{scope:vec![0,1],rows:vec![(vec![0,0],&p),(vec![1,1],&p)]}],
            vec![GraphInput{scope:vec![1,2],rows:vec![(vec![0,0],&p),(vec![1,1],&p)]}],
            vec![GraphInput{scope:vec![0,2],rows:vec![(vec![0,1],&p),(vec![1,0],&p)]}],
        ];
        let mut work=MAX_GRAPH_WORK;
        assert!(reachable_groups(&axes,10,&mut work).unwrap().is_empty());
    }
    #[test]
    fn sql_sparse_group_support_exceeds_old_candidate_cap(){
        let mut db=Database::new(Limits{max_factor_rows:1000,max_groups:100,..Limits::default()});
        for t in ["a","b","c"]{
            db.execute(&format!("CREATE TABLE {t}(k BIGINT,j BIGINT,g BIGINT,v BIGINT)")).unwrap();
            let rows=(0..40).map(|i|format!("({i},{i},{i},2)")).collect::<Vec<_>>().join(",");
            db.execute(&format!("INSERT INTO {t} VALUES {rows}")).unwrap();
        }
        let q="SELECT a.g,b.g,c.g,AVG(a.v*b.v*c.v),COUNT(*) FROM a JOIN b ON a.j=b.k JOIN c ON b.j=c.k GROUP BY a.g,b.g,c.g ORDER BY a.g";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows.len(),40);
        for (i,row) in rows.iter().enumerate(){
            let v=Value::Integer(i as i128);
            assert_eq!(row,&vec![v.clone(),v.clone(),v,Value::float(8.0),Value::Count(1)]);
        }
        let q="SELECT a.g,b.g,c.g FROM a JOIN b ON a.j=b.k JOIN c ON b.j=c.k GROUP BY a.g,b.g,c.g";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows.len(),40);
    }
}


#[cfg(test)]
mod unified_observation_tests{
    use super::*;
    #[test]
    fn weighted_projection_preserves_support_and_sums_across_hidden_keys(){
        use ChannelValue::{Natural,Signed};
        let profile=|n|Profile{pairs:Vec::new(),n,groups:Vec::new(),stats:Vec::new(),moments:Vec::new()};
        let p=profile(2);let q=profile(3);let z=profile(1);
        // Two hidden keys produce the same output group. A separate
        // group is reachable but all its numerical channels are zero.
        let axes=vec![
            vec![
                GraphInput{scope:vec![0],rows:vec![(vec![0],&p),(vec![1],&q)]},
                GraphInput{scope:vec![0],rows:vec![(vec![2],&z)]},
            ],
            vec![GraphInput{scope:vec![0,1],rows:vec![(vec![0,0],&q),(vec![1,0],&p),(vec![2,1],&z)]}],
            vec![GraphInput{scope:vec![1],rows:vec![(vec![0],&p),(vec![1],&z)]}],
        ];
        let mut work=MAX_GRAPH_WORK;
        let result=projected_groups(&axes,2,&mut work,3,|axis,p|{
            let valid=if p.n==1{0}else{p.n};
            let sum=if axis==0&&p.n==3{-3}else{valid as i128};
            Ok(vec![Natural(p.n),Natural(valid),Signed(sum)])
        }).unwrap();
        assert_eq!(result,vec![
            (vec![0,0,0],vec![Natural(24),Natural(24),Signed(0)]),
            (vec![1,0,0],vec![Natural(1),Natural(0),Signed(0)]),
        ]);
        let mut work=MAX_GRAPH_WORK;
        let result=projected_groups(&axes,2,&mut work,0,|_,_|Ok(Vec::new())).unwrap();
        assert_eq!(result.len(),2);
    }
    #[test]
    fn observation_interning_is_exact_and_domain_sensitive(){
        let mut channels=Vec::new();let mut ids=BTreeMap::new();let mut work=100;
        let a=vec![Observation::Valid(0),Observation::Valid(1)];
        assert_eq!(intern_observation(&mut channels,&mut ids,a.clone(),&mut work).unwrap(),0);
        assert_eq!(intern_observation(&mut channels,&mut ids,a,&mut work).unwrap(),0);
        assert_eq!(intern_observation(&mut channels,&mut ids,vec![Observation::Moment(0,0),Observation::Moment(1,0)],&mut work).unwrap(),1);
        assert_eq!(channels.len(),2);
    }
    #[test]
    fn sql_unified_group_contraction_reuses_validity_and_distinguishes_zero(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE a(k BIGINT,g BIGINT,v BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,j BIGINT,v BIGINT)").unwrap();
        db.execute("CREATE TABLE c(j BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1,2),(1,1,-2),(2,1,3),(3,2,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,7,3),(2,8,2),(3,9,1)").unwrap();
        db.execute("INSERT INTO c VALUES (7,2),(8,4),(9,1)").unwrap();
        let q="SELECT a.g,SUM(a.v*b.v*c.v),AVG(a.v*b.v*c.v),COUNT(a.v*b.v*c.v),COUNT(*) FROM a JOIN b ON a.k=b.k JOIN c ON b.j=c.j GROUP BY a.g ORDER BY a.g";
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![
            vec![Value::Integer(1),Value::Integer(24),Value::float(8.0),Value::Count(3),Value::Count(3)],
            vec![Value::Integer(2),Value::Null,Value::Null,Value::Count(0),Value::Count(1)],
        ]);
    }
}


#[cfg(test)]
mod observational_rank_quotient_tests{
    use super::*;
    #[test]
    fn exact_rank_two_and_zero_over_all_profile_columns(){
        let matrix=vec![
            (0i128..75).map(|i|i-37).collect::<Vec<_>>(),
            (0i128..75).map(|i|i%7-3).collect(),
            (0i128..75).map(|i|2*(i-37)-3*(i%7-3)).collect(),
            vec![0;75],
        ];
        let mut work=MAX_GRAPH_WORK;
        let (u,v)=observation_basis(matrix.clone(),&mut work).unwrap().unwrap();
        assert_eq!(v.len(),2);
        for i in 0..matrix.len(){for j in 0..75{
            assert_eq!((0..v.len()).map(|k|u[i][k]*v[k][j]).sum::<i128>(),matrix[i][j]);
        }}
        let mut work=MAX_GRAPH_WORK;
        assert!(observation_basis(vec![vec![0;75];3],&mut work).unwrap().unwrap().1.is_empty());
        assert!(observation_basis(vec![vec![1,0],vec![0,1]],&mut work).unwrap().is_none());
    }
    #[test]
    fn rank_arithmetic_and_work_fail_closed(){
        let mut work=MAX_GRAPH_WORK;
        assert!(matches!(observation_basis(vec![vec![-1],vec![i128::MIN]],&mut work),Err(QueryError::UncertifiedExpression)));
        let mut work=1;
        assert!(matches!(observation_basis(vec![vec![1,2],vec![2,4]],&mut work),Err(QueryError::InputFactorLimit)));
    }
    #[test]
    fn ranked_projection_reduces_signed_lanes_but_not_validity(){
        let local:Vec<_>=(1i128..=3).map(|v|Profile{pairs:Vec::new(),
            n:1,groups:Vec::new(),stats:Vec::new(),
            moments:vec![MomentState{n:1,sums:(1i128..=4).map(|k|Some(k*v)).collect()}],
        }).collect();
        let other=Profile{pairs:Vec::new(),n:1,groups:Vec::new(),stats:Vec::new(),
            moments:vec![MomentState{n:1,sums:vec![Some(2)]}]};
        let axes=vec![
            vec![GraphInput{scope:vec![0],rows:local.iter().enumerate().map(|(i,p)|(vec![i as Key],p)).collect()}],
            vec![GraphInput{scope:vec![0,1],rows:(0..512).map(|i|(vec![i,i],&other)).collect()}],
            vec![GraphInput{scope:vec![1],rows:(0..512).map(|i|(vec![i],&other)).collect()}],
        ];
        let mut observations=vec![vec![Observation::Rows;3],vec![Observation::Valid(0);3]];
        observations.extend((0..4).map(|i|vec![Observation::Moment(0,i),Observation::Moment(0,0),Observation::Moment(0,0)]));
        let mut requests=vec![ProjectedOutput::Star(0)];
        requests.extend((2..6).map(|i|ProjectedOutput::Expression{kind:Agg::Sum,valid:1,terms:vec![(1,i)]}));
        requests.push(ProjectedOutput::Expression{kind:Agg::Sum,valid:1,terms:vec![(2,2),(-1,3)]});
        let mut work=MAX_GRAPH_WORK;
        let plan=rank_observations(&axes,&observations,&requests,1,&mut work).unwrap().unwrap();
        assert_eq!(plan.reduced_axes,vec![0]);
        assert_eq!(plan.channels.len(),3);
        assert_eq!(plan.channels.iter().filter(|c|matches!(c[0],RankCoordinate::Basis(_))).count(),1);
        let before=contract_observations(&axes,&observations,None,1,&mut work).unwrap();
        let after=contract_observations(&axes,&observations,Some(&plan),1,&mut work).unwrap();
        assert_eq!(before.len(),1);assert_eq!(after.len(),1);
        assert_eq!(before[0].0,after[0].0);
        let evaluate=|r:&ProjectedOutput,v:&[ChannelValue]|match r{
            ProjectedOutput::Star(i)=>natural(v,*i).unwrap() as i128,
            ProjectedOutput::Expression{valid,terms,..}=>{
                assert_eq!(natural(v,*valid).unwrap(),3);
                terms.iter().map(|&(c,i)|c*signed(v,i).unwrap()).sum()
            }
        };
        let original=requests.iter().map(|r|evaluate(r,&before[0].1)).collect::<Vec<_>>();
        let reduced=plan.requests.iter().map(|r|evaluate(r,&after[0].1)).collect::<Vec<_>>();
        assert_eq!(original,vec![3,24,48,72,96,0]);assert_eq!(original,reduced);
    }
}


#[cfg(test)]
mod recursive_observational_rank_tests{
    use super::*;
    fn profile(v:i128)->Profile{
        Profile{pairs:Vec::new(),n:1,groups:Vec::new(),stats:Vec::new(),
            moments:vec![MomentState{n:1,sums:(1i128..=4).map(|k|Some(k*v)).collect()}]}
    }
    #[test]
    fn shared_certificates_enable_two_axis_reduction(){
        let a=(1i128..=3).map(profile).collect::<Vec<_>>();
        let b=(2i128..=4).map(profile).collect::<Vec<_>>();
        let c=profile(1);
        let axes=vec![
            vec![GraphInput{scope:vec![0],rows:a.iter().enumerate().map(|(i,p)|(vec![i as Key],p)).collect()}],
            vec![GraphInput{scope:vec![0,1],rows:b.iter().enumerate().map(|(i,p)|(vec![i as Key,i as Key],p)).collect()}],
            vec![GraphInput{scope:vec![1],rows:(0..4096).map(|i|(vec![i],&c)).collect()}],
        ];
        let mut observations=vec![vec![Observation::Rows;3],vec![Observation::Valid(0);3]];
        for i in 0..4{for j in 0..4{
            observations.push(vec![Observation::Moment(0,i),Observation::Moment(0,j),Observation::Moment(0,0)]);
        }}
        let mut requests=vec![ProjectedOutput::Star(0)];
        requests.extend((2..18).map(|i|ProjectedOutput::Expression{kind:Agg::Sum,valid:1,terms:vec![(1,i)]}));
        let mut work=MAX_GRAPH_WORK;
        let plan=rank_observations(&axes,&observations,&requests,1,&mut work).unwrap().unwrap();
        assert_eq!(plan.reduced_axes,vec![0,1]);
        assert_eq!(plan.channels.len(),3);
        assert_eq!(plan.basis[0].len(),1);assert_eq!(plan.basis[1].len(),1);
        assert!(plan.channels.iter().any(|c|matches!(c[0],RankCoordinate::Basis(_))&&matches!(c[1],RankCoordinate::Basis(_))));
        let original=contract_observations(&axes,&observations,None,1,&mut work).unwrap();
        let reduced=contract_observations(&axes,&observations,Some(&plan),1,&mut work).unwrap();
        assert_eq!(original.len(),1);assert_eq!(reduced.len(),1);
        assert_eq!(original[0].0,reduced[0].0);
        let evaluate=|r:&ProjectedOutput,v:&[ChannelValue]|match r{
            ProjectedOutput::Star(i)=>natural(v,*i).unwrap() as i128,
            ProjectedOutput::Expression{valid,terms,..}=>{
                assert_eq!(natural(v,*valid).unwrap(),3);
                terms.iter().map(|&(c,i)|c*signed(v,i).unwrap()).sum()
            }
        };
        let raw=requests.iter().map(|r|evaluate(r,&original[0].1)).collect::<Vec<_>>();
        let compressed=plan.requests.iter().map(|r|evaluate(r,&reduced[0].1)).collect::<Vec<_>>();
        assert_eq!(raw[0],3);assert_eq!(raw[1],20);assert_eq!(raw[16],320);
        assert_eq!(raw,compressed);
    }
    #[test]
    fn failed_second_stage_preserves_first_stage(){
        let a=profile(1);let b=profile(2);
        let mut extreme=profile(1);
        extreme.moments[0].sums=vec![Some(-1),Some(i128::MIN),Some(0),Some(0)];
        let axes=vec![
            vec![GraphInput{scope:vec![0],rows:vec![(vec![0],&a),(vec![1],&b)]}],
            vec![GraphInput{scope:vec![0,1],rows:vec![(vec![0,0],&extreme)]}],
            vec![GraphInput{scope:vec![1],rows:vec![(vec![0],&a)]}],
        ];
        let observations=(0..2).flat_map(|i|(0..2).map(move |j|
            vec![Observation::Moment(0,i),Observation::Moment(0,j),Observation::Moment(0,0)])).collect::<Vec<_>>();
        let plan=RankedObservations::original(&observations,&[],3);
        let mut work=MAX_GRAPH_WORK;
        let buckets=rank_buckets(&plan,0,&mut work).unwrap();
        let first=rank_stage(&axes,&plan,0,buckets,&mut work).unwrap().unwrap();
        assert_eq!(first.channels.len(),2);
        let buckets=rank_buckets(&first,1,&mut work).unwrap();
        assert!(matches!(rank_stage(&axes,&first,1,buckets,&mut work),Err(QueryError::UncertifiedExpression)));
        assert_eq!(first.channels.len(),2);assert_eq!(first.reduced_axes,vec![0]);
    }
}


#[cfg(test)]
mod observational_fiber_compression_tests{
    use super::*;
    use ChannelValue::{Natural,Signed};

    fn repeated()->(Support,Support){
        let a=Support{scope:vec![0,1],rows:(0..16).flat_map(|x|
            (0..256).map(move |k|(vec![x,k],Weight::from(vec![Natural(1),Signed(x as i128-8),Signed(0),Signed(2)])))
        ).collect()};
        let b=Support{scope:vec![1,2],rows:(0..256).flat_map(|k|
            (0..16).map(move |y|(vec![k,y],Weight::from(vec![Natural(1),Signed(y as i128-8),Signed(0),Signed(3)])))
        ).collect()};
        (a,b)
    }
    #[test]
    fn exact_fiber_quotient_reuses_weighted_residual_support(){
        let (a,b)=repeated();
        let mut index=SupportIndex::new();
        for (row,v) in &b.rows{index.entry(vec![row[0]]).or_default().push((row,v));}
        let mut work=MAX_GRAPH_WORK;
        let result=fiber_quotient(&a,&b,&[(1,0)],&[0,2],&[(true,0),(false,1)],&[1],&index,&mut work)
            .unwrap().expect("profitable repeated residual quotient");
        assert_eq!(result.len(),256);
        for x in 0..16{for y in 0..16{
            assert_eq!(result[&vec![x,y]].to_vec(),vec![
                Natural(256),Signed(256*(x as i128-8)*(y as i128-8)),Signed(0),Signed(1536)
            ]);
        }}
        let mut ordinary_work=MAX_GRAPH_WORK;
        let (c,d)=repeated();
        let ordinary=c.join(d,&[],&mut ordinary_work).unwrap().project(&[1],&mut ordinary_work).unwrap();
        assert_eq!(ordinary.scope,vec![0,2]);assert_eq!(ordinary.rows,result);
        drop(index);
        let mut actual_work=MAX_GRAPH_WORK;
        let actual=a.join(b,&[1],&mut actual_work).unwrap();
        assert_eq!(actual.rows,result);
        assert!(actual_work>ordinary_work);
    }
    #[test]
    fn zero_weight_support_and_checked_preaggregation_fallback(){
        let a=Support{scope:vec![0],rows:[
            (vec![0],Weight::from(vec![Natural(u128::MAX),Signed(i128::MAX)])),
            (vec![1],Weight::from(vec![Natural(1),Signed(1)])),
        ].into_iter().collect()};
        let b=Support{scope:vec![0],rows:[
            (vec![0],Weight::from(vec![Natural(0),Signed(0)])),
            (vec![1],Weight::from(vec![Natural(0),Signed(0)])),
        ].into_iter().collect()};
        let mut index=SupportIndex::new();
        for (row,v) in &b.rows{index.entry(row.clone()).or_default().push((row,v));}
        let mut work=MAX_GRAPH_WORK;
        assert!(matches!(fiber_quotient(&a,&b,&[(0,0)],&[],&[],&[0],&index,&mut work),Err(QueryError::Overflow)));
        drop(index);
        let result=a.join(b,&[0],&mut work).unwrap();
        assert_eq!(result.rows.len(),1);
        assert_eq!(result.rows[&Vec::new()].to_vec(),vec![Natural(0),Signed(0)]);
    }
    #[test]
    fn retained_shared_coordinates_are_not_merged(){
        let a=Support{scope:vec![0,1],rows:[
            (vec![0,0],Weight::from(vec![Signed(2)])),(vec![0,1],Weight::from(vec![Signed(3)])),
            (vec![1,0],Weight::from(vec![Signed(7)])),(vec![1,1],Weight::from(vec![Signed(11)])),
        ].into_iter().collect()};
        let b=Support{scope:vec![0,1],rows:[
            (vec![0,0],Weight::from(vec![Signed(5)])),(vec![0,1],Weight::from(vec![Signed(5)])),
            (vec![1,0],Weight::from(vec![Signed(5)])),(vec![1,1],Weight::from(vec![Signed(5)])),
        ].into_iter().collect()};
        let mut work=MAX_GRAPH_WORK;
        let result=a.join(b,&[1],&mut work).unwrap();
        assert_eq!(result.scope,vec![0]);
        assert_eq!(result.rows[&vec![0]].to_vec(),vec![Signed(25)]);
        assert_eq!(result.rows[&vec![1]].to_vec(),vec![Signed(90)]);
    }
}


#[cfg(test)]
mod joint_interface_compression_tests{
    use super::*;
    use ChannelValue::{Natural,Signed};

    fn dense()->(Support,Support){
        // Two hidden variables, 64 shared coordinate tuples, and 16
        // retained rows per fiber. Each complete right fiber is equal.
        let a=Support{scope:vec![0,1,2],rows:(0..16).flat_map(|x|
            (0..8).flat_map(move |k|(0..8).map(move |j|
                (vec![x,k,j],Weight::from(vec![Natural(1),Signed(x as i128-8),Signed(0)]))))
        ).collect()};
        let b=Support{scope:vec![1,2,3],rows:(0..8).flat_map(|k|
            (0..8).flat_map(move |j|(0..16).map(move |y|
                (vec![k,j,y],Weight::from(vec![Natural(1),Signed(y as i128-8),Signed(0)]))))
        ).collect()};
        (a,b)
    }
    #[test]
    fn fused_composite_interface_equals_ordinary_join_and_projection(){
        let (a,b)=dense();
        let mut work=MAX_GRAPH_WORK;
        let mut index=SupportIndex::new();
        for (k,v) in &b.rows{index.entry(vec![k[0],k[1]]).or_default().push((k,v));}
        let compressed=fiber_quotient(&a,&b,&[(1,0),(2,1)],&[0,3],&[(true,0),(false,2)],&[1,2],&index,&mut work)
            .unwrap().expect("profitable composite interface");
        assert_eq!(compressed.len(),256);
        for x in 0..16{for y in 0..16{
            assert_eq!(compressed[&vec![x,y]].to_vec(),vec![Natural(64),Signed(64*(x as i128-8)*(y as i128-8)),Signed(0)]);
        }}
        drop(index);
        let actual=a.join(b,&[1,2],&mut work).unwrap();
        let (a,b)=dense();
        let ordinary=a.join(b,&[],&mut work).unwrap().project(&[1,2],&mut work).unwrap();
        assert_eq!(actual.scope,vec![0,3]);assert_eq!(actual.rows,compressed);
        assert_eq!(actual.rows,ordinary.rows);
    }
    #[test]
    fn projected_groups_eliminates_composite_keys_without_merging_groups(){
        let p=Profile{pairs:Vec::new(),n:2,groups:Vec::new(),stats:Vec::new(),moments:Vec::new()};
        let q=Profile{pairs:Vec::new(),n:3,groups:Vec::new(),stats:Vec::new(),moments:Vec::new()};
        let z=Profile{pairs:Vec::new(),n:1,groups:Vec::new(),stats:Vec::new(),moments:Vec::new()};
        let axes=vec![
            vec![
                GraphInput{scope:vec![0,1],rows:vec![(vec![0,0],&p),(vec![0,1],&q)]},
                GraphInput{scope:vec![0,1],rows:vec![(vec![1,0],&z)]},
            ],
            vec![GraphInput{scope:vec![0,1,2],rows:vec![
                (vec![0,0,0],&z),(vec![0,1,0],&p),(vec![1,0,1],&z)
            ]}],
            vec![GraphInput{scope:vec![2],rows:vec![(vec![0],&q),(vec![1],&z)]}],
        ];
        let mut work=MAX_GRAPH_WORK;
        let result=projected_groups(&axes,2,&mut work,2,|axis,p|{
            Ok(vec![Natural(p.n),Signed(if axis==0{0}else{p.n as i128})])
        }).unwrap();
        assert_eq!(result,vec![
            (vec![0,0,0],vec![Natural(24),Signed(0)]),
            (vec![1,0,0],vec![Natural(1),Signed(0)]),
        ]);
    }
    #[test]
    fn incidence_classes_exclude_retained_and_external_coordinates(){
        let factors=vec![
            Support{scope:vec![0,1,2,5],rows:BTreeMap::new()},
            Support{scope:vec![1,2,3,6],rows:BTreeMap::new()},
            Support{scope:vec![3,4],rows:BTreeMap::new()},
        ];
        let mut work=MAX_GRAPH_WORK;
        let c=hidden_interfaces(&factors,5,&mut work).unwrap();
        assert_eq!(c[&vec![0]],vec![0]);assert_eq!(c[&vec![0,1]],vec![1,2]);
        assert_eq!(c[&vec![1,2]],vec![3]);assert_eq!(c[&vec![2]],vec![4]);
        assert_eq!(c.len(),4);
    }
    #[test]
    fn composite_projection_retains_shared_boundary_and_zero_support(){
        let a=Support{scope:vec![0,1,2],rows:[
            (vec![0,0,0],Weight::from(vec![Signed(3)])),(vec![0,1,1],Weight::from(vec![Signed(-3)])),
            (vec![1,0,0],Weight::from(vec![Signed(7)])),
        ].into_iter().collect()};
        let b=Support{scope:vec![0,1,2],rows:[
            (vec![0,0,0],Weight::from(vec![Signed(2)])),(vec![0,1,1],Weight::from(vec![Signed(2)])),
            (vec![1,0,0],Weight::from(vec![Signed(5)])),
        ].into_iter().collect()};
        let mut work=MAX_GRAPH_WORK;
        let result=a.join(b,&[1,2],&mut work).unwrap();
        assert_eq!(result.scope,vec![0]);assert_eq!(result.rows.len(),2);
        assert_eq!(result.rows[&vec![0]].to_vec(),vec![Signed(0)]);
        assert_eq!(result.rows[&vec![1]].to_vec(),vec![Signed(35)]);
    }
}


#[cfg(test)]
mod shared_weight_compression_tests{
    use super::*;
    use ChannelValue::{Natural,Signed};

    fn vector(n:i128)->Weight{
        Weight::from(vec![Natural(1),Signed(n),Signed(-n),Signed(0),Signed(2),Signed(3),Signed(4),Signed(5)])
    }
    fn same(a:&Weight,b:&Weight)->bool{
        match (&a.0,&b.0){
            (Some(a),Some(b))=>std::sync::Arc::ptr_eq(a,b),
            (None,None)=>true,_=>false,
        }
    }
    #[test]
    fn exact_interning_is_typed_and_copy_on_write(){
        let mut pool=WeightPool::default();let mut work=MAX_GRAPH_WORK;
        let a=pool.intern(vector(7),&mut work);
        let b=pool.intern(vector(7),&mut work);
        assert!(same(&a,&b));
        let mut c=b.clone();c.add(&vector(1)).unwrap();
        assert_eq!(a.to_vec(),vector(7).to_vec());
        assert_eq!(c.to_vec()[1],Signed(8));assert!(!same(&a,&c));
        let natural=pool.intern(Weight::from(vec![Natural(0);8]),&mut work);
        let signed=pool.intern(Weight::from(vec![Signed(0);8]),&mut work);
        assert!(!same(&natural,&signed));assert_ne!(natural,signed);
        assert!(Weight::from(Vec::new()).0.is_none());
    }
    #[test]
    fn repeated_immutable_products_are_reused_without_mutating_inputs(){
        let mut pool=WeightPool::default();let mut work=MAX_GRAPH_WORK;
        let a=pool.intern(vector(3),&mut work);let b=pool.intern(vector(5),&mut work);
        let aa=a.clone();let bb=b.clone();
        let big=Weight::from(vec![Natural(u128::MAX);8]);
        let two=Weight::from(vec![Natural(2);8]);
        let mut cache=ProductCache::default();
        let first=cache.multiply(&a,&b,&mut work).unwrap();
        let before=work;let second=cache.multiply(&aa,&bb,&mut work).unwrap();
        assert!(same(&first,&second));assert!(before-work<a.len());
        assert_eq!(cache.values.len(),1);
        let mut changed=second.clone();changed.add(&first).unwrap();
        assert_eq!(first.to_vec()[1],Signed(15));assert_eq!(changed.to_vec()[1],Signed(30));
        assert_eq!(a.to_vec()[1],Signed(3));assert_eq!(b.to_vec()[1],Signed(5));
        assert!(matches!(cache.multiply(&big,&two,&mut work),Err(QueryError::Overflow)));
        assert_eq!(cache.values.len(),1);
    }
    #[test]
    fn sparse_join_retains_shared_vectors_and_zero_support(){
        let mut work=MAX_GRAPH_WORK;
        let mut pool=WeightPool::default();
        let a=pool.intern(vector(0),&mut work);
        let b=pool.intern(vector(2),&mut work);
        let left=Support{scope:vec![0,1],rows:(0..32).map(|i|(vec![i,0],a.clone())).collect()};
        let right=Support{scope:vec![1,2],rows:(0..32).map(|i|(vec![0,i],b.clone())).collect()};
        let result=left.join(right,&[1],&mut work).unwrap();
        assert_eq!(result.rows.len(),1024);
        let first=result.rows.values().next().unwrap();
        assert!(result.rows.values().all(|v|same(v,first)));
        assert_eq!(first.to_vec()[1],Signed(0));assert_eq!(first.to_vec()[0],Natural(1));
        let result=result.project(&[0],&mut work).unwrap();
        assert_eq!(result.rows.len(),32);
        let first=result.rows.values().next().unwrap();
        assert!(result.rows.values().all(|v|same(v,first)));
        assert_eq!(first.to_vec()[0],Natural(32));assert_eq!(first.to_vec()[1],Signed(0));
    }
    #[test]
    fn high_cardinality_and_small_budget_decline_optional_interning(){
        let mut pool=WeightPool::default();let mut work=MAX_GRAPH_WORK;
        for i in 0..128{let _=pool.intern(vector(i),&mut work);}
        assert!(pool.disabled);assert!(pool.values.is_empty());assert_eq!(pool.cells,0);
        let mut pool=WeightPool::default();let mut work=1;
        let v=pool.intern(vector(1),&mut work);
        assert_eq!(v.to_vec(),vector(1).to_vec());assert_eq!(work,1);
        assert!(pool.values.is_empty());
    }
}


#[cfg(test)]
mod proportional_weight_compression_tests{
    use super::*;
    use ChannelValue::{Natural,Signed};

    fn base_a()->Vec<ChannelValue>{
        vec![Natural(1),Signed(-2),Signed(3),Natural(4),Signed(0),Signed(5),Natural(6),Signed(-7)]
    }
    fn base_b()->Vec<ChannelValue>{
        vec![Natural(2),Signed(1),Signed(-1),Natural(3),Signed(0),Signed(4),Natural(5),Signed(2)]
    }
    fn dense(v:&[ChannelValue],s:u128)->Weight{
        Weight::from(v.iter().map(|&v|scale_value(v,s).unwrap()).collect::<Vec<_>>())
    }
    fn shares(a:&Weight,b:&Weight)->bool{
        match (&a.0,&b.0){
            (Some(a),Some(b))=>std::sync::Arc::ptr_eq(a,b),
            (None,None)=>true,_=>false,
        }
    }
    #[test]
    fn proportional_dictionary_shares_distinct_vectors_and_adds_scalars(){
        let mut work=MAX_GRAPH_WORK;let mut pool=WeightPool::default();
        let a=pool.intern(dense(&base_a(),2),&mut work);
        let b=pool.intern(dense(&base_a(),5),&mut work);
        assert!(shares(&a,&b));assert_eq!((a.1,b.1),(2,5));assert_ne!(a,b);
        assert_eq!(a,dense(&base_a(),2));assert_eq!(b,dense(&base_a(),5));
        assert_eq!(pool.values.len(),1);
        let mut sum=a.clone();sum.add(&b).unwrap();
        assert!(shares(&sum,&a));assert_eq!(sum.1,7);assert_eq!(sum,dense(&base_a(),7));
        assert_eq!(a.1,2);assert_eq!(b.1,5);
        let mut distinct=BTreeSet::new();distinct.insert(a.clone());distinct.insert(dense(&base_a(),2));
        distinct.insert(b.clone());assert_eq!(distinct.len(),2);
    }
    #[test]
    fn product_cache_reuses_base_across_distinct_scalars(){
        let mut work=MAX_GRAPH_WORK;let mut pool=WeightPool::default();
        let a=pool.intern(dense(&base_a(),2),&mut work);
        let aa=pool.intern(dense(&base_a(),5),&mut work);
        let b=pool.intern(dense(&base_b(),3),&mut work);
        let bb=pool.intern(dense(&base_b(),7),&mut work);
        let mut cache=ProductCache::default();
        let p=cache.multiply(&a,&b,&mut work).unwrap();
        let before=work;let q=cache.multiply(&aa,&bb,&mut work).unwrap();
        assert!(shares(&p,&q));assert_eq!((p.1,q.1),(6,35));
        assert_eq!(cache.values.len(),1);assert!(before-work<a.len());
        let expected=|x:&Weight,y:&Weight|x.iter().zip(y.iter())
            .map(|(a,b)|channel_combine(a,b,true).unwrap()).collect::<Vec<_>>();
        assert_eq!(p.to_vec(),expected(&a,&b));assert_eq!(q.to_vec(),expected(&aa,&bb));
        let mut sum=p.clone();sum.add(&q).unwrap();assert_eq!(sum.1,41);
        assert!(shares(&p,&sum));
    }
    #[test]
    fn signed_minimum_and_overflowing_zero_product_are_exact(){
        let mut work=MAX_GRAPH_WORK;let mut pool=WeightPool::default();
        let extreme=Weight::from(vec![Signed(i128::MIN),Signed(0),Signed(0),Signed(0)]);
        let normalized=pool.intern(extreme.clone(),&mut work);
        assert_eq!(normalized.1,1u128<<127);assert_eq!(normalized.base_iter().next().unwrap(),Signed(-1));
        assert_eq!(normalized,extreme);
        let mut sum=normalized.clone();
        assert!(matches!(sum.add(&normalized),Err(QueryError::UncertifiedExpression)));
        let a=pool.intern(Weight::from(vec![Natural(u128::MAX),Natural(0),Natural(0),Natural(0)]),&mut work);
        let b=pool.intern(Weight::from(vec![Natural(0),Natural(u128::MAX),Natural(0),Natural(0)]),&mut work);
        let mut cache=ProductCache::default();
        let zero=cache.multiply(&a,&b,&mut work).unwrap();
        assert_eq!(zero.to_vec(),vec![Natural(0);4]);
        assert!(matches!(cache.multiply(&a,&a,&mut work),Err(QueryError::Overflow)));
        assert!(matches!(cache.multiply(&normalized,&normalized,&mut work),Err(QueryError::UncertifiedExpression)));
    }
    #[test]
    fn fused_join_preserves_scale_and_projected_zero_support(){
        let mut work=MAX_GRAPH_WORK;let mut pool=WeightPool::default();
        let a=(1..=16).map(|s|pool.intern(dense(&base_a(),s),&mut work)).collect::<Vec<_>>();
        let b=(1..=16).map(|s|pool.intern(dense(&base_b(),s),&mut work)).collect::<Vec<_>>();
        let left=Support{scope:vec![0,1],rows:a.iter().enumerate().map(|(i,w)|(vec![i as Key,0],w.clone())).collect()};
        let right=Support{scope:vec![1,2],rows:b.iter().enumerate().map(|(i,w)|(vec![0,i as Key],w.clone())).collect()};
        let result=left.join(right,&[1],&mut work).unwrap();
        assert_eq!(result.rows.len(),256);
        let first=result.rows.values().next().unwrap();
        assert!(result.rows.values().all(|w|shares(w,first)));
        for (key,w) in &result.rows{
            assert_eq!(w.1,(key[0] as u128+1)*(key[1] as u128+1));
            assert_eq!(w.to_vec()[4],Signed(0));
        }
        let projected=result.project(&[0],&mut work).unwrap();
        assert_eq!(projected.rows.len(),16);
        for (key,w) in &projected.rows{
            let s=136*(key[0] as u128+1);
            assert_eq!(w.to_vec()[0],Natural(2*s));assert_eq!(w.to_vec()[4],Signed(0));
        }
    }
}


#[cfg(test)]
mod polynomial_weight_compression_tests{
    use super::*;
    use ChannelValue::{Natural,Signed};

    fn encoded(n:usize,a:i128,b:i128,c:i128)->Weight{
        let mut work=MAX_GRAPH_WORK;
        let dense=Weight::from((0..n).map(|i|{
            let i=i as i128;Signed(a+b*i+c*i*(i-1)/2)
        }).collect::<Vec<_>>());
        dense.compress(&mut work).unwrap()
    }
    #[test]
    fn exact_polynomial_detection_checks_every_lane_and_type(){
        let mut work=MAX_GRAPH_WORK;
        let p=encoded(128,-7,3,2);
        assert_eq!(p.poly().unwrap().degree(),2);
        assert_eq!(p.to_vec()[127],Signed(-7+3*127+127*126));
        let mut values=p.to_vec();values[127]=Signed(999);
        assert!(Weight::from(values).compress(&mut work).is_none());
        let mut mixed=p.to_vec();mixed[4]=Natural(0);
        assert!(Weight::from(mixed).compress(&mut work).is_none());
        let mut work=1;
        assert!(Weight::from(p.to_vec()).compress(&mut work).is_none());
    }
    #[test]
    fn affine_product_and_polynomial_addition_remain_encoded(){
        let a=encoded(128,2,3,0);let b=encoded(128,-4,5,0);
        let product=base_product(&a,&b).unwrap();
        assert_eq!(product.poly().unwrap().degree(),2);
        let dense=a.iter().zip(b.iter()).map(|(x,y)|channel_combine(x,y,true).unwrap()).collect::<Vec<_>>();
        assert_eq!(product.to_vec(),dense);
        let mut sum=product.clone();sum.add(&a).unwrap();
        assert!(sum.poly().is_some());
        assert_eq!(sum.to_vec(),product.iter().zip(a.iter()).map(|(x,y)|channel_combine(x,y,false).unwrap()).collect::<Vec<_>>());
        let cubic=base_product(&product,&a).unwrap();
        assert!(cubic.poly().is_none());
        assert_eq!(cubic.to_vec(),product.iter().zip(a.iter()).map(|(x,y)|channel_combine(x,y,true).unwrap()).collect::<Vec<_>>());
    }
    #[test]
    fn dense_and_polynomial_keys_compare_logical_values(){
        let a=encoded(64,2,2,0);
        let dense=Weight::from(a.to_vec());
        assert_eq!(a,dense);
        let mut work=MAX_GRAPH_WORK;
        let mut pool=WeightPool::default();
        let x=pool.intern(dense,&mut work);
        let y=pool.intern(Weight::from(a.iter().map(|v|scale_value(v,3).unwrap()).collect::<Vec<_>>()),&mut work);
        assert!(std::sync::Arc::ptr_eq(x.0.as_ref().unwrap(),y.0.as_ref().unwrap()));
        assert_eq!(y.to_vec(),a.iter().map(|v|scale_value(v,3).unwrap()).collect::<Vec<_>>());
    }
    #[test]
    fn polynomial_primitive_normalization_is_coefficient_only(){
        let a=encoded(4096,6,-12,18);
        let mut work=100;
        let p=a.primitive(&mut work).unwrap();
        assert_eq!(p.1,6);
        let b=p.poly().unwrap();
        assert_eq!((b.a,b.b,b.c),(1,-2,3));
        assert_eq!(p,a);assert!(work>0);
    }
    #[test]
    fn natural_boundary_and_overflow_fall_back_exactly(){
        let mut work=MAX_GRAPH_WORK;
        let a=Weight::from(vec![Natural(i128::MAX as u128);16]).compress(&mut work).unwrap();
        let b=Weight::from(vec![Natural(2);16]).compress(&mut work).unwrap();
        let product=base_product(&a,&b).unwrap();
        assert!(product.poly().is_none());
        assert_eq!(product.to_vec(),vec![Natural(u128::MAX-1);16]);
        let s=encoded(16,i128::MIN,0,0);
        let one=encoded(16,-1,0,0);
        assert!(matches!(base_product(&s,&one),Err(QueryError::UncertifiedExpression)));
        assert!(WeightPolynomial::new(16,true,1,-1,0).is_none());
    }
}


#[cfg(test)]
mod piecewise_weight_compression_tests{
    use super::*;
    use ChannelValue::{Natural,Signed};

    fn vector(split:usize,n:usize)->Vec<ChannelValue>{
        (0..n).map(|i|if i<split{Signed(2*i as i128-7)}
            else{Signed(100+3*(i-split) as i128)}).collect()
    }
    fn encoded(v:Vec<ChannelValue>)->Weight{
        let mut work=MAX_GRAPH_WORK;
        let dense=Weight::from(v);
        dense.compress_piecewise(&mut work).expect("profitable piecewise representation")
    }
    #[test]
    fn mixed_types_and_irregular_residuals_are_lossless(){
        let mut v=(0..128).map(|i|Signed(3*i-7)).collect::<Vec<_>>();
        v.extend([Natural(u128::MAX),Signed(i128::MIN),Natural(17)]);
        v.extend((0..128).map(|i|Natural(4*i+1)));
        let p=encoded(v.clone());
        assert_eq!(p.to_vec(),v);
        assert!(p.is_piecewise());
        assert_eq!(p,Weight::from(v.clone()));
        let mut pool=WeightPool::default();let mut work=MAX_GRAPH_WORK;
        let a=pool.intern(Weight::from(v.clone()),&mut work);
        let b=pool.intern(Weight::from(v),&mut work);
        assert!(std::sync::Arc::ptr_eq(a.0.as_ref().unwrap(),b.0.as_ref().unwrap()));
        assert!(a.at_scale(2).is_none());
    }
    #[test]
    fn mismatched_segment_boundaries_contract_directly(){
        let a=encoded(vector(128,384));let b=encoded(vector(192,384));
        let product=base_product(&a,&b).unwrap();
        assert!(product.is_piecewise());
        assert_eq!(product.to_vec(),a.iter().zip(b.iter())
            .map(|(x,y)|channel_combine(x,y,true).unwrap()).collect::<Vec<_>>());
        let mut sum=a.clone();sum.add(&b).unwrap();
        assert!(sum.is_piecewise());
        assert_eq!(sum.to_vec(),a.iter().zip(b.iter())
            .map(|(x,y)|channel_combine(x,y,false).unwrap()).collect::<Vec<_>>());
        let scaled=a.at_scale(3).unwrap();
        let mut added=scaled.clone();added.add(&b).unwrap();
        assert_eq!(added.to_vec(),scaled.iter().zip(b.iter())
            .map(|(x,y)|channel_combine(x,y,false).unwrap()).collect::<Vec<_>>());
    }
    #[test]
    fn residual_overflow_and_type_mismatch_are_not_hidden(){
        let mut x=vector(64,128);x.push(Natural(u128::MAX));
        let mut y=vector(64,128);y.push(Natural(2));
        let a=encoded(x);let b=encoded(y);
        assert!(matches!(base_product(&a,&b),Err(QueryError::Overflow)));
        let mut z=vector(64,128);z.push(Signed(2));
        let c=encoded(z);
        assert!(matches!(base_product(&a,&c),Err(QueryError::InvalidBindings)));
    }
    #[test]
    fn optional_discovery_rejects_dense_or_budget_limited_inputs(){
        let v=vector(64,128);let mut work=1;
        assert!(Weight::from(v).compress_piecewise(&mut work).is_none());
        let v=(0..512).map(|i|if i%2==0{Natural(i)}else{Signed(i as i128)}).collect::<Vec<_>>();
        let mut work=MAX_GRAPH_WORK;
        assert!(Weight::from(v).compress_piecewise(&mut work).is_none());
    }
}


#[cfg(test)]
mod structural_segment_sharing_tests{
    use super::*;
    use ChannelValue::{Natural,Signed};

    fn segmented(unique:i128,reverse:bool)->Weight{
        let mut p=PiecewiseWeights{segments:Vec::new(),len:0};
        let common=WeightPolynomial::new(64,false,-7,3,2).unwrap();
        let other=WeightPolynomial::new(64,true,unique,1,0).unwrap();
        let residual=vec![Natural(1),Signed(-1),Natural(2),Signed(4),Natural(0),Signed(0)];
        if reverse{p.push_poly(other);p.push_dense(residual);p.push_poly(common);}
        else{p.push_poly(common);p.push_dense(residual);p.push_poly(other);}
        Weight::from_pieces(p)
    }
    fn pieces(w:&Weight)->&[WeightSegment]{
        let WeightLanes::Piecewise(p)=&w.0.as_ref().unwrap().lanes else{panic!("expected piecewise")};
        &p.segments
    }
    #[test]
    fn exact_subsegments_are_shared_across_factors_and_offsets(){
        let a=segmented(1,false);let b=segmented(8,true);
        let expected_a=a.to_vec();let expected_b=b.to_vec();
        let mut left=Support{scope:vec![0],rows:[
            (vec![0],a.clone()),(vec![1],a)
        ].into_iter().collect()};
        let mut right=Support{scope:vec![1],rows:[
            (vec![0],b.clone()),(vec![1],b.at_scale(2).unwrap())
        ].into_iter().collect()};
        let mut pool=SegmentPool::default();let mut work=MAX_GRAPH_WORK;
        share_factor_segments(&mut left,&mut pool,&mut work);
        share_factor_segments(&mut right,&mut pool,&mut work);
        let x=&left.rows[&vec![0]];let y=&right.rows[&vec![0]];
        assert!(pieces(x)[0].piece.same_storage(&pieces(y)[2].piece));
        assert!(pieces(x)[1].piece.same_storage(&pieces(y)[1].piece));
        assert!(!pieces(x)[2].piece.same_storage(&pieces(y)[0].piece));
        assert!(std::sync::Arc::ptr_eq(y.0.as_ref().unwrap(),right.rows[&vec![1]].0.as_ref().unwrap()));
        assert_eq!(x.to_vec(),expected_a);assert_eq!(y.to_vec(),expected_b);
        assert_eq!(right.rows[&vec![1]].to_vec(),expected_b.into_iter().map(|v|scale_value(v,2).unwrap()).collect::<Vec<_>>());
        assert_eq!(pool.polynomial.len(),3);assert_eq!(pool.dense.len(),1);
    }
    #[test]
    fn typed_equality_and_alternative_layouts_are_unchanged(){
        let a=segmented(1,false);let b=segmented(1,false);
        let mut pool=SegmentPool::default();let mut work=MAX_GRAPH_WORK;
        let mut factor=Support{scope:vec![0],rows:[(vec![0],a),(vec![1],b)].into_iter().collect()};
        share_factor_segments(&mut factor,&mut pool,&mut work);
        let x=&factor.rows[&vec![0]];let y=&factor.rows[&vec![1]];
        assert_eq!(x,y);
        assert_eq!(x, &Weight::from(x.to_vec()));
        let WeightLanes::Piecewise(px)=&x.0.as_ref().unwrap().lanes else{panic!()};
        let WeightLanes::Piecewise(py)=&y.0.as_ref().unwrap().lanes else{panic!()};
        assert!(px.same_storage(py));
        let p=WeightPiece::Dense(std::sync::Arc::from(vec![Natural(0);8]));
        let q=WeightPiece::Dense(std::sync::Arc::from(vec![Signed(0);8]));
        assert!(pool.intern(&p,&mut work).is_none());
        assert!(pool.intern(&q,&mut work).is_none());
        assert_eq!(pool.dense.len(),3);
        assert!(x.at_scale(2).unwrap().cmp(x).is_lt());
    }
    #[test]
    fn polynomial_identity_operations_retain_input_segments(){
        let mut p=PiecewiseWeights{segments:Vec::new(),len:0};
        p.push_poly(WeightPolynomial::new(64,false,-7,3,2).unwrap());
        p.push_poly(WeightPolynomial::new(64,false,17,1,0).unwrap());
        let source=Weight::from_pieces(p);
        let constant=|v|Weight::from_poly(WeightPolynomial::new(128,false,v,0,0).unwrap());
        let product=base_product(&source,&constant(1)).unwrap();
        let mut sum=source.clone();sum.add(&constant(0)).unwrap();
        assert_eq!(source,product);assert_eq!(source,sum);
        assert!(source.is_piecewise()&&product.is_piecewise()&&sum.is_piecewise());
        for i in 0..2{
            assert!(pieces(&source)[i].piece.same_storage(&pieces(&product)[i].piece));
            assert!(pieces(&source)[i].piece.same_storage(&pieces(&sum)[i].piece));
        }
    }
    #[test]
    fn sharing_is_optional_and_bounded(){
        let a=segmented(1,false);let before=a.to_vec();
        let mut factor=Support{scope:vec![0],rows:[(vec![0],a)].into_iter().collect()};
        let mut pool=SegmentPool::default();let mut work=1;
        share_factor_segments(&mut factor,&mut pool,&mut work);
        assert_eq!(factor.rows[&vec![0]].to_vec(),before);
        assert!(pool.dense.is_empty()&&pool.polynomial.is_empty());
        pool.bytes=MAX_SHARED_SEGMENT_BYTES;
        let mut work=MAX_GRAPH_WORK;
        share_factor_segments(&mut factor,&mut pool,&mut work);
        assert_eq!(factor.rows[&vec![0]].to_vec(),before);
        assert!(pool.dense.is_empty()&&pool.polynomial.is_empty());
    }
}


#[cfg(test)]
mod hierarchical_segment_dag_tests{
    use super::*;
    use ChannelValue::Signed;
    fn repeated(n:usize)->Weight{
        let mut p=PiecewiseWeights{segments:Vec::new(),len:0};
        for i in 0..n{
            p.push_poly(WeightPolynomial::new(64,false,if i%2==0{-7}else{19},3,2).unwrap());
        }
        Weight::from_pieces(p)
    }
    fn root(w:&Weight)->&SegmentRef{
        let WeightLanes::Dag(p)=&w.0.as_ref().unwrap().lanes else{panic!("expected DAG")};p
    }
    #[test]
    fn exact_recursive_sharing_and_reconstruction(){
        let a=repeated(128);let b=repeated(128);
        let mut factor=Support{scope:vec![0],rows:[(vec![0],a.clone()),(vec![1],b)].into_iter().collect()};
        let mut pool=SegmentPool::default();let mut work=MAX_GRAPH_WORK;
        share_factor_segments(&mut factor,&mut pool,&mut work);
        let x=&factor.rows[&vec![0]];let y=&factor.rows[&vec![1]];
        assert!(std::sync::Arc::ptr_eq(root(x),root(y)));
        assert_eq!(pool.dag.nodes.len(),9);
        assert_eq!(x.to_vec(),a.to_vec());assert_eq!(x,&a);
        assert_eq!(x.at_scale(3).unwrap().to_vec(),a.iter().map(|v|scale_value(v,3).unwrap()).collect::<Vec<_>>());
        for i in [0,63,64,127,128,8191]{
            assert_eq!(root(x).get(i),a.to_vec()[i]);
        }
    }
    #[test]
    fn dag_boundary_arithmetic_keeps_exact_values(){
        let a=repeated(128);
        let mut pool=SegmentPool::default();let mut work=MAX_GRAPH_WORK;
        let x=Weight(Some(pool.share_payload(a.0.as_ref().unwrap(),&mut work).unwrap()),1);
        assert!(matches!(&x.0.as_ref().unwrap().lanes,WeightLanes::Dag(_)));
        let unit=Weight::from_poly(WeightPolynomial::new(x.len(),false,1,0,0).unwrap());
        let p=base_product(&x,&unit).unwrap();assert_eq!(p,x);
        let mut sum=x.clone();sum.add(&x.at_scale(2).unwrap()).unwrap();
        assert_eq!(sum.to_vec(),x.iter().map(|v|scale_value(v,3).unwrap()).collect::<Vec<_>>());
        assert_eq!(root(&x).boundary(64).0,128);
    }
    #[test]
    fn unique_sequences_and_insufficient_budget_leave_no_staged_nodes(){
        let mut p=PiecewiseWeights{segments:Vec::new(),len:0};
        for i in 0..128{p.push_poly(WeightPolynomial::new(64,false,i,1,0).unwrap());}
        let mut dag=SegmentDagPool::default();let mut work=MAX_GRAPH_WORK;
        assert!(dag.build(&p,&mut work).is_none());assert!(dag.nodes.is_empty());assert_eq!(dag.bytes,0);
        let mut work=1;
        assert!(dag.build(&p,&mut work).is_none());assert!(dag.nodes.is_empty());assert_eq!(dag.bytes,0);
        let a=repeated(128);
        let WeightLanes::Piecewise(v)=&a.0.as_ref().unwrap().lanes else{panic!()};
        dag.bytes=MAX_DAG_BYTES;
        let mut work=MAX_GRAPH_WORK;
        assert!(dag.build(v,&mut work).is_none());assert!(dag.nodes.is_empty());assert_eq!(dag.bytes,MAX_DAG_BYTES);
    }
    #[test]
    fn odd_leaf_count_and_cross_factor_root_reuse(){
        let mut pool=SegmentPool::default();let mut work=MAX_GRAPH_WORK;
        let a=repeated(127);let b=repeated(127);
        let x=Weight(Some(pool.share_payload(a.0.as_ref().unwrap(),&mut work).unwrap()),1);
        let y=Weight(Some(pool.share_payload(b.0.as_ref().unwrap(),&mut work).unwrap()),1);
        assert!(std::sync::Arc::ptr_eq(root(&x),root(&y)));
        assert_eq!(x.to_vec(),a.to_vec());
        assert_eq!(root(&x).boundary(x.len()-1).0,x.len());
    }
}


#[cfg(test)]
mod memoized_dag_arithmetic_tests{
    use super::*;
    use ChannelValue::{Natural,Signed};

    fn dag(n:usize,len:usize,a:i128,b:i128,natural:bool)->Weight{
        let mut p=PiecewiseWeights{segments:Vec::new(),len:0};
        for i in 0..n{
            p.push_poly(WeightPolynomial::new(len,natural,a+(i%2) as i128,b,0).unwrap());
        }
        let source=Weight::from_pieces(p);
        let mut pool=SegmentPool::default();let mut work=MAX_GRAPH_WORK;
        Weight(Some(pool.share_payload(source.0.as_ref().unwrap(),&mut work).unwrap()),1)
    }
    fn root(w:&Weight)->&SegmentRef{
        let WeightLanes::Dag(p)=&w.0.as_ref().unwrap().lanes else{panic!("expected DAG")};p
    }
    #[test]
    fn repeated_subtree_products_and_scaled_additions_stay_recursive(){
        let a=dag(128,64,-5,2,false);let b=dag(128,64,7,3,false);
        let mut memo=DagArithmetic::new(true,1,1);
        let (_,leaves)=memo.combine(root(&a),root(&b)).unwrap();
        assert_eq!(leaves,128);assert_eq!(memo.memo.len(),9);assert!(memo.hits>0);
        let p=base_product(&a,&b).unwrap();
        assert!(matches!(&p.0.as_ref().unwrap().lanes,WeightLanes::Dag(_)));
        assert_eq!(p.to_vec(),a.iter().zip(b.iter()).map(|(x,y)|channel_combine(x,y,true).unwrap()).collect::<Vec<_>>());
        let a=a.at_scale(3).unwrap();let b=b.at_scale(5).unwrap();
        let mut s=a.clone();s.add(&b).unwrap();
        assert!(matches!(&s.0.as_ref().unwrap().lanes,WeightLanes::Dag(_)));
        assert_eq!(s.to_vec(),a.iter().zip(b.iter()).map(|(x,y)|channel_combine(x,y,false).unwrap()).collect::<Vec<_>>());
    }
    #[test]
    fn unaligned_or_different_types_decline_without_approximation(){
        let a=dag(128,64,5,2,false);let b=dag(64,128,7,3,false);
        assert!(dag_binary(&a,&b,true,false).is_none());
        let p=base_product(&a,&b).unwrap();
        assert_eq!(p.to_vec(),a.iter().zip(b.iter()).map(|(x,y)|channel_combine(x,y,true).unwrap()).collect::<Vec<_>>());
        let c=dag(128,64,7,3,true);
        assert!(dag_binary(&a,&c,true,false).is_none());
        assert!(matches!(base_product(&a,&c),Err(QueryError::InvalidBindings)));
    }
    #[test]
    fn checked_arithmetic_failure_uses_original_error_semantics(){
        let a=dag(128,64,i128::MAX-1,0,false);let b=dag(128,64,2,0,false);
        assert!(dag_binary(&a,&b,true,false).is_none());
        assert!(matches!(base_product(&a,&b),Err(QueryError::UncertifiedExpression)));
        let n=dag(128,64,i128::MAX-1,0,true);
        let m=dag(128,64,2,0,true);
        assert!(dag_binary(&n,&m,true,false).is_none());
        let expected=n.iter().zip(m.iter()).map(|(x,y)|channel_combine(x,y,true)).collect::<Result<Vec<_>,_>>();
        assert!(matches!(expected,Err(QueryError::Overflow)));
        assert!(matches!(base_product(&n,&m),Err(QueryError::Overflow)));
    }
}


// Six separable observations for each paired statistic: validity count,
// shifted x/y sums, shifted x²/y² sums and shifted xy sum. The exact
// weighted graph executor contracts these channels together; group
// support remains independent from the numerical channels.
#[derive(Clone,Copy)]
enum StatisticalGraphOutput{Key(usize),Basic(usize),Stat(Statistic,usize)}
struct StatisticalGraphPlan{origin_x:i64,origin_y:i64,channels:Vec<usize>}
fn statistic_origin(db:&Database,s:&Select,side:usize,lane:usize)->Result<i64,DatabaseError>{
    let table=&db.catalog[&s.relations[side].table].table;
    for b in 0..table.block_count(){
        let block=table.block_at(b)?;
        if let Some((lo,_))=block.column(lane).ok_or(QueryError::InvalidBindings)?.range(){return Ok(lo);}
    }
    Ok(0)
}
fn bind_statistical_graph_plan(
    db:&Database,s:&Select,x:ColumnRef,y:ColumnRef,count_only:bool,
    origins:&mut BTreeMap<ColumnRef,i64>,specs:&mut [Vec<MomentSpec>],
    channels:&mut Vec<Vec<Observation>>,ids:&mut BTreeMap<Vec<Observation>,usize>,work:&mut usize,
)->Result<StatisticalGraphPlan,DatabaseError>{
    if !count_only{
        for c in [x,y]{
            if !origins.contains_key(&c){origins.insert(c,statistic_origin(db,s,c.relation,c.column)?);}
        }
    }
    let ox=origins.get(&x).copied().unwrap_or(0);let oy=origins.get(&y).copied().unwrap_or(0);
    // Roots are aligned with the channel's requested local monomial.
    // The pair is jointly valid when both arguments occur on one axis.
    let requests=[(0usize,0usize),(1,0),(0,1),(2,0),(0,2),(1,1)];
    let requests=&requests[..if count_only{1}else{6}];
    let axes=specs.len();
    let mut observations=vec![vec![Observation::Rows;axes];requests.len()];
    for side in 0..axes{
        let mut local=BTreeMap::new();
        if x.relation==side{local.insert(x.column,ox);}
        if y.relation==side{local.insert(y.column,oy);}
        if local.is_empty(){continue;}
        let mut monomials=Vec::new();
        let mut roots=Vec::new();
        for &(xp,yp) in requests{
            let mut term=Vec::new();
            if x.relation==side{term.extend(std::iter::repeat(x.column).take(xp));}
            if y.relation==side{term.extend(std::iter::repeat(y.column).take(yp));}
            term.sort_unstable();
            if term.is_empty(){roots.push(None);continue;}
            let i=if let Some(i)=monomials.iter().position(|v|v==&term){i}else{let i=monomials.len();monomials.push(term);i};
            roots.push(Some(i));
        }
        let program=if monomials.is_empty(){None}else{Some(separated::Program::shifted_moments(side,&local,&monomials)?)};
        let spec=MomentSpec{lanes:local.keys().copied().collect(),monomials:Vec::new(),program};
        let slot=if let Some(i)=specs[side].iter().position(|v|v==&spec){i}else{
            let i=specs[side].len();specs[side].push(spec);i
        };
        validate_slots(&specs[side],1)?;
        for (request,root) in observations.iter_mut().zip(roots){
            request[side]=root.map_or(Observation::Valid(slot),|r|Observation::Moment(slot,r));
        }
    }
    let channels=observations.into_iter().map(|request|intern_observation(channels,ids,request,work)).collect::<Result<Vec<_>,_>>()?;
    Ok(StatisticalGraphPlan{origin_x:ox,origin_y:oy,channels})
}
impl StatisticalGraphPlan{
    fn moments(&self,values:&[ChannelValue])->Result<PairMoments,QueryError>{
        let count=natural(values,self.channels[0])?;
        if count==0{return Ok(PairMoments::default());}
        // Count-only requests do not compute any squared values.
        if self.channels.len()==1{
            let mut state=PairMoments::default();state.count=count;return Ok(state);
        }
        let v=|i:usize|->Result<i128,QueryError>{
            match values.get(self.channels[i]){
                Some(ChannelValue::Signed(v))=>Ok(*v),
                Some(ChannelValue::Natural(v))=>i128::try_from(*v).map_err(|_|QueryError::Overflow),
                None=>Err(QueryError::InvalidBindings),
            }
        };
        PairMoments::from_shifted_raw(count,self.origin_x,self.origin_y,v(1)?,v(2)?,v(3)?,v(4)?,v(5)?)
            .ok_or(QueryError::Overflow)
    }
}
fn select_statistical_graph(db:&Database,s:&Select,domains:&[Vec<LogicalType>],
    dictionaries:&[Dictionary],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
    filters:&[Option<Predicate>],equalities:&[(ColumnRef,ColumnRef)],recodes:&KeyRecodes)
    ->Result<ResultSet,DatabaseError>
{
    let n=domains.len();
    if !(3..=MAX_AXES).contains(&n)||s.joins.iter().any(|j|*j!=JoinType::Inner){
        return Err(error("multiway statistical joins require three to eight inner inputs"));
    }
    let layout=graph_layout(n,equalities,recodes)?;
    let mut groups=vec![Vec::<usize>::new();n];
    for name in &s.groups{
        let c=bind(name)?;
        if !groups[c.relation].contains(&c.column){groups[c.relation].push(c.column);}
    }
    let grouped=groups.iter().any(|g|!g.is_empty());
    let group_pos=|c:ColumnRef|->Result<usize,DatabaseError>{
        groups[c.relation].iter().position(|&i|i==c.column)
            .map(|i|i+groups[..c.relation].iter().map(Vec::len).sum::<usize>())
            .ok_or_else(||error("column must appear in GROUP BY"))
    };
    let mut work=MAX_GRAPH_WORK;
    let mut ops=vec![Vec::new();n];let mut specs=vec![Vec::new();n];
    let mut plans=Vec::new();let mut kinds=Vec::new();
    let mut origins=BTreeMap::new();let mut stat_plans=Vec::new();let mut stat_ids=BTreeMap::new();
    let mut channels=Vec::new();let mut ids=BTreeMap::new();
    let mut output=Vec::new();let mut headings=Vec::new();
    let mut ignored=false;
    for (item,alias) in s.items.iter().zip(&s.aliases){
        let (out,label)=match item{
            Item::Column(name)=>(StatisticalGraphOutput::Key(group_pos(bind(name)?)?),name.column.clone()),
            Item::Expression(Scalar::ListCall(crate::list::Function::Statistical(stat),args))=>{
                if args.len()!=stat.arity(){return Err(error("invalid statistical arity"));}
                let measure=|e:&Scalar|->Result<ColumnRef,DatabaseError>{
                    let Scalar::Column(name)=e else{return Err(error("statistics requires named columns"));};
                    let c=bind(name)?;
                    if !crate::database::statistical_aggregate::measure(domains[c.relation][c.column]){
                        return Err(error("statistics requires signed integer columns"));
                    }
                    Ok(ColumnRef{relation:c.relation,column:wide::start(&domains[c.relation],c.column)})
                };
                let y=measure(&args[0])?;
                let x=if args.len()==2{measure(&args[1])?}else{y};
                let key=(x,y,*stat==Statistic::Count);
                let slot=if let Some(&i)=stat_ids.get(&key){i}else{
                    let i=stat_plans.len();
                    stat_plans.push(bind_statistical_graph_plan(db,s,x,y,key.2,&mut origins,&mut specs,&mut channels,&mut ids,&mut work)?);
                    stat_ids.insert(key,i);i
                };
                (StatisticalGraphOutput::Stat(*stat,slot),format!("{}({})",stat.name(),args.iter().map(Scalar::label).collect::<Vec<_>>().join(",")))
            }
            Item::Aggregate(a,name)=>{
                let label=match a{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Avg=>"avg",_=>return Err(error("multiway statistical joins support COUNT, SUM and AVG as ordinary aggregates"))};
                let plan=if let Some(name)=name{
                    MultiOp::bind(*a,&Scalar::Column(name.clone()),domains,bind,&mut ops,&mut specs,false,&mut ignored)?
                }else if *a==Agg::Count{MultiOp::Star}else{return Err(error("missing aggregate argument"));};
                let i=plans.len();plans.push(plan);kinds.push(*a);
                (StatisticalGraphOutput::Basic(i),format!("{label}({})",name.as_ref().map_or("*",|n|n.column.as_str())))
            }
            Item::AggregateExpression(a,e)=>{
                let label=match a{Agg::Count=>"count",Agg::Sum=>"sum",Agg::Avg=>"avg",_=>return Err(error("multiway statistical joins support COUNT, SUM and AVG as ordinary aggregates"))};
                let plan=MultiOp::bind(*a,e,domains,bind,&mut ops,&mut specs,false,&mut ignored)?;
                let i=plans.len();plans.push(plan);kinds.push(*a);
                (StatisticalGraphOutput::Basic(i),format!("{label}({})",e.label()))
            }
            _=>return Err(error("unsupported multiway statistical projection")),
        };
        output.push(out);headings.push(alias.clone().unwrap_or(label));
    }
    let order=bind_order(&s.order,&headings,|name|{
        let k=group_pos(bind(name)?)?;
        if let Some(i)=output.iter().position(|o|matches!(o,StatisticalGraphOutput::Key(i) if *i==k)){return Ok(i);}
        let i=output.len();output.push(StatisticalGraphOutput::Key(k));Ok(i)
    })?;
    let width=output.len().saturating_add(channels.len()).saturating_add(stat_plans.len().saturating_mul(8)).max(1);
    let max_groups=db.limits.max_groups.min(MAX_GRAPH_WORK/width);
    if !grouped&&max_groups==0{return Err(QueryError::GroupLimit.into());}
    let mut sides=Vec::new();
    let mut remaining=db.limits.max_factor_rows;
    for i in 0..n{
        let mut table=db.catalog[&s.relations[i].table].table.query_view(cache_limit())?;
        let side=collect(&mut table,&domains[i],&dictionaries[i],filters[i].as_ref(),&layout.keys[i],&groups[i],&ops[i],&specs[i],false,remaining,&[])?;
        let profiles=side.profiles.values().try_fold(0usize,|n,b|n.checked_add(b.len())).ok_or(QueryError::Overflow)?;
        remaining=remaining.checked_sub(profiles).ok_or(QueryError::InputFactorLimit)?;
        sides.push(side);
    }
    let axes=grouped_graph_inputs(&sides,&layout,&mut work)?;
    let result=contract_observations(&axes,&channels,None,max_groups,&mut work)?;
    if result.len()>db.limits.max_factor_rows{return Err(QueryError::InputFactorLimit.into());}
    let mut rows=Vec::new();
    for (ix,values) in result{
        let inputs=ix.iter().enumerate().map(|(i,&j)|&axes[i][j]).collect::<Vec<_>>();
        let keys=inputs.iter().flat_map(|input|input.rows[0].1.groups.iter().cloned()).collect::<Vec<_>>();
        let mut states=fresh_states(&kinds);
        if !plans.is_empty(){
            graph_aggregate(&plans,&mut states,&inputs,&ops,db.limits.max_factor_rows,&mut work,true)?;
        }
        let basic=states.into_iter().zip(&plans).map(|(v,p)|v.finish(p)).collect::<Result<Vec<_>,_>>()?;
        let moments=stat_plans.iter().map(|p|p.moments(&values)).collect::<Result<Vec<_>,_>>()?;
        rows.push(output.iter().map(|o|match *o{
            StatisticalGraphOutput::Key(i)=>keys[i].clone(),
            StatisticalGraphOutput::Basic(i)=>basic[i].clone(),
            StatisticalGraphOutput::Stat(kind,i)=>{
                let p=&moments[i];
                if kind==Statistic::Count{Value::Count(p.count)}else{p.value(kind).map_or(Value::Null,Value::float)}
            }
        }).collect());
    }
    if rows.is_empty()&&!grouped{
        rows.push(output.iter().map(|o|match *o{
            StatisticalGraphOutput::Basic(i)=>initial(kinds[i]),
            StatisticalGraphOutput::Stat(Statistic::Count,_)=>Value::Count(0),
            _=>Value::Null,
        }).collect());
    }
    finish_rows(rows,headings,&order,s.offset,s.limit,db.limits.max_result_rows)
}

#[cfg(test)]
mod statistical_graph_tests{
    use super::*;
    #[test]
    fn chain_groups_and_pair_validity(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,j BIGINT)").unwrap();
        db.execute("CREATE TABLE c(j BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,1),(1,3),(2,9),(1,NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1,7),(1,7),(2,8)").unwrap();
        db.execute("INSERT INTO c VALUES (7,2),(7,4),(7,NULL),(8,18)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT a.k,count(*),regr_count(c.y,a.x),var_pop(a.x),covar_pop(c.y,a.x) FROM a JOIN b ON a.k=b.k JOIN c ON b.j=c.j GROUP BY a.k ORDER BY a.k").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Count(18),Value::Count(8),Value::float(1.0),Value::float(0.0)],vec![Value::Integer(2),Value::Count(1),Value::Count(1),Value::float(0.0),Value::float(0.0)]]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT regr_count(c.y,a.x),var_pop(a.x) FROM a JOIN b ON a.k=b.k JOIN c ON b.j=c.j WHERE a.k>9").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Count(0),Value::Null]]);
    }
    #[test]
    fn shifted_bigint_moments_across_three_relations(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,x BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT)").unwrap();
        db.execute("CREATE TABLE c(k BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,9223372036854775804),(1,9223372036854775805),(1,9223372036854775806),(1,9223372036854775807)").unwrap();
        db.execute("INSERT INTO b VALUES (1),(1)").unwrap();
        db.execute("INSERT INTO c VALUES (1),(1),(1)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT count(*),var_pop(a.x),var_samp(a.x) FROM a JOIN b ON a.k=b.k JOIN c ON b.k=c.k").unwrap()else{panic!("rows")};
        assert_eq!(rows[0][0],Value::Count(24));assert_eq!(rows[0][1],Value::float(1.25));
        assert!((rows[0][2].as_float().unwrap()-30.0/23.0).abs()<1e-12);
    }
}
