//! Exact bounded polynomial observations for Cartesian join profiles.
//! Preserve the original scalar tree and its validity requirements
//! independently of cancellation in the normalized polynomial.
use super::*;
mod separated;
pub(super) mod multiway;
use separated::Program;

const MAX_TERMS:usize=128;
const MAX_DEGREE:usize=8;
const MAX_OBSERVATIONS:usize=1024;
const MAX_PROFILE_SLOTS:usize=1_048_576;
type Monomial=Vec<usize>;
type Terms=BTreeMap<[Monomial;2],i128>;

#[derive(Clone,PartialEq,Eq)]
pub(super) struct MomentSpec{lanes:Vec<usize>,monomials:Vec<Monomial>,program:Option<Program>}
pub(super) struct MomentState{n:u128,sums:Vec<Option<i128>>}
impl MomentSpec{
    pub(super) fn initial(&self)->MomentState{
        MomentState{n:0,sums:vec![Some(0);self.slots()-1]}
    }
    fn slots(&self)->usize{self.program.as_ref().map_or(self.monomials.len(),Program::len)+1}
    pub(super) fn add(&self,state:&mut MomentState,block:&PredicateBlock,row:usize,n:u128,scratch:&mut Vec<Option<i128>>)->Result<(),QueryError>{
        if self.lanes.iter().any(|&c|block.column(c).expect("bound moment lane").get(row).is_none()){
            return Ok(());
        }
        state.n=checked_add(state.n,n)?;
        if let Some(program)=&self.program{
            program.evaluate(block,row,scratch);
            for (v,sum) in program.values(scratch).zip(&mut state.sums){
                *sum=(*sum).and_then(|old|old.checked_add(v?.checked_mul(i128::try_from(n).ok()?)?));
            }
            return Ok(());
        }
        for (m,sum) in self.monomials.iter().zip(&mut state.sums){
            *sum=(*sum).and_then(|old|{
                let v=m.iter().try_fold(1i128,|v,&c|
                    v.checked_mul(block.column(c)?.get(row)? as i128))?;
                old.checked_add(v.checked_mul(i128::try_from(n).ok()?)?)
            });
        }
        Ok(())
    }
}
pub(super) fn validate_slots(specs:&[MomentSpec],profiles:usize)->Result<(),QueryError>{
    let slots=specs.iter().map(MomentSpec::slots).sum::<usize>();
    if slots>MAX_OBSERVATIONS||profiles.checked_mul(slots).map_or(true,|n|n>MAX_PROFILE_SLOTS){
        return Err(QueryError::InputFactorLimit);
    }
    Ok(())
}
pub(super) fn add_selection(specs:&[MomentSpec],states:&mut [MomentState],block:&PredicateBlock,
    selection:Selection<'_>,scratch:&mut Vec<Option<i128>>)->Result<(),QueryError>
{
    for (spec,state) in specs.iter().zip(states){
        if spec.try_affine_selection(state,block,selection)?{continue;}
        let once=uniform(block,&spec.lanes);
        for row in selection.rows(){
            spec.add(state,block,row,if once{selection.selected_count() as u128}else{1},scratch)?;
            if once{break;}
        }
    }
    Ok(())
}

enum Guard{
    Column{side:usize,min:usize,max:usize},
    Literal(i128),
    Binary(Arithmetic,LogicalType,Box<Guard>,Box<Guard>),
}
impl Guard{
    fn range(&self,sides:[Option<&Profile>;2])->Result<Option<(i128,i128)>,QueryError>{
        match self{
            Self::Literal(v)=>Ok(Some((*v,*v))),
            Self::Column{side,min,max}=>{
                let Some(p)=sides[*side]else{return Ok(None);};
                match (&p.stats[*min],&p.stats[*max]){
                    (Value::Null,Value::Null)=>Ok(None),
                    (Value::Integer(a),Value::Integer(b))=>Ok(Some((*a,*b))),
                    _=>Err(QueryError::InvalidBindings),
                }
            }
            Self::Binary(op,ty,a,b)=>{
                // Check both children, including when the other is NULL.
                let a=a.range(sides)?;let b=b.range(sides)?;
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
}
struct Bound{guard:Guard,ty:LogicalType,terms:Terms}
fn put(terms:&mut Terms,m:[Monomial;2],v:i128)->Result<(),QueryError>{
    let v=terms.get(&m).copied().unwrap_or(0).checked_add(v).ok_or(QueryError::UncertifiedExpression)?;
    if v==0{terms.remove(&m);}else{terms.insert(m,v);}
    if terms.len()>MAX_TERMS{return Err(QueryError::InputFactorLimit);}
    Ok(())
}
fn polynomial(op:Arithmetic,a:Terms,b:Terms)->Result<Terms,QueryError>{
    if op!=Arithmetic::Multiply{
        let mut out=a;
        for (m,v) in b{
            put(&mut out,m,if op==Arithmetic::Subtract{v.checked_neg().ok_or(QueryError::UncertifiedExpression)?}else{v})?;
        }
        return Ok(out);
    }
    let mut out=Terms::new();
    for (ma,va) in &a{for (mb,vb) in &b{
        if ma.iter().chain(mb.iter()).map(Vec::len).sum::<usize>()>MAX_DEGREE{
            return Err(QueryError::InputFactorLimit);
        }
        let m=[0,1].map(|s|{
            let mut m=ma[s].clone();m.extend_from_slice(&mb[s]);m.sort_unstable();m
        });
        put(&mut out,m,va.checked_mul(*vb).ok_or(QueryError::UncertifiedExpression)?)?;
    }}
    Ok(out)
}
fn bind_tree(e:&Scalar,types:&[Vec<LogicalType>],bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,
    ops:&mut [Vec<LocalOp>;2],lanes:&mut [BTreeSet<usize>;2],sum:bool)->Result<Bound,DatabaseError>
{
    Ok(match e{
        Scalar::Column(n)=>{
            let c=bind(n)?;let ty=types[c.relation][c.column];
            if !ty.signed(){return Err(error("symbolic join arithmetic requires signed integer columns"));}
            let lane=wide::start(&types[c.relation],c.column);
            lanes[c.relation].insert(lane);
            let min=statistic(&mut ops[c.relation],Agg::Min,c.column);
            let max=statistic(&mut ops[c.relation],Agg::Max,c.column);
            let mut terms=Terms::new();
            if sum{
                let mut m=[Vec::new(),Vec::new()];m[c.relation].push(lane);terms.insert(m,1);
            }
            Bound{guard:Guard::Column{side:c.relation,min,max},ty,terms}
        }
        Scalar::Literal(Some(v))=>{
            let mut terms=Terms::new();
            if sum&&*v!=0{terms.insert([Vec::new(),Vec::new()],*v as i128);}
            Bound{guard:Guard::Literal(*v as i128),ty:LogicalType::BigInt,terms}
        }
        Scalar::Binary(op,a,b)=>{
            let mut x=bind_tree(a,types,bind,ops,lanes,sum)?;
            let mut y=bind_tree(b,types,bind,ops,lanes,sum)?;
            // Same literal adoption and common-type rules as scalar.rs.
            if let Scalar::Literal(Some(v))=a.as_ref(){
                if y.ty.accepts_literal(Some(*v as i128)){x.ty=y.ty;}
                else if y.ty!=LogicalType::BigInt{return Err(error("explicit integer CAST required"));}
            }
            if let Scalar::Literal(Some(v))=b.as_ref(){
                if x.ty.accepts_literal(Some(*v as i128)){y.ty=x.ty;}
                else if x.ty!=LogicalType::BigInt{return Err(error("explicit integer CAST required"));}
            }
            let ty=x.ty.common(y.ty).ok_or_else(||error("unsupported symbolic arithmetic types"))?;
            let terms=if sum{polynomial(*op,x.terms,y.terms)?}else{Terms::new()};
            Bound{guard:Guard::Binary(*op,ty,Box::new(x.guard),Box::new(y.guard)),ty,terms}
        }
        _=>return Err(error("symbolic join arithmetic supports signed columns, non-NULL integer literals and +,-,*")),
    })
}
struct Term{coefficient:i128,indices:[usize;2]}
pub(super) struct SymbolicOp{
    pub(super) output:usize,kind:Agg,guard:Guard,slots:[usize;2],terms:Vec<Term>,
}
impl SymbolicOp{
    pub(super) fn bind(output:usize,kind:Agg,e:&Scalar,types:&[Vec<LogicalType>],
        bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,ops:&mut [Vec<LocalOp>;2],
        specs:&mut [Vec<MomentSpec>;2])->Result<Self,DatabaseError>
    {
        if !matches!(kind,Agg::Sum|Agg::Count){
            return Err(error("nested symbolic join expressions support SUM and COUNT; extrema require a separate exact optimizer"));
        }
        let mut lanes=[BTreeSet::new(),BTreeSet::new()];
        // Bind original typed semantics before attempting a representation.
        let bound=bind_tree(e,types,bind,ops,&mut lanes,false)?;
        if lanes.iter().any(BTreeSet::is_empty){
            return Err(error("symbolic join expression must reference both inputs"));
        }
        let mut slots=[0;2];
        // Try structural separation first. Failed representation discovery
        // does not mutate any profile specs. The prior bounded polynomial
        // path remains available for expressions not structurally separated.
        let separated=if kind==Agg::Sum{separated::compile(e,types,bind).ok()}else{None};
        let (local_specs,terms)=if let Some((programs,terms))=separated{
            let [a,b]=programs;
            let [l,r]=lanes.clone().map(|s|s.into_iter().collect());
            ([MomentSpec{lanes:l,monomials:Vec::new(),program:Some(a)},
              MomentSpec{lanes:r,monomials:Vec::new(),program:Some(b)}],terms)
        }else{
            let terms=if kind==Agg::Sum{
                bind_tree(e,types,bind,ops,&mut lanes,true)?.terms
            }else{Terms::new()};
            let local_specs=[0,1].map(|s|MomentSpec{
                lanes:lanes[s].iter().copied().collect(),
                monomials:terms.keys().map(|m|m[s].clone()).collect::<BTreeSet<_>>().into_iter().collect(),
                program:None,
            });
            let terms=terms.into_iter().map(|(m,coefficient)|Term{
                coefficient,indices:[0,1].map(|s|local_specs[s].monomials.binary_search(&m[s]).expect("bound monomial"))
            }).collect();
            (local_specs,terms)
        };
        for (s,spec) in local_specs.into_iter().enumerate(){
            slots[s]=if let Some(i)=specs[s].iter().position(|v|v==&spec){i}else{
                let i=specs[s].len();specs[s].push(spec);i
            };
            validate_slots(&specs[s],1)?;
        }
        Ok(Self{output,kind,guard:bound.guard,slots,terms})
    }
    pub(super) fn merge(&self,dst:&mut Value,sides:[Option<&Profile>;2])->Result<(),QueryError>{
        // Certification is independent of normalization: canceled terms
        // still have their original checked scalar semantics.
        self.guard.range(sides)?;
        let (Some(a),Some(b))=(sides[0],sides[1])else{return Ok(());};
        let a=&a.moments[self.slots[0]];let b=&b.moments[self.slots[1]];
        if a.n==0||b.n==0{return Ok(());}
        if self.kind==Agg::Count{return add_count(dst,product(a.n,b.n)?);}
        let mut total=0i128;
        for term in &self.terms{
            let x=a.sums[term.indices[0]].ok_or(QueryError::UncertifiedExpression)?;
            let y=b.sums[term.indices[1]].ok_or(QueryError::UncertifiedExpression)?;
            let delta=x.checked_mul(y).and_then(|v|v.checked_mul(term.coefficient))
                .ok_or(QueryError::UncertifiedExpression)?;
            total=total.checked_add(delta).ok_or(QueryError::UncertifiedExpression)?;
        }
        weighted(dst,Agg::Sum,&Value::Integer(total),1)
    }
}


/// A certified polynomial in the local block index. The magnitude
/// certificate bounds every intermediate original DAG operation and
/// every point in the block, not only the final normalized polynomial.
#[derive(Clone,Debug)]
struct AffinePolynomial{coeff:Vec<i128>,bound:u128}
impl AffinePolynomial{
    fn literal(v:i128)->Option<Self>{
        let bound=v.unsigned_abs();
        (bound<=i128::MAX as u128).then_some(Self{coeff:vec![v],bound})
    }
    fn column(block:&PredicateBlock,lane:usize)->Option<Self>{
        let c=block.column(lane)?;
        if c.validity_words().is_some(){return None;}
        let (lo,hi)=c.range()?;
        let (a,d)=c.affine_parameters().or_else(||c.constant_value().map(|a|(a,0)))?;
        let bound=i128::from(lo).unsigned_abs().max(i128::from(hi).unsigned_abs());
        let coeff=if d==0{vec![i128::from(a)]}else{vec![i128::from(a),i128::from(d)]};
        Some(Self{coeff,bound})
    }
    fn combine(&self,op:Arithmetic,rhs:&Self)->Option<Self>{
        let bound=if op==Arithmetic::Multiply{self.bound.checked_mul(rhs.bound)?}else{self.bound.checked_add(rhs.bound)?};
        if bound>i128::MAX as u128{return None;}
        let degree=if op==Arithmetic::Multiply{self.coeff.len().checked_add(rhs.coeff.len())?.checked_sub(2)?}
            else{self.coeff.len().max(rhs.coeff.len())-1};
        if degree>MAX_DEGREE{return None;}
        let mut coeff=vec![0i128;degree+1];
        if op==Arithmetic::Multiply{
            for (i,&a) in self.coeff.iter().enumerate(){for (j,&b) in rhs.coeff.iter().enumerate(){
                coeff[i+j]=coeff[i+j].checked_add(a.checked_mul(b)?)?;
            }}
        }else{
            for (i,&a) in self.coeff.iter().enumerate(){coeff[i]=a;}
            for (i,&b) in rhs.coeff.iter().enumerate(){
                coeff[i]=if op==Arithmetic::Subtract{coeff[i].checked_sub(b)?}else{coeff[i].checked_add(b)?};
            }
        }
        while coeff.len()>1&&coeff.last()==Some(&0){coeff.pop();}
        Some(Self{coeff,bound})
    }
    fn at(&self,i:i128)->Option<i128>{
        self.coeff.iter().rev().try_fold(0i128,|v,&c|v.checked_mul(i)?.checked_add(c))
    }
    fn sum(&self,selection:Selection<'_>,rows:usize)->Option<i128>{
        let count=selection.selected_count();
        if count==0{return Some(0);}
        let degree=self.coeff.len()-1;
        if count==rows&&rows>degree{
            // Newton's forward basis: sum C(i,k) = C(n,k+1).
            // Sample only actual admitted block positions. Every
            // coefficient and contraction uses checked i128 arithmetic.
            let mut delta=(0..=degree).map(|i|self.at(i as i128)).collect::<Option<Vec<_>>>()?;
            let mut total=0i128;
            let mut choose=1i128;
            for k in 0..=degree{
                choose=choose.checked_mul((rows-k) as i128)?.checked_div((k+1) as i128)?;
                total=total.checked_add(delta[0].checked_mul(choose)?)?;
                for j in 0..delta.len()-1{delta[j]=delta[j+1].checked_sub(delta[j])?;}
                delta.pop();
            }
            return Some(total);
        }
        if degree<=2{
            let (n,i,pairs)=selection.polynomial_moments();
            let squares=pairs.checked_mul(2)?.checked_add(i)?;
            return self.coeff.iter().zip([n,i,squares]).try_fold(0i128,|v,(&c,m)|v.checked_add(c.checked_mul(m)?));
        }
        None
    }
}
impl MomentSpec{
    fn try_affine_selection(&self,state:&mut MomentState,block:&PredicateBlock,selection:Selection<'_>)->Result<bool,QueryError>{
        let n=selection.selected_count();
        if n==0{return Ok(true);}
        // Never change NULL propagation, including canceled operands.
        if self.lanes.iter().any(|&lane|block.column(lane).is_none_or(|c|c.range().is_none()||c.validity_words().is_some())){
            return Ok(false);
        }
        if self.monomials.is_empty()&&self.program.is_none(){
            state.n=checked_add(state.n,n as u128)?;
            return Ok(true);
        }
        // Avoid planning overhead on tiny selections. Existing uniform
        // and scalar evaluation paths remain available for all failures.
        if n<16{return Ok(false);}
        let polys=if let Some(program)=&self.program{program.affine_polynomials(block)}
            else{self.monomials.iter().map(|m|{
                let mut p=AffinePolynomial::literal(1)?;
                for &lane in m{p=p.combine(Arithmetic::Multiply,&AffinePolynomial::column(block,lane)?)?;}
                Some(p)
            }).collect::<Option<Vec<_>>>()};
        let Some(polys)=polys else{return Ok(false);};
        if polys.len()!=state.sums.len(){return Err(QueryError::InvalidBindings);}
        // Prove the old sequential checked accumulator cannot overflow,
        // even at a partially accumulated prefix or with mixed signs.
        // Fall back transactionally if any certificate is inconclusive.
        let mut sums=Vec::with_capacity(polys.len());
        for (poly,prior) in polys.iter().zip(&state.sums){
            let Some(prior)=prior else{return Ok(false);};
            let Some(bound)=poly.bound.checked_mul(n as u128).and_then(|b|b.checked_add(prior.unsigned_abs()))else{return Ok(false);};
            if bound>i128::MAX as u128{return Ok(false);}
            let Some(value)=poly.sum(selection,block.row_count()).and_then(|v|prior.checked_add(v))else{return Ok(false);};
            sums.push(Some(value));
        }
        state.n=checked_add(state.n,n as u128)?;
        state.sums=sums;
        Ok(true)
    }
}
#[cfg(test)]
mod affine_moment_tests{
    use super::*;
    #[test]
    fn exact_polynomial_contraction_and_overflow_fallback(){
        let a=AffinePolynomial{coeff:vec![-3,2],bound:200};
        let b=AffinePolynomial{coeff:vec![7,-1],bound:200};
        let p=a.combine(Arithmetic::Multiply,&b).unwrap();
        assert_eq!(p.coeff,vec![-21,17,-2]);
        let block=PredicateBlock::from_columns(64,vec![Column::affine(-3,2,64).unwrap(),Column::affine(7,-1,64).unwrap()],cache_limit()).unwrap();
        let spec=MomentSpec{lanes:vec![0,1],monomials:vec![vec![0,1],vec![0,0,0]],program:None};
        let mut state=spec.initial();
        let table=Table::new(2,vec![block]).unwrap();
        let mut table=table;
        table.visit_indexed(None,|_,block,selection|{
            assert!(spec.try_affine_selection(&mut state,block,selection)?);
            Ok(())
        }).unwrap();
        assert_eq!(state.n,64);
        assert_eq!(state.sums,vec![Some((0i128..64).map(|i|(-3+2*i)*(7-i)).sum()),Some((0i128..64).map(|i|(-3+2*i).pow(3)).sum())]);
        assert!(AffinePolynomial::literal(i128::MAX).unwrap().combine(Arithmetic::Add,&AffinePolynomial::literal(1).unwrap()).is_none());
    }
    #[test]
    fn correlated_series_aggregate_contraction(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(n BIGINT,w BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1000,2),(1000,3),(0,7),(NULL,9)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*),COUNT(r.x),SUM(r.x),MIN(r.x),MAX(r.x),SUM(t.w*r.x*r.x) FROM t LEFT JOIN LATERAL range(t.n) AS r(x) ON TRUE").unwrap()else{panic!("rows")};
        let sum=(0i128..1000).sum::<i128>();
        let squares=(0i128..1000).map(|x|x*x).sum::<i128>();
        assert_eq!(rows,vec![vec![Value::Count(2002),Value::Count(2000),Value::Integer(2*sum),Value::Integer(0),Value::Integer(999),Value::Integer(5*squares)]]);
    }
}
