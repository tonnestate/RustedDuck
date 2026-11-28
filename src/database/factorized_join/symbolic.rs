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
