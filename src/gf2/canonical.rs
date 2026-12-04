//! Bounded canonical forms for exact weighted GF(2) counts.
//! Small independent components are quotiented by their complete
//! translation stabilizer and canonicalized under AGL(r,2).
//! This is an exact sufficient equivalence certificate, not a general
//! graph-isomorphism or polynomial equivalence decision procedure.
use super::{BinaryWeight, Gf2Error, reduce_local};
use super::dynamic::{self, BitVector, DynamicBasis, DynamicWeight};

const MAX_RANK:usize=3;
const MAX_WIDTH:usize=4096;
const MAX_FACTORS:usize=256;

#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
pub struct CanonicalComponent{
    rank:usize,
    weights:Vec<u128>,
}
impl CanonicalComponent{
    pub fn rank(&self)->usize{self.rank}
    pub fn weights(&self)->&[u128]{&self.weights}
}

/// Count-preserving certificate. Component tables are primitive (GCD
/// one) and in affine orbit normal form. Independent components are
/// unordered; unused dimensions and powers of two in scalar factors
/// contribute to the same multiplicity exponent.
#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)]
pub struct CanonicalCount{
    zero:bool,
    odd_scalar:u128,
    exponent:usize,
    components:Vec<CanonicalComponent>,
}

impl CanonicalCount{
    fn zero()->Self{
        Self{zero:true,odd_scalar:1,exponent:0,components:Vec::new()}
    }
    pub fn components(&self)->&[CanonicalComponent]{&self.components}
    pub fn exponent(&self)->usize{self.exponent}
    pub fn odd_scalar(&self)->u128{self.odd_scalar}
    pub fn is_zero(&self)->bool{self.zero}

    /// All arithmetic remains checked. A certificate can represent a
    /// mathematical result outside the scalar u128 output range.
    pub fn value(&self)->Result<u128,Gf2Error>{
        if self.zero{return Ok(0);}
        let mut value=self.odd_scalar;
        for c in &self.components{
            let sum=c.weights.iter().try_fold(0u128,|a,&b|
                a.checked_add(b).ok_or(Gf2Error::Overflow))?;
            value=value.checked_mul(sum).ok_or(Gf2Error::Overflow)?;
        }
        super::scale(value,self.exponent)
    }

    /// Add a proven positive scalar multiplier without evaluating the
    /// represented count. The caller can keep its original plan on failure.
    pub fn scaled(&self,scalar:u128)->Option<Self>{
        if self.zero||scalar==0{return Some(Self::zero());}
        let mut next=self.clone();
        let twos=scalar.trailing_zeros() as usize;
        next.exponent=next.exponent.checked_add(twos)?;
        next.odd_scalar=next.odd_scalar.checked_mul(scalar>>twos)?;
        Some(next)
    }
}

fn gcd(mut a:u128,mut b:u128)->u128{
    while b!=0{let r=a%b;a=b;b=r;}
    a
}

fn charge(work:&mut usize,n:usize)->Option<()>{
    *work=work.checked_sub(n)?;
    Some(())
}

/// Enumerate independent ordered columns. At a complete basis, try all
/// translations. Since rank<=3, every affine permutation is visited.
/// All candidate table entries are charged, including losing candidates.
fn orbit(table:&[u128],columns:&mut Vec<usize>,span:u16,best:&mut Vec<u128>,
    work:&mut usize)->Option<()>
{
    let size=table.len();
    let rank=size.trailing_zeros() as usize;
    if columns.len()==rank{
        for offset in 0..size{
            charge(work,size)?;
            let candidate:Vec<_>=(0..size).map(|z|{
                let p=columns.iter().enumerate().fold(offset,|v,(i,&c)|
                    if z>>i&1!=0{v^c}else{v});
                table[p]
            }).collect();
            if candidate<*best{*best=candidate;}
        }
        return Some(());
    }
    for c in 1..size{
        if span&(1u16<<c)!=0{continue;}
        charge(work,1)?;
        let mut enlarged=span;
        for x in 0..size{
            if span&(1u16<<x)!=0{enlarged|=1u16<<(x^c);}
        }
        columns.push(c);
        orbit(table,columns,enlarged,best,work)?;
        columns.pop();
    }
    Some(())
}

fn component(rank:usize,table:&[u128],work:&mut usize)
    ->Result<Option<(usize,u128,Option<CanonicalComponent>)>,Gf2Error>
{
    if rank>MAX_RANK||table.len()!=1usize<<rank{return Err(Gf2Error::InvalidShape);}
    if charge(work,table.len().saturating_mul(table.len()+4)).is_none(){return Ok(None);}
    if table.iter().all(|&x|x==0){return Ok(Some((rank,0,None)));}
    if rank==0{return Ok(Some((0,table[0],None)));}
    let forms:Vec<_>=(0..rank).map(|i|1u128<<i).collect();
    let reduced=reduce_local(rank,&BinaryWeight{forms:&forms,weights:table})?;
    let effective=reduced.forms.len();
    let free=rank-effective;
    let scalar=reduced.weights.iter().copied().fold(0,gcd);
    if scalar==0{return Ok(Some((rank,0,None)));}
    if effective==0{return Ok(Some((free,scalar,None)));}
    let weights:Vec<_>=reduced.weights.iter().map(|&v|v/scalar).collect();
    let mut best=weights.clone();
    if orbit(&weights,&mut Vec::new(),1,&mut best,work).is_none(){return Ok(None);}
    Ok(Some((free,scalar,Some(CanonicalComponent{rank:effective,weights:best}))))
}

/// Normalize a complete truth table on up to three independent input
/// coordinates. Extra free dimensions may be represented symbolically.
pub fn from_table(rank:usize,table:&[u128],free:usize,max_work:usize)
    ->Result<Option<CanonicalCount>,Gf2Error>
{
    let mut work=max_work;
    let Some((removed,scalar,c))=component(rank,table,&mut work)? else{return Ok(None);};
    if scalar==0{return Ok(Some(CanonicalCount::zero()));}
    let Some(exponent)=free.checked_add(removed) else{return Ok(None);};
    let key=CanonicalCount{zero:false,odd_scalar:1,exponent,
        components:c.into_iter().collect()};
    Ok(key.scaled(scalar))
}

fn local_table(width:usize,blocks:&[DynamicWeight<'_>],group:&dynamic::DynamicBlock,
    work:&mut usize)->Result<Option<Vec<u128>>,Gf2Error>
{
    if group.rank>MAX_RANK{return Ok(None);}
    let size=1usize<<group.rank;
    let words=width/64+usize::from(width%64!=0);
    // Geometry and small table lookup allowance. This is a conservative
    // operation proxy; map and allocation overhead is not a time bound.
    let setup=group.coordinates.saturating_mul(group.rank+1)
        .saturating_mul(words.max(1));
    let eval=size.saturating_mul(group.coordinates.saturating_add(group.factors.len()+1));
    if charge(work,setup.saturating_add(eval)).is_none(){return Ok(None);}
    let rows:Vec<_>=group.factors.iter().flat_map(|&i|blocks[i].forms.iter().cloned()).collect();
    let basis=DynamicBasis::from_rows(width,&rows)?;
    if basis.rank()!=group.rank{return Err(Gf2Error::NonIntegral);}
    let mut local=Vec::new();
    for &i in &group.factors{
        let coordinates=blocks[i].forms.iter().map(|r|
            basis.coordinates(r.clone())?.ok_or(Gf2Error::NonIntegral)
                .map(|v|v.words().first().copied().unwrap_or(0)))
            .collect::<Result<Vec<_>,_>>()?;
        local.push((coordinates,blocks[i].weights));
    }
    let mut table=Vec::with_capacity(size);
    for z in 0..size{
        let selected:Vec<_>=local.iter().map(|(forms,weights)|{
            let i=forms.iter().enumerate().fold(0usize,|x,(j,&r)|
                x|((((r&z as u64).count_ones()&1) as usize)<<j));
            weights[i]
        }).collect();
        if selected.contains(&0){table.push(0);continue;}
        let Some(value)=selected.into_iter().try_fold(1u128,|a,b|a.checked_mul(b))
            else{return Ok(None);};
        table.push(value);
    }
    Ok(Some(table))
}

/// Normalize a factor network with arbitrarily many independent small
/// components (within explicit input caps). A coupled component of rank
/// greater than three, overflow in a local table, or exhausted allowance
/// returns None. Never use a partial certificate as a cache key.
pub fn canonicalize(width:usize,blocks:&[DynamicWeight<'_>],max_work:usize)
    ->Result<Option<CanonicalCount>,Gf2Error>
{
    for b in blocks{
        if !(1..=3).contains(&b.forms.len())||b.weights.len()!=1usize<<b.forms.len()
            ||b.forms.iter().any(|f|f.width()!=width){return Err(Gf2Error::InvalidShape);}
    }
    if blocks.iter().any(|b|b.weights.iter().all(|&v|v==0)){
        return Ok(Some(CanonicalCount::zero()));
    }
    if width>MAX_WIDTH||blocks.len()>MAX_FACTORS{return Ok(None);}
    let mut work=max_work;
    let coordinates=blocks.iter().map(|b|b.forms.len()).sum::<usize>();
    let words=width/64+usize::from(width%64!=0);
    let geometry=coordinates.saturating_mul(coordinates+1).saturating_mul(words.max(1));
    if charge(&mut work,geometry).is_none(){return Ok(None);}
    let groups=dynamic::independent_blocks(width,blocks)?;
    let total_rank=groups.iter().map(|g|g.rank).sum::<usize>();
    let mut exponent=width.checked_sub(total_rank).ok_or(Gf2Error::NonIntegral)?;
    let mut scalars=Vec::new();
    let mut components=Vec::new();
    for group in groups{
        let Some(table)=local_table(width,blocks,&group,&mut work)? else{return Ok(None);};
        let Some((free,scalar,c))=component(group.rank,&table,&mut work)?
            else{return Ok(None);};
        if scalar==0{return Ok(Some(CanonicalCount::zero()));}
        exponent=exponent.checked_add(free).ok_or(Gf2Error::Overflow)?;
        scalars.push(scalar);
        components.extend(c);
    }
    components.sort();
    let mut key=CanonicalCount{zero:false,odd_scalar:1,exponent,components};
    for scalar in scalars{
        let Some(next)=key.scaled(scalar) else{return Ok(None);};
        key=next;
    }
    Ok(Some(key))
}

#[cfg(test)]
mod tests{
    use super::*;
    fn v(w:usize,i:&[usize])->BitVector{BitVector::from_indices(w,i).unwrap()}
    const WORK:usize=1_000_000;

    #[test]
    fn complete_affine_orbit_has_one_key(){
        let table=[1,3,7,0,2,4,8,5];
        let key=from_table(3,&table,0,WORK).unwrap().unwrap();
        for a in 1..8usize{for b in 1..8usize{for c in 1..8usize{
            if a==b||c==a||c==b||c==a^b{continue;}
            for offset in 0..8{
                let t:Vec<_>=(0..8).map(|z|table[offset
                    ^ if z&1!=0{a}else{0}
                    ^ if z&2!=0{b}else{0}
                    ^ if z&4!=0{c}else{0}]).collect();
                assert_eq!(from_table(3,&t,0,WORK).unwrap().unwrap(),key);
            }
        }}}
        assert_eq!(key.value(),Ok(30));
    }

    #[test]
    fn equal_totals_alone_do_not_authorize_equivalence(){
        let a=from_table(2,&[1,2,3,4],0,WORK).unwrap().unwrap();
        let b=from_table(2,&[1,1,3,5],0,WORK).unwrap().unwrap();
        assert_eq!(a.value(),b.value());
        assert_ne!(a,b);
    }

    #[test]
    fn free_dimensions_and_scalar_powers_have_same_key(){
        let a=from_table(2,&[6,10,6,10],0,WORK).unwrap().unwrap();
        let b=from_table(1,&[3,5],2,WORK).unwrap().unwrap();
        assert_eq!(a,b);
        assert_eq!(a.value(),Ok(32));
    }

    #[test]
    fn independent_components_ignore_names_and_order(){
        let a=[v(5,&[0])];let b=[v(5,&[1,3])];
        let c=[v(5,&[0,2,4])];let d=[v(5,&[2,3])];
        let left=[DynamicWeight{forms:&a,weights:&[1,3]},
            DynamicWeight{forms:&b,weights:&[2,5]}];
        let right=[DynamicWeight{forms:&d,weights:&[5,2]},
            DynamicWeight{forms:&c,weights:&[3,1]}];
        let x=canonicalize(5,&left,WORK).unwrap().unwrap();
        let y=canonicalize(5,&right,WORK).unwrap().unwrap();
        assert_eq!(x,y);
        assert_eq!(x.value(),Ok(224));
    }

    #[test]
    fn coupled_components_use_exact_joint_weights(){
        let a=[v(3,&[0]),v(3,&[1])];
        let b=[v(3,&[1]),v(3,&[2])];
        let blocks=[DynamicWeight{forms:&a,weights:&[1,2,3,0]},
            DynamicWeight{forms:&b,weights:&[4,1,0,2]}];
        let key=canonicalize(3,&blocks,WORK).unwrap().unwrap();
        assert_eq!(key.value(),dynamic::contract(3,&blocks,16).map(|x|x.value));
        assert_eq!(canonicalize(3,&blocks,0),Ok(None));
    }

    #[test]
    fn high_rank_connected_network_declines(){
        let a=[v(4,&[0]),v(4,&[1]),v(4,&[2])];
        let b=[v(4,&[2]),v(4,&[3])];
        let blocks=[DynamicWeight{forms:&a,weights:&[1;8]},
            DynamicWeight{forms:&b,weights:&[1;4]}];
        assert_eq!(canonicalize(4,&blocks,WORK),Ok(None));
    }
}
