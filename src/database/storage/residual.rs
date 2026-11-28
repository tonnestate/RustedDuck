//! Block-local algebraic residual codec. Every proposed relation is
//! certified against ALL logical rows, including SQL NULL positions.
//! Acyclic references and bounded depth make composition explicit.
use super::*;

const MAX_DEPTH:u8=3;
const MAX_SOURCES:usize=12;
const WORK:usize=262_144;
const MIN_SAVING:usize=8;

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
enum Op {Add,Sub,Mul,Xor}
impl Op {
    fn code(self)->u8{match self{Self::Add=>0,Self::Sub=>1,Self::Mul=>2,Self::Xor=>3}}
    fn decode(tag:u8)->io::Result<Self>{match tag{
        0=>Ok(Self::Add),1=>Ok(Self::Sub),2=>Ok(Self::Mul),3=>Ok(Self::Xor),
        _=>Err(invalid("unknown residual operator")),
    }}
    fn value(self,a:i64,b:i64)->Option<i64>{match self{
        Self::Add=>a.checked_add(b),Self::Sub=>a.checked_sub(b),
        Self::Mul=>a.checked_mul(b),Self::Xor=>Some(a^b),
    }}
}

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
enum Relation {Offset(usize,i64),Binary(usize,usize,Op)}
impl Relation {
    fn depth(self,depths:&[u8])->Option<u8>{
        let depth=match self{
            Self::Offset(a,_)=>*depths.get(a)?,
            Self::Binary(a,b,_)=> (*depths.get(a)?).max(*depths.get(b)?),
        };
        (depth<MAX_DEPTH).then_some(depth+1)
    }
    // Outer Option denotes overflow, inner Option denotes SQL NULL.
    fn at(self,columns:&[&Column],row:usize)->Option<Option<i64>>{
        match self {
            Self::Offset(a,delta)=>match columns[a].get(row){
                None=>Some(None),Some(v)=>v.checked_add(delta).map(Some),
            },
            Self::Binary(a,b,op)=>match (columns[a].get(row),columns[b].get(row)){
                (Some(a),Some(b))=>op.value(a,b).map(Some),
                _=>Some(None),
            },
        }
    }
    fn bytes(self)->usize{match self{Self::Offset(..)=>11,Self::Binary(..)=>6}}
    fn write<W:Write>(self,e:&mut Encoder<W>)->io::Result<()>{
        match self{
            Self::Offset(a,delta)=>{e.u8(6)?;e.u16(a as u16)?;e.i64(delta)},
            Self::Binary(a,b,op)=>{e.u8(7)?;e.u16(a as u16)?;e.u16(b as u16)?;e.u8(op.code())},
        }
    }
}

/// A prepared column's actual encoded length for eligible target types.
/// Polynomial/scalar columns retain their existing specialized kernels.
fn eligible_bytes(c:&Column)->Option<usize>{
    let mask=c.validity_words().map_or(0,|w|8*w.len());
    if c.flat_values().is_some(){Some(2+8*c.len()+mask)}
    else if let Some((dict,_))=c.dictionary_parts(){
        Some(10+8*dict.len()+2*c.len()+mask)
    }else{None}
}

fn charge(work:&mut usize,n:usize)->bool{
    if let Some(left)=work.checked_sub(n){*work=left;true}else{*work=0;false}
}
fn matches(r:Relation,columns:&[&Column],target:&Column,work:&mut usize)->bool{
    // Reject cheaply on four deterministic witnesses; every accepted
    // candidate still undergoes complete verification.
    let n=target.len();
    for row in [0,n/3,2*n/3,n-1]{
        if !charge(work,1) || r.at(columns,row)!=Some(target.get(row)){return false;}
    }
    for row in 0..n{
        if !charge(work,1) || r.at(columns,row)!=Some(target.get(row)){return false;}
    }
    true
}

fn discover(columns:&[&Column],target:&Column,depths:&[u8],work:&mut usize)->Option<Relation>{
    let bytes=eligible_bytes(target)?;
    if target.len()==0 || bytes<6+MIN_SAVING || *work==0{return None;}
    // Recent prior columns only, bounded candidate work per row group.
    let sources:Vec<_>=(0..columns.len()).rev()
        .filter(|&i|depths[i]<MAX_DEPTH).take(MAX_SOURCES).collect();
    // Offset candidates include exact duplicates. The first joint
    // non-NULL witness fixes the only possible delta.
    let mut offset=None;
    if bytes>=11+MIN_SAVING{
        for &a in &sources{
            let mut delta=None;
            for row in 0..target.len(){
                if !charge(work,1){return offset;}
                if let (Some(x),Some(y))=(columns[a].get(row),target.get(row)){
                    delta=y.checked_sub(x);break;
                }
            }
            if let Some(d)=delta{
                let r=Relation::Offset(a,d);
                if matches(r,columns,target,work){offset=Some(r);break;}
            }
        }
    }
    // Binary descriptors are smaller than offset descriptors. Try each
    // commutative pair once and both directions for subtraction.
    for (i,&a) in sources.iter().enumerate(){
        for &b in &sources[i..]{
            for op in [Op::Add,Op::Sub,Op::Mul,Op::Xor]{
                if *work==0{return offset;}
                let r=Relation::Binary(a,b,op);
                if matches(r,columns,target,work){return Some(r);}
                if op==Op::Sub && a!=b{
                    let r=Relation::Binary(b,a,op);
                    if matches(r,columns,target,work){return Some(r);}
                }
            }
        }
    }
    offset
}

pub(super) fn write_block<W:Write>(e:&mut Encoder<W>,block:&PredicateBlock)->io::Result<()>{
    let mut columns=Vec::with_capacity(block.column_count());
    let mut depths=Vec::with_capacity(block.column_count());
    let mut work=WORK;
    for i in 0..block.column_count(){
        let target=block.column(i).expect("bound column");
        let relation=discover(&columns,target,&depths,&mut work);
        let depth=if let Some(r)=relation{
            let d=r.depth(&depths).ok_or_else(||invalid("residual depth"))?;
            r.write(e)?;d
        }else{write_column(e,target,true)?;0};
        columns.push(target);depths.push(depth);
    }
    Ok(())
}

pub(super) fn read<R:Read>(d:&mut Decoder<R>,n:usize,tag:u8,
    previous:&[Column],depths:&[u8])->Result<(Column,u8),DatabaseError>
{
    let a=usize::from(d.u16()?);
    let relation=match tag{
        6=>Relation::Offset(a,d.i64()?),
        7=>Relation::Binary(a,usize::from(d.u16()?),Op::decode(d.u8()?)?),
        _=>return Err(invalid("invalid residual tag").into()),
    };
    // Indexing is legal only after checking every reference against
    // the already reconstructed prefix. No forward refs or cycles.
    let depth=relation.depth(depths).ok_or_else(||invalid("invalid residual source or depth"))?;
    if previous.len()!=depths.len() || previous.iter().any(|c|c.len()!=n){
        return Err(invalid("invalid residual row universe").into());
    }
    // Offsets do not need a reconstruction pass: the source's exact
    // extrema and identical NULL mask are a sufficient certificate.
    if let Relation::Offset(a,delta)=relation{
        return Ok((Column::offset_view(&previous[a],delta).map_err(QueryError::from)?,depth));
    }
    // ADD/SUB/MUL stay non-materializing views: one streaming pass certifies
    // checked arithmetic on every jointly valid row and fixes exact extrema.
    if let Relation::Binary(a,b,op)=relation{
        let view_op=match op{Op::Add=>Some(crate::predicate::ViewOp::Add),
            Op::Sub=>Some(crate::predicate::ViewOp::Sub),Op::Mul=>Some(crate::predicate::ViewOp::Mul),Op::Xor=>None};
        if let Some(vo)=view_op{
            let (x,y)=(previous.get(a).ok_or_else(||invalid("invalid residual source"))?,
                previous.get(b).ok_or_else(||invalid("invalid residual source"))?);
            let view=Column::binary_view(x,y,vo).map_err(|_|invalid("residual arithmetic overflow"))?;
            return Ok((view,depth));
        }
    }
    let columns:Vec<_>=previous.iter().collect();
    let mut values=Vec::with_capacity(n);
    for row in 0..n{
        values.push(relation.at(&columns,row).ok_or_else(||invalid("residual arithmetic overflow"))?);
    }
    // Same deterministic canonical preparation as the writer, ensuring
    // that stored column summaries still match the reconstructed codec.
    Ok((crate::representation::choose(values),depth))
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_residual_chain_and_invalid_references(){
        let x=crate::representation::choose((0..32).map(|i|Some(i*i*i)).collect());
        let y=crate::representation::choose((0..32).map(|i|Some(i*i*i+19)).collect());
        let z=crate::representation::choose((0..32).map(|i|Some(i*i*i*(i*i*i+19))).collect());
        let r=Relation::Offset(0,19);
        let mut work=WORK;
        assert!(matches(r,&[&x],&y,&mut work));
        assert!(matches(Relation::Binary(0,1,Op::Mul),&[&x,&y],&z,&mut work));
        assert!(!matches(Relation::Binary(0,1,Op::Add),&[&x,&y],&z,&mut work));
        assert_eq!(r.depth(&[]),None);
        assert_eq!(r.depth(&[MAX_DEPTH]),None);
        let mut bytes=Vec::new();
        {let mut e=Encoder::new(&mut bytes);r.write(&mut e).unwrap();}
        assert_eq!(bytes.len(),r.bytes());
        let mut d=Decoder{inner:&bytes[1..],hash:OFFSET,remaining:(bytes.len()-1) as u64};
        assert!(read(&mut d,32,6,&[],&[]).is_err());
    }
    #[test]
    fn nulls_and_checked_overflow_are_not_interchangeable(){
        let x=Column::from_nullable(vec![Some(3),None,Some(i64::MAX)]);
        assert_eq!(Relation::Offset(0,1).at(&[&x],0),Some(Some(4)));
        assert_eq!(Relation::Offset(0,1).at(&[&x],1),Some(None));
        assert_eq!(Relation::Offset(0,1).at(&[&x],2),None);
    }
}
