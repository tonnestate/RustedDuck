//! Exact factorized reachable target spaces over F3.
//! A reduced ordered ternary decision diagram represents each
//! dependent affine factor. Independent Boolean cubes and saturated
//! directions remain implicit. Compilation is bounded and does not
//! enumerate the Cartesian product of the factors.
use super::*;
use std::fmt;
use std::sync::Arc;
mod sets;
pub use sets::{AffineHull,SetOp,SetRelation,SymbolicSet,TranslationQuotient};

const FALSE:usize=0;
const TRUE:usize=1;

/// Exact unsigned cardinality. A width-128 target space has at most
/// 3^128 < 2^203 distinct targets, so four limbs suffice.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct TargetCount([u64;4]);
impl TargetCount{
    pub const ZERO:Self=Self([0;4]);
    pub const ONE:Self=Self([1,0,0,0]);
    pub fn limbs(self)->[u64;4]{self.0}
    pub fn as_u128(self)->Option<u128>{
        (self.0[2]==0&&self.0[3]==0).then_some(self.0[0] as u128|((self.0[1] as u128)<<64))
    }
    fn add(self,rhs:Self)->Result<Self,Gf3Error>{
        let mut out=[0;4];let mut carry=0u128;
        for i in 0..4{
            let x=self.0[i] as u128+rhs.0[i] as u128+carry;
            out[i]=x as u64;carry=x>>64;
        }
        if carry!=0{return Err(Gf3Error::Invariant);}
        Ok(Self(out))
    }
    fn mul(self,rhs:Self)->Result<Self,Gf3Error>{
        let mut out=[0u64;4];
        for i in 0..4{
            let mut carry=0u128;
            for j in 0..4-i{
                let x=self.0[i] as u128*rhs.0[j] as u128+out[i+j] as u128+carry;
                out[i+j]=x as u64;carry=x>>64;
            }
            if carry!=0||rhs.0[4-i..].iter().any(|&v|v!=0&&self.0[i]!=0){
                return Err(Gf3Error::Invariant);
            }
        }
        Ok(Self(out))
    }
    fn times_power(mut self,base:u64,exponent:usize)->Result<Self,Gf3Error>{
        for _ in 0..exponent{self=self.mul(Self([base,0,0,0]))?;}
        Ok(self)
    }
}
impl fmt::Display for TargetCount{
    fn fmt(&self,f:&mut fmt::Formatter<'_>)->fmt::Result{
        if *self==Self::ZERO{return f.write_str("0");}
        let mut value=self.0;let mut digits=[0u8;78];let mut i=digits.len();
        while value.iter().any(|&v|v!=0){
            let mut rem=0u128;
            for limb in value.iter_mut().rev(){
                let x=(rem<<64)|*limb as u128;
                *limb=(x/10) as u64;rem=x%10;
            }
            i-=1;digits[i]=b'0'+rem as u8;
        }
        f.write_str(std::str::from_utf8(&digits[i..]).map_err(|_|fmt::Error)?)
    }
}
#[derive(Clone,Copy,Debug,Eq,PartialEq,Ord,PartialOrd)]
struct Node{
    level:usize,
    children:[usize;3],
}
struct Builder{
    nodes:Vec<Node>,
    unique:BTreeMap<Node,usize>,
    cap:usize,
}
impl Builder{
    fn new(cap:usize)->Self{Self{nodes:Vec::new(),unique:BTreeMap::new(),cap}}
    fn node(&self,id:usize)->Node{self.nodes[id-2]}
    fn level(&self,id:usize)->usize{
        if id<2{usize::MAX}else{self.node(id).level}
    }
    fn intern(&mut self,level:usize,children:[usize;3],stats:&mut ReachStats,l:ReachLimits)
        ->Result<usize,Gf3Error>{
        tick(stats,l,1)?;
        if children[0]==children[1]&&children[1]==children[2]{return Ok(children[0]);}
        let node=Node{level,children};
        if let Some(&id)=self.unique.get(&node){return Ok(id);}
        if self.nodes.len()>=self.cap{return Err(Gf3Error::StateBudget);}
        let id=self.nodes.len()+2;
        self.nodes.push(node);self.unique.insert(node,id);
        stats.symbolic_nodes_built+=1;
        Ok(id)
    }
    /// Shift a set by a ternary vector: branch t receives the old
    /// branch t-c. Variables absent from a reduced diagram are free.
    fn translate(&mut self,id:usize,delta:TritVector,slots:&[usize],
        memo:&mut BTreeMap<usize,usize>,stats:&mut ReachStats,l:ReachLimits)
        ->Result<usize,Gf3Error>{
        tick(stats,l,1)?;
        if id<2{return Ok(id);}
        if let Some(&v)=memo.get(&id){return Ok(v);}
        let node=self.node(id);let shift=delta.coordinate(slots[node.level]) as usize;
        let mut children=[0;3];
        for t in 0..3{
            children[t]=self.translate(node.children[(t+3-shift)%3],delta,slots,memo,stats,l)?;
        }
        let result=self.intern(node.level,children,stats,l)?;
        if memo.len()<self.cap{memo.insert(id,result);}
        Ok(result)
    }
    /// Exact Boolean union of two ordered ternary diagrams.
    fn union(&mut self,a:usize,b:usize,memo:&mut BTreeMap<(usize,usize),usize>,
        stats:&mut ReachStats,l:ReachLimits)->Result<usize,Gf3Error>{
        tick(stats,l,1)?;
        if a==TRUE||b==TRUE{return Ok(TRUE);}
        if a==FALSE||a==b{return Ok(b);}
        if b==FALSE{return Ok(a);}
        let key=(a.min(b),a.max(b));
        if let Some(&id)=memo.get(&key){return Ok(id);}
        let level=self.level(a).min(self.level(b));
        let ca=if self.level(a)==level{self.node(a).children}else{[a;3]};
        let cb=if self.level(b)==level{self.node(b).children}else{[b;3]};
        let mut children=[0;3];
        for t in 0..3{children[t]=self.union(ca[t],cb[t],memo,stats,l)?;}
        let result=self.intern(level,children,stats,l)?;
        // Memo storage is also bounded; a missing entry only repeats
        // an exact operation under the same aggregate work cap.
        if memo.len()<self.cap{memo.insert(key,result);}
        Ok(result)
    }
    fn finish(self,root:usize,slots:Vec<usize>,stats:&mut ReachStats,l:ReachLimits)
        ->Result<Diagram,Gf3Error>{
        // Retain only nodes reachable from the final root. Old
        // intermediate sets need not be stored in the compiled space.
        tick(stats,l,self.nodes.len())?;
        let mut live=vec![false;self.nodes.len()+2];let mut stack=vec![root];
        while let Some(id)=stack.pop(){
            if id<2||live[id]{continue;}
            tick(stats,l,1)?;live[id]=true;
            stack.extend(self.node(id).children);
        }
        let mut mapping=vec![0;live.len()];mapping[TRUE]=TRUE;
        let mut nodes=Vec::<Node>::new();
        for (i,node) in self.nodes.into_iter().enumerate(){
            if !live[i+2]{continue;}
            tick(stats,l,1)?;
            mapping[i+2]=nodes.len()+2;
            nodes.push(Node{level:node.level,children:node.children.map(|id|mapping[id])});
        }
        stats.symbolic_nodes_retained+=nodes.len();
        Ok(Diagram{slots,nodes,root:mapping[root]})
    }
}
struct Diagram{
    slots:Vec<usize>,
    nodes:Vec<Node>,
    root:usize,
}
impl Diagram{
    fn contains(&self,target:TritVector,stats:&mut ReachStats,l:ReachLimits)
        ->Result<bool,Gf3Error>{
        let mut id=self.root;
        while id>=2{
            tick(stats,l,1)?;
            let node=self.nodes[id-2];
            id=node.children[target.coordinate(self.slots[node.level]) as usize];
        }
        Ok(id==TRUE)
    }
    fn cardinality(&self,stats:&mut ReachStats,l:ReachLimits)->Result<TargetCount,Gf3Error>{
        let rank=self.slots.len();
        // Node IDs are topological: a child was interned before its
        // parent. Missing levels contribute all three possible trits.
        let mut counts=vec![TargetCount::ZERO,TargetCount::ONE];
        let count_edge=|id:usize,start:usize,counts:&[TargetCount]|->Result<TargetCount,Gf3Error>{
            let next=if id<2{rank}else{self.nodes[id-2].level};
            let gap=next.checked_sub(start).ok_or(Gf3Error::Invariant)?;
            counts[id].times_power(3,gap)
        };
        for node in &self.nodes{
            tick(stats,l,1)?;
            let mut count=TargetCount::ZERO;
            for id in node.children{
                let next=if id<2{rank}else{self.nodes[id-2].level};
                tick(stats,l,next.saturating_sub(node.level))?;
                count=count.add(count_edge(id,node.level+1,&counts)?)?;
            }
            counts.push(count);
        }
        tick(stats,l,rank)?;
        count_edge(self.root,0,&counts)
    }
}
type FactorKey=(usize,Vec<TritVector>);
type SharedDiagram=(Arc<Diagram>,TargetCount);
#[derive(Default)]
pub(super) struct FactorCache{
    diagrams:BTreeMap<FactorKey,SharedDiagram>,
}
fn dense(value:TritVector,slots:&[usize])->TritVector{
    let mut result=TritVector::ZERO;
    for (i,&p) in slots.iter().enumerate(){
        match value.coordinate(p){1=>result.ones|=1u128<<i,2=>result.twos|=1u128<<i,_=>{}}
    }
    result
}
enum Factor{
    Boolean(u128),
    Full(usize),
    Diagram{slots:Vec<usize>,diagram:Arc<Diagram>,count:TargetCount},
}
impl Factor{
    fn build(group:&AffineSystem,remaining:&mut usize,cache:&mut FactorCache,
        stats:&mut ReachStats,l:ReachLimits)->Result<Self,Gf3Error>{
        let mut slots:Vec<_>=group.pivot_columns.iter().map(|&(p,_)|p).collect();
        slots.sort_unstable();
        let mask=slots.iter().fold(0u128,|m,&p|m|(1u128<<p));
        tick(stats,l,slots.len())?;
        stats.symbolic_factors+=1;
        if group.free_columns.is_empty(){
            stats.symbolic_boolean_dimensions+=slots.len();
            return Ok(Self::Boolean(mask));
        }
        // Normalize coordinates, not arbitrary bases. Exact column
        // multiset equality (including repeated columns) establishes
        // sharing across translated coordinate positions and order.
        let n=group.free_columns.len();
        let lg=usize::BITS as usize-n.max(1).leading_zeros() as usize;
        tick(stats,l,n.saturating_mul(slots.len().saturating_add(lg).saturating_add(1)))?;
        let mut columns:Vec<_>=group.free_columns.iter().map(|&(_,v)|dense(v,&slots)).collect();
        columns.sort_unstable();
        let key=(slots.len(),columns);
        if let Some((diagram,count))=cache.diagrams.get(&key){
            stats.symbolic_shared_factors+=1;
            return if diagram.root==TRUE{
                stats.symbolic_full_dimensions+=slots.len();
                Ok(Self::Full(slots.len()))
            }else{Ok(Self::Diagram{slots,diagram:Arc::clone(diagram),count:*count})};
        }
        let mut builder=Builder::new(*remaining);
        let mut root=TRUE;
        for level in (0..slots.len()).rev(){
            root=builder.intern(level,[root,root,FALSE],stats,l)?;
        }
        let dense_slots:Vec<_>=(0..slots.len()).collect();
        for &delta in &key.1{
            tick(stats,l,1)?;
            if root==TRUE{break;}
            let shifted=builder.translate(root,delta,&dense_slots,&mut BTreeMap::new(),stats,l)?;
            root=builder.union(root,shifted,&mut BTreeMap::new(),stats,l)?;
        }
        *remaining-=builder.nodes.len();
        let diagram=Arc::new(builder.finish(root,dense_slots,stats,l)?);
        let count=diagram.cardinality(stats,l)?;
        // The temporary construction cache is discarded when the
        // snapshot is returned. Only shared immutable diagrams remain.
        cache.diagrams.insert(key,(Arc::clone(&diagram),count));
        if root==TRUE{
            stats.symbolic_full_dimensions+=slots.len();
            Ok(Self::Full(slots.len()))
        }else{Ok(Self::Diagram{slots,diagram,count})}
    }
    fn contains(&self,target:TritVector,stats:&mut ReachStats,l:ReachLimits)
        ->Result<bool,Gf3Error>{
        tick(stats,l,1)?;
        match self{
            Self::Boolean(mask)=>Ok(target.twos&mask==0),
            Self::Full(_)=>Ok(true),
            Self::Diagram{slots,diagram,..}=>{
                tick(stats,l,slots.len())?;
                diagram.contains(dense(target,slots),stats,l)
            }
        }
    }
    fn count(&self,stats:&mut ReachStats,l:ReachLimits)->Result<TargetCount,Gf3Error>{
        match self{
            Self::Boolean(mask)=>{let n=mask.count_ones() as usize;tick(stats,l,n)?;TargetCount::ONE.times_power(2,n)}
            Self::Full(n)=>{tick(stats,l,*n)?;TargetCount::ONE.times_power(3,*n)}
            Self::Diagram{count,..}=>Ok(*count),
        }
    }
}
pub(super) struct SymbolicComponent{
    mask:u128,
    basis:Vec<(usize,BasisRow)>,
    factors:Vec<Factor>,
}
impl SymbolicComponent{
    pub(super) fn build(mask:u128,basis:&[(usize,BasisRow)],groups:&[AffineSystem],
        remaining:&mut usize,cache:&mut FactorCache,stats:&mut ReachStats,l:ReachLimits)->Result<Self,Gf3Error>{
        tick(stats,l,basis.len())?;
        let mut factors=Vec::new();
        for group in groups{factors.push(Factor::build(group,remaining,cache,stats,l)?);}
        Ok(Self{mask,basis:basis.to_vec(),factors})
    }
    fn contains(&self,target:TritVector,stats:&mut ReachStats,l:ReachLimits)->Result<bool,Gf3Error>{
        let mut residual=TritVector{ones:target.ones&self.mask,twos:target.twos&self.mask};
        let mut coords=TritVector::ZERO;
        for &(p,row) in &self.basis{
            tick(stats,l,1)?;
            let k=residual.coordinate(p);
            if k!=0{residual=residual.quotient(row.value,p);coords=coords.add(row.coeff.scaled(k));}
        }
        if residual!=TritVector::ZERO{return Ok(false);}
        for factor in &self.factors{if !factor.contains(coords,stats,l)?{return Ok(false);}}
        Ok(true)
    }
}
/// Immutable compiled snapshot of the distinct reachable targets.
/// Later edits to the source index do not alter this snapshot.
pub struct TargetSpace{
    width:usize,
    rows:Vec<(TritVector,usize)>,
    components:Vec<SymbolicComponent>,
    covered:u128,
    count:TargetCount,
    limits:ReachLimits,
}
impl TargetSpace{
    pub(super) fn new(width:usize,rows:Vec<(TritVector,usize)>,components:Vec<SymbolicComponent>,
        stats:&mut ReachStats,l:ReachLimits)->Result<Self,Gf3Error>{
        tick(stats,l,rows.len())?;
        let mut count=TargetCount::ONE.times_power(3,rows.len())?;
        let mut covered=0u128;
        for component in &components{
            if covered&component.mask!=0{return Err(Gf3Error::Invariant);}
            covered|=component.mask;
            for factor in &component.factors{count=count.mul(factor.count(stats,l)?)?;}
        }
        Ok(Self{width,rows,components,covered,count,limits:l})
    }
    pub fn width(&self)->usize{self.width}
    pub fn saturated_dimensions(&self)->usize{self.rows.len()}
    pub fn cardinality(&self)->TargetCount{self.count}
    /// Membership needs only quotient projection, prepared echelon
    /// reduction and decision-diagram traversal, not a Boolean solver.
    pub fn contains(&self,mut target:TritVector)->Result<bool,Gf3Error>{
        if !target.valid(self.width){return Err(Gf3Error::InvalidShape);}
        let mut stats=ReachStats::default();let l=self.limits;
        for &(row,p) in &self.rows{tick(&mut stats,l,1)?;target=target.quotient(row,p);}
        if support(target)&!self.covered!=0{return Ok(false);}
        for component in &self.components{
            if !component.contains(target,&mut stats,l)?{return Ok(false);}
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_count_supports_full_ternary_width(){
        let n=TargetCount::ONE.times_power(3,128).unwrap();
        assert_eq!(n.to_string(),"11790184577738583171520872861412518665678211592275841109096961");
        assert!(n.as_u128().is_none());
        assert_eq!(TargetCount::ONE.times_power(2,128).unwrap().to_string(),"340282366920938463463374607431768211456");
    }
    #[test]
    fn identical_dense_factors_share_diagram_and_count_without_recompilation(){
        let l=ReachLimits::default();let mut cap=l.max_states;
        let mut cache=FactorCache::default();let mut stats=ReachStats::default();
        let a=AffineSystem{pivot_columns:vec![(0,1),(3,2)],
            free_columns:vec![(3,TritVector{ones:9,twos:0})],target:TritVector::ZERO};
        let b=AffineSystem{pivot_columns:vec![(87,4),(12,5)],
            free_columns:vec![(6,TritVector{ones:(1u128<<87)|(1u128<<12),twos:0})],target:TritVector::ZERO};
        let a=Factor::build(&a,&mut cap,&mut cache,&mut stats,l).unwrap();
        let built=stats.symbolic_nodes_built;
        let b=Factor::build(&b,&mut cap,&mut cache,&mut stats,l).unwrap();
        assert_eq!(stats.symbolic_nodes_built,built);
        assert_eq!(stats.symbolic_shared_factors,1);
        let (Factor::Diagram{diagram:x,..},Factor::Diagram{diagram:y,..})=(&a,&b)
            else{panic!("expected dependent diagrams");};
        assert!(Arc::ptr_eq(x,y));
        assert_eq!(a.count(&mut stats,l).unwrap().as_u128(),Some(7));
        assert_eq!(b.count(&mut stats,l).unwrap().as_u128(),Some(7));
        assert!(!b.contains(TritVector{ones:0,twos:1u128<<12},&mut stats,l).unwrap());
    }
    #[test]
    fn ternary_diagram_union_preserves_every_small_cube_translation(){
        let l=ReachLimits::default();
        for a in 0..9{for b in 0..9{
            let v=|n:usize|TritVector::from_trits(&[(n%3) as u8,(n/3) as u8]).unwrap();
            let group=AffineSystem{pivot_columns:vec![(0,0),(1,1)],free_columns:vec![(2,v(a)),(3,v(b))],target:TritVector::ZERO};
            let mut stats=ReachStats::default();let mut cap=l.max_states;
            let factor=Factor::build(&group,&mut cap,&mut FactorCache::default(),&mut stats,l).unwrap();
            let mut total=0;
            for t in 0..9{
                let target=v(t);
                let expected=(0..4).any(|z|{
                    let mut r=target;
                    if z&1!=0{r=r.sub(v(a));}
                    if z&2!=0{r=r.sub(v(b));}
                    r.twos==0
                });
                assert_eq!(factor.contains(target,&mut stats,l).unwrap(),expected);
                total+=usize::from(expected);
            }
            assert_eq!(factor.count(&mut stats,l).unwrap().as_u128(),Some(total as u128));
        }}
    }
}
