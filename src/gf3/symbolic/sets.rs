//! Exact set algebra in a common ambient coordinate order.
//! Pull back factor predicates along linear maps, rather than
//! enumerating all reachable targets or requiring identical bases.
use super::*;
mod additive;
pub use additive::{AffineHull,TranslationQuotient};

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum SetOp{Union,Intersection,Difference,SymmetricDifference}
impl SetOp{
    fn accept(self,a:bool,b:bool)->bool{
        match self{Self::Union=>a||b,Self::Intersection=>a&&b,
            Self::Difference=>a&&!b,Self::SymmetricDifference=>a!=b}
    }
}
/// Exact overlap of two sets in the same ambient space. The
/// three disjoint cardinalities also decide equality and inclusion.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct SetRelation{
    pub intersection:TargetCount,
    pub left_only:TargetCount,
    pub right_only:TargetCount,
}
impl SetRelation{
    pub fn equal(&self)->bool{self.left_only==TargetCount::ZERO&&self.right_only==TargetCount::ZERO}
    pub fn left_subset(&self)->bool{self.left_only==TargetCount::ZERO}
    pub fn right_subset(&self)->bool{self.right_only==TargetCount::ZERO}
    pub fn disjoint(&self)->bool{self.intersection==TargetCount::ZERO}
}
fn subtract(a:TargetCount,b:TargetCount)->Result<TargetCount,Gf3Error>{
    let mut result=[0u64;4];let mut borrow=false;
    for (i,digit) in result.iter_mut().enumerate(){
        let (x,b1)=a.0[i].overflowing_sub(b.0[i]);
        let (x,b2)=x.overflowing_sub(u64::from(borrow));
        *digit=x;borrow=b1||b2;
    }
    if borrow{return Err(Gf3Error::Invariant);}
    Ok(TargetCount(result))
}
/// Count a conjunction directly across two independent arenas.
/// Memoized pairs count suffix assignments from their first
/// decision level; skipped levels multiply by powers of three.
/// No resulting intersection diagram is allocated.
struct Overlap<'a>{
    a:&'a Diagram,
    b:&'a Diagram,
    width:usize,
    memo:BTreeMap<(usize,usize),TargetCount>,
}
impl Overlap<'_>{
    fn level(d:&Diagram,id:usize,width:usize)->usize{
        if id<2{width}else{d.nodes[id-2].level}
    }
    fn count(&mut self,a:usize,b:usize,start:usize,
        stats:&mut ReachStats,l:ReachLimits)->Result<TargetCount,Gf3Error>{
        tick(stats,l,1)?;
        if a==FALSE||b==FALSE{return Ok(TargetCount::ZERO);}
        let la=Self::level(self.a,a,self.width);
        let lb=Self::level(self.b,b,self.width);
        let level=la.min(lb);
        let gap=level.checked_sub(start).ok_or(Gf3Error::Invariant)?;
        let key=(a,b);
        let count=if level==self.width{TargetCount::ONE}
        else if let Some(&count)=self.memo.get(&key){
            stats.symbolic_overlap_memo_hits+=1;count
        }else{
            stats.symbolic_overlap_pairs+=1;
            let ca=if la==level{self.a.nodes[a-2].children}else{[a;3]};
            let cb=if lb==level{self.b.nodes[b-2].children}else{[b;3]};
            let mut count=TargetCount::ZERO;
            for t in 0..3{count=count.add(self.count(ca[t],cb[t],level+1,stats,l)?)?;}
            if self.memo.len()<l.max_states{self.memo.insert(key,count);}
            count
        };
        tick(stats,l,gap)?;
        count.times_power(3,gap)
    }
}
/// Ordered ternary set, with the original ambient coordinates as
/// its decision order. Results may be empty or exclude zero.
pub struct SymbolicSet{
    width:usize,
    diagram:Diagram,
    count:TargetCount,
    limits:ReachLimits,
}
impl Builder{
    fn apply_set(&mut self,op:SetOp,a:usize,b:usize,
        memo:&mut BTreeMap<(usize,usize),usize>,stats:&mut ReachStats,l:ReachLimits)
        ->Result<usize,Gf3Error>{
        tick(stats,l,1)?;
        if a<2&&b<2{return Ok(usize::from(op.accept(a==TRUE,b==TRUE)));}
        match op{
            SetOp::Union=>{
                if a==TRUE||b==TRUE{return Ok(TRUE);}
                if a==FALSE||a==b{return Ok(b);}
                if b==FALSE{return Ok(a);}
            }
            SetOp::Intersection=>{
                if a==FALSE||b==FALSE{return Ok(FALSE);}
                if a==TRUE||a==b{return Ok(b);}
                if b==TRUE{return Ok(a);}
            }
            SetOp::Difference=>{
                if a==FALSE||b==TRUE||a==b{return Ok(FALSE);}
                if b==FALSE{return Ok(a);}
            }
            SetOp::SymmetricDifference=>{
                if a==b{return Ok(FALSE);}
                if a==FALSE{return Ok(b);}
                if b==FALSE{return Ok(a);}
            }
        }
        let key=if op==SetOp::Difference{(a,b)}else{(a.min(b),a.max(b))};
        if let Some(&id)=memo.get(&key){return Ok(id);}
        let level=self.level(a).min(self.level(b));
        let ca=if self.level(a)==level{self.node(a).children}else{[a;3]};
        let cb=if self.level(b)==level{self.node(b).children}else{[b;3]};
        let mut children=[0;3];
        for t in 0..3{children[t]=self.apply_set(op,ca[t],cb[t],memo,stats,l)?;}
        let result=self.intern(level,children,stats,l)?;
        if memo.len()<self.cap{memo.insert(key,result);}
        Ok(result)
    }
    fn combine(&mut self,op:SetOp,a:usize,b:usize,stats:&mut ReachStats,l:ReachLimits)
        ->Result<usize,Gf3Error>{
        self.apply_set(op,a,b,&mut BTreeMap::new(),stats,l)
    }
    fn import(&mut self,d:&Diagram,stats:&mut ReachStats,l:ReachLimits)
        ->Result<usize,Gf3Error>{
        // Child IDs precede parents. Interning both operands into
        // one arena also merges exactly equal subgraphs.
        let mut map=vec![FALSE,TRUE];
        for node in &d.nodes{
            tick(stats,l,1)?;
            let id=self.intern(node.level,node.children.map(|i|map[i]),stats,l)?;
            map.push(id);
        }
        Ok(map[d.root])
    }
}

/// Transpose a linear map represented by its unit images. Each
/// returned vector is one scalar linear form in ambient variables.
fn transpose(images:&[TritVector],stats:&mut ReachStats,l:ReachLimits)
    ->Result<[TritVector;128],Gf3Error>{
    let mut forms=[TritVector::ZERO;128];
    for (i,&v) in images.iter().enumerate(){
        tick(stats,l,1)?;
        for p in support_positions(support(v)){
            tick(stats,l,1)?;
            match v.coordinate(p){1=>forms[p].ones|=1u128<<i,
                2=>forms[p].twos|=1u128<<i,_=>unreachable!()}
        }
    }
    Ok(forms)
}
struct Pullback<'a>{
    builder:&'a mut Builder,
    forms:BTreeMap<TritVector,[usize;3]>,
}
impl Pullback<'_>{
    /// Compile all three predicates f(x)=t. The suffix automaton
    /// has only three residue states per participating coordinate.
    fn predicates(&mut self,form:TritVector,stats:&mut ReachStats,l:ReachLimits)
        ->Result<[usize;3],Gf3Error>{
        if let Some(&roots)=self.forms.get(&form){return Ok(roots);}
        let mut roots=[TRUE,FALSE,FALSE];
        let mut remaining=support(form);
        while remaining!=0{
            let p=127-remaining.leading_zeros() as usize;
            remaining&=!(1u128<<p);
            let k=form.coordinate(p) as usize;
            let old=roots;
            for t in 0..3{
                roots[t]=self.builder.intern(p,
                    std::array::from_fn(|v|old[(t+6-k*v)%3]),stats,l)?;
            }
        }
        stats.symbolic_linear_forms+=1;
        if self.forms.len()<l.max_states{self.forms.insert(form,roots);}
        Ok(roots)
    }
    /// Substitute the actual ambient scalar form for every decision
    /// in a local factor. Child pullbacks are already available.
    fn diagram(&mut self,diagram:&Diagram,slots:&[usize],forms:&[TritVector;128],
        stats:&mut ReachStats,l:ReachLimits)->Result<usize,Gf3Error>{
        let mut map=vec![FALSE,TRUE];
        for node in &diagram.nodes{
            tick(stats,l,1)?;
            let form=forms[slots[diagram.slots[node.level]]];
            let predicates=self.predicates(form,stats,l)?;
            let mut root=FALSE;
            for t in 0..3{
                let child=map[node.children[t]];
                let branch=self.builder.combine(SetOp::Intersection,predicates[t],child,stats,l)?;
                root=self.builder.combine(SetOp::Union,root,branch,stats,l)?;
            }
            map.push(root);
        }
        Ok(map[diagram.root])
    }
    fn require_zero(&mut self,mut root:usize,forms:&[TritVector;128],mask:u128,
        stats:&mut ReachStats,l:ReachLimits)->Result<usize,Gf3Error>{
        for p in support_positions(mask){
            tick(stats,l,1)?;
            if forms[p]==TritVector::ZERO{continue;}
            let eq=self.predicates(forms[p],stats,l)?[0];
            root=self.builder.combine(SetOp::Intersection,root,eq,stats,l)?;
        }
        Ok(root)
    }
    fn space(&mut self,space:&TargetSpace,stats:&mut ReachStats,l:ReachLimits)
        ->Result<usize,Gf3Error>{
        let width=space.width;
        tick(stats,l,width)?;
        if space.count==TargetCount::ONE.times_power(3,width)?{return Ok(TRUE);}
        let mut images=Vec::with_capacity(width);
        for p in 0..width{
            let mut v=TritVector{ones:1u128<<p,twos:0};
            for &(row,q) in &space.rows{
                tick(stats,l,1)?;v=v.quotient(row,q);
            }
            images.push(v);
        }
        let projected=transpose(&images,stats,l)?;
        let width_mask=if width==128{u128::MAX}else{(1u128<<width)-1};
        let mut root=self.require_zero(TRUE,&projected,width_mask&!space.covered,stats,l)?;
        for component in &space.components{
            // The component reduction is linear, including its
            // out-of-span residual. Zero residual is a separate
            // constraint, not assumed by the coordinate factors.
            let mut residuals=Vec::with_capacity(width);
            let mut coordinates=Vec::with_capacity(width);
            for &v in &images{
                tick(stats,l,1)?;
                let mut residual=TritVector{ones:v.ones&component.mask,twos:v.twos&component.mask};
                let mut coords=TritVector::ZERO;
                for &(p,row) in &component.basis{
                    tick(stats,l,1)?;
                    let k=residual.coordinate(p);
                    if k!=0{residual=residual.quotient(row.value,p);
                        coords=coords.add(row.coeff.scaled(k));}
                }
                residuals.push(residual);coordinates.push(coords);
            }
            let residual_forms=transpose(&residuals,stats,l)?;
            root=self.require_zero(root,&residual_forms,component.mask,stats,l)?;
            let forms=transpose(&coordinates,stats,l)?;
            for factor in &component.factors{
                match factor{
                    Factor::Full(_)=>{},
                    Factor::Boolean(mask)=>{
                        for p in support_positions(*mask){
                            let eq=self.predicates(forms[p],stats,l)?;
                            let allowed=self.builder.combine(SetOp::Union,eq[0],eq[1],stats,l)?;
                            root=self.builder.combine(SetOp::Intersection,root,allowed,stats,l)?;
                        }
                    }
                    Factor::Diagram{slots,diagram,..}=>{
                        let predicate=self.diagram(diagram,slots,&forms,stats,l)?;
                        root=self.builder.combine(SetOp::Intersection,root,predicate,stats,l)?;
                    }
                }
            }
        }
        Ok(root)
    }
}
impl SymbolicSet{
    fn finish(width:usize,builder:Builder,root:usize,mut stats:ReachStats,l:ReachLimits)
        ->Result<(Self,ReachStats),Gf3Error>{
        let diagram=builder.finish(root,(0..width).collect(),&mut stats,l)?;
        let count=diagram.cardinality(&mut stats,l)?;
        Ok((Self{width,diagram,count,limits:l},stats))
    }
    pub fn width(&self)->usize{self.width}
    pub fn cardinality(&self)->TargetCount{self.count}
    pub fn node_count(&self)->usize{self.diagram.nodes.len()}
    pub fn is_empty(&self)->bool{self.diagram.root==FALSE}
    pub fn contains(&self,target:TritVector)->Result<bool,Gf3Error>{
        if !target.valid(self.width){return Err(Gf3Error::InvalidShape);}
        self.diagram.contains(target,&mut ReachStats::default(),self.limits)
    }
    pub fn combine(&self,other:&Self,op:SetOp,l:ReachLimits)
        ->Result<(Self,ReachStats),Gf3Error>{
        if self.width!=other.width{return Err(Gf3Error::InvalidShape);}
        let mut stats=ReachStats::default();let mut builder=Builder::new(l.max_states);
        let a=builder.import(&self.diagram,&mut stats,l)?;
        let b=builder.import(&other.diagram,&mut stats,l)?;
        let root=builder.combine(op,a,b,&mut stats,l)?;
        Self::finish(self.width,builder,root,stats,l)
    }
    /// Compare sets without materializing their intersection, union,
    /// or difference. Work is bounded by the visited decision pairs
    /// and exact arithmetic; memo exhaustion causes recomputation
    /// under the same work cap, never an approximate answer.
    pub fn relation(&self,other:&Self,l:ReachLimits)->Result<(SetRelation,ReachStats),Gf3Error>{
        if self.width!=other.width{return Err(Gf3Error::InvalidShape);}
        let mut stats=ReachStats::default();
        let intersection=Overlap{a:&self.diagram,b:&other.diagram,width:self.width,memo:BTreeMap::new()}
            .count(self.diagram.root,other.diagram.root,0,&mut stats,l)?;
        let left_only=subtract(self.count,intersection)?;
        let right_only=subtract(other.count,intersection)?;
        Ok((SetRelation{intersection,left_only,right_only},stats))
    }
    /// Translate the set by a fixed vector (Minkowski sum with a
    /// singleton). This is not a general Minkowski sum.
    pub fn translated(&self,delta:TritVector,l:ReachLimits)
        ->Result<(Self,ReachStats),Gf3Error>{
        if !delta.valid(self.width){return Err(Gf3Error::InvalidShape);}
        let mut stats=ReachStats::default();let mut builder=Builder::new(l.max_states);
        let root=builder.import(&self.diagram,&mut stats,l)?;
        let root=builder.translate(root,delta,&self.diagram.slots,&mut BTreeMap::new(),&mut stats,l)?;
        Self::finish(self.width,builder,root,stats,l)
    }
    /// Complement relative to the complete F3^width ambient space.
    pub fn complement(&self,l:ReachLimits)->Result<(Self,ReachStats),Gf3Error>{
        let mut stats=ReachStats::default();let mut builder=Builder::new(l.max_states);
        let root=builder.import(&self.diagram,&mut stats,l)?;
        let root=builder.combine(SetOp::Difference,TRUE,root,&mut stats,l)?;
        Self::finish(self.width,builder,root,stats,l)
    }
}
impl TargetSpace{
    /// Explicit, bounded conversion to a common ambient decision
    /// order. The original factorized snapshot remains unchanged.
    pub fn to_set(&self,l:ReachLimits)->Result<(SymbolicSet,ReachStats),Gf3Error>{
        let mut stats=ReachStats::default();let mut builder=Builder::new(l.max_states);
        let root=Pullback{builder:&mut builder,forms:BTreeMap::new()}.space(self,&mut stats,l)?;
        SymbolicSet::finish(self.width,builder,root,stats,l)
    }
    /// Combine even snapshots with different saturation sequences,
    /// bases, and factor partitions. Both pullbacks share one arena
    /// and one budget; no ambient target enumeration is performed.
    pub fn combine(&self,other:&Self,op:SetOp,l:ReachLimits)
        ->Result<(SymbolicSet,ReachStats),Gf3Error>{
        if self.width!=other.width{return Err(Gf3Error::InvalidShape);}
        let mut stats=ReachStats::default();let mut builder=Builder::new(l.max_states);
        let (a,b)={
            let mut pullback=Pullback{builder:&mut builder,forms:BTreeMap::new()};
            (pullback.space(self,&mut stats,l)?,pullback.space(other,&mut stats,l)?)
        };
        let root=builder.combine(op,a,b,&mut stats,l)?;
        SymbolicSet::finish(self.width,builder,root,stats,l)
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use crate::gf3::incremental::IncrementalReach;
    fn v(n:usize)->TritVector{TritVector::from_trits(&[(n%3) as u8,(n/3) as u8]).unwrap()}
    fn space(width:usize,columns:&[TritVector])->TargetSpace{
        let mut i=IncrementalReach::new(width,ReachLimits::default()).unwrap();
        for (id,&column) in columns.iter().enumerate(){i.insert(id as u64,column).unwrap();}
        i.compile_target_space().unwrap().0
    }
    #[test]
    fn exact_operations_across_different_quotients_and_bases(){
        let l=ReachLimits::default();
        let a=space(2,&[v(4),v(4),v(1)]);
        let b=space(2,&[v(1),v(3),v(4)]);
        for op in [SetOp::Union,SetOp::Intersection,SetOp::Difference,SetOp::SymmetricDifference]{
            let (set,_)=a.combine(&b,op,l).unwrap();
            let mut count=0u128;
            for n in 0..9{
                let t=v(n);let expected=op.accept(a.contains(t).unwrap(),b.contains(t).unwrap());
                assert_eq!(set.contains(t).unwrap(),expected);count+=u128::from(expected);
            }
            assert_eq!(set.cardinality().as_u128(),Some(count));
        }
    }
    #[test]
    fn pullback_enforces_span_and_uncovered_coordinates(){
        let l=ReachLimits::default();
        let a=space(3,&[v(4)]);
        let (set,_)=a.to_set(l).unwrap();
        assert_eq!(set.cardinality().as_u128(),Some(2));
        for n in 0..27{
            let t=TritVector::from_trits(&[(n%3) as u8,((n/3)%3) as u8,(n/9) as u8]).unwrap();
            assert_eq!(set.contains(t).unwrap(),a.contains(t).unwrap());
        }
    }
    #[test]
    fn translated_and_complemented_sets_preserve_exact_count_and_membership(){
        let l=ReachLimits::default();
        let (a,_)=space(2,&[v(1),v(3),v(4)]).to_set(l).unwrap();
        let (b,_)=a.translated(v(5),l).unwrap();
        let (c,_)=b.complement(l).unwrap();
        assert_eq!(a.cardinality(),b.cardinality());
        assert_eq!(c.cardinality().as_u128(),Some(2));
        for n in 0..9{
            assert_eq!(b.contains(v(n)).unwrap(),a.contains(v(n).sub(v(5))).unwrap());
            assert_ne!(b.contains(v(n)).unwrap(),c.contains(v(n)).unwrap());
        }
        assert!(b.combine(&c,SetOp::Intersection,l).unwrap().0.is_empty());
        assert_eq!(b.combine(&c,SetOp::Union,l).unwrap().0.cardinality().as_u128(),Some(9));
    }
    #[test]
    fn exact_overlap_and_inclusion_without_allocating_result_nodes(){
        let l=ReachLimits::default();
        let (a,_)=space(2,&[v(1),v(3),v(4)]).to_set(l).unwrap();
        let (b,_)=space(2,&[v(1),v(3)]).to_set(l).unwrap();
        let (rel,stats)=a.relation(&b,l).unwrap();
        assert_eq!(rel.intersection.as_u128(),Some(4));
        assert_eq!(rel.left_only.as_u128(),Some(3));
        assert_eq!(rel.right_only,TargetCount::ZERO);
        assert!(rel.right_subset());assert!(!rel.left_subset());assert!(!rel.equal());
        assert_eq!(stats.symbolic_nodes_built,0);
        let (eq,_)=a.relation(&a,l).unwrap();
        assert!(eq.equal());assert!(!eq.disjoint());
        let (c,_)=a.complement(l).unwrap();
        assert!(a.relation(&c,l).unwrap().0.disjoint());
    }
    #[test]
    fn ordered_pair_count_handles_skipped_levels_and_full_width_arithmetic(){
        let l=ReachLimits::default();
        let columns:Vec<_>=(0..128).map(|p|TritVector{ones:1u128<<p,twos:0}).collect();
        let (cube,_)=space(128,&columns).to_set(l).unwrap();
        let (other,_)=cube.complement(l).unwrap();
        let (rel,stats)=cube.relation(&other,l).unwrap();
        assert!(rel.disjoint());
        assert_eq!(rel.left_only,cube.cardinality());
        assert_eq!(rel.right_only,other.cardinality());
        assert_eq!(stats.symbolic_nodes_built,0);
        let (full,_)=cube.combine(&other,SetOp::Union,l).unwrap();
        let (rel,_)=full.relation(&cube,l).unwrap();
        assert!(rel.right_subset());
        assert_eq!(rel.intersection,cube.cardinality());
        assert_eq!(rel.left_only,other.cardinality());
    }
    #[test]
    fn all_small_three_column_pullbacks_preserve_membership_and_count(){
        let l=ReachLimits::default();
        for a in 0..9{for b in 0..9{for c in 0..9{
            let original=[v(a),v(b),v(c)];
            let source=space(2,&original);
            let (compiled,_)=source.to_set(l).unwrap();
            assert_eq!(source.cardinality(),compiled.cardinality());
            for n in 0..9{
                let target=v(n);
                assert_eq!(compiled.contains(target).unwrap(),
                    reach_boolean(2,&original,target,l).unwrap().witness.is_some());
            }
        }}}
    }
    #[test]
    fn small_set_pairs_match_explicit_boolean_set_algebra(){
        let l=ReachLimits::default();
        let sets:Vec<_>=(0..9).flat_map(|a|(0..9).map(move|b|[v(a),v(b)]))
            .map(|columns|space(2,&columns).to_set(l).unwrap().0).collect();
        let masks:Vec<u16>=sets.iter().map(|set|(0..9).fold(0u16,|mask,n|
            if set.contains(v(n)).unwrap(){mask|(1u16<<n)}else{mask})).collect();
        for (i,a) in sets.iter().enumerate(){for (j,b) in sets.iter().enumerate(){
            let (rel,_)=a.relation(b,l).unwrap();
            let x=masks[i];let y=masks[j];
            assert_eq!(rel.intersection.as_u128(),Some((x&y).count_ones() as u128));
            assert_eq!(rel.left_only.as_u128(),Some((x&!y).count_ones() as u128));
            assert_eq!(rel.right_only.as_u128(),Some((y&!x).count_ones() as u128));
            for (op,expected) in [(SetOp::Union,x|y),(SetOp::Intersection,x&y),
                (SetOp::Difference,x&!y),(SetOp::SymmetricDifference,x^y)]{
                let (out,_)=a.combine(b,op,l).unwrap();
                assert_eq!(out.cardinality().as_u128(),Some(expected.count_ones() as u128));
                for n in 0..9{assert_eq!(out.contains(v(n)).unwrap(),expected&(1u16<<n)!=0);}
            }
        }}
    }
    #[test]
    fn full_width_spaces_and_empty_complements_need_no_decision_nodes(){
        let l=ReachLimits{max_states:0,..ReachLimits::default()};
        let columns:Vec<_>=(0..128).flat_map(|p|[TritVector{ones:1u128<<p,twos:0};2]).collect();
        let a=space(128,&columns);
        let (set,_)=a.to_set(l).unwrap();
        assert_eq!(set.node_count(),0);
        assert_eq!(set.cardinality(),a.cardinality());
        let (empty,_)=set.complement(l).unwrap();
        assert!(empty.is_empty());assert_eq!(empty.node_count(),0);
        assert_eq!(empty.cardinality(),TargetCount::ZERO);
        assert!(set.combine(&empty,SetOp::Difference,l).unwrap().0.contains(TritVector::ZERO).unwrap());
        assert!(matches!(space(2,&[v(1)]).to_set(l),Err(Gf3Error::StateBudget)));
    }
}
