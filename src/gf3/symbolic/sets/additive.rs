//! Boolean-support convolution and additive closure over F3.
//! Multiplicities are deliberately not represented.
use super::*;
mod stabilizer;
pub use stabilizer::TranslationQuotient;

struct Convolution<'a>{
    builder:&'a mut Builder,
    pairs:BTreeMap<(usize,usize),usize>,
    unions:BTreeMap<(usize,usize),usize>,
}
impl Convolution<'_>{
    fn sum(&mut self,a:usize,b:usize,stats:&mut ReachStats,l:ReachLimits)
        ->Result<usize,Gf3Error>{
        tick(stats,l,1)?;
        if a==FALSE||b==FALSE{return Ok(FALSE);}
        // A nonempty suffix plus the entire suffix space is full.
        // Every non-false reduced node denotes a nonempty set.
        if a==TRUE||b==TRUE{return Ok(TRUE);}
        let key=(a.min(b),a.max(b));
        if let Some(&id)=self.pairs.get(&key){
            stats.symbolic_sum_memo_hits+=1;return Ok(id);
        }
        stats.symbolic_sum_pairs+=1;
        let la=self.builder.level(a);let lb=self.builder.level(b);
        let level=la.min(lb);
        let ca=if la==level{self.builder.node(a).children}else{[a;3]};
        let cb=if lb==level{self.builder.node(b).children}else{[b;3]};
        let mut children=[FALSE;3];
        if la!=lb{
            // The skipped coordinate is unrestricted in one operand.
            // Every output residue therefore has the same suffix sum.
            stats.symbolic_sum_free_levels+=1;
            let mut root=FALSE;
            for t in 0..3{
                let (x,y)=if la<lb{(ca[t],b)}else{(a,cb[t])};
                let r=self.sum(x,y,stats,l)?;
                root=self.builder.union(root,r,&mut self.unions,stats,l)?;
                if root==TRUE{break;}
            }
            children.fill(root);
        }else{
            for t in 0..3{
                let mut root=FALSE;
                for u in 0..3{
                    let r=self.sum(ca[u],cb[(t+3-u)%3],stats,l)?;
                    root=self.builder.union(root,r,&mut self.unions,stats,l)?;
                    if root==TRUE{break;}
                }
                children[t]=root;
            }
        }
        let root=self.builder.intern(level,children,stats,l)?;
        if self.pairs.len()<self.builder.cap{self.pairs.insert(key,root);}
        Ok(root)
    }
}
fn convolution(builder:&mut Builder,a:usize,b:usize,stats:&mut ReachStats,l:ReachLimits)
    ->Result<usize,Gf3Error>{
    Convolution{builder,pairs:BTreeMap::new(),unions:BTreeMap::new()}.sum(a,b,stats,l)
}
fn zero_point(builder:&mut Builder,width:usize,stats:&mut ReachStats,l:ReachLimits)
    ->Result<usize,Gf3Error>{
    let mut root=TRUE;
    for p in (0..width).rev(){root=builder.intern(p,[root,FALSE,FALSE],stats,l)?;}
    Ok(root)
}
impl SymbolicSet{
    /// Exact set sum {a+b : a in self, b in other}, modulo three.
    /// The recurrence operates on suffix decision pairs, not points.
    pub fn minkowski_sum(&self,other:&Self,l:ReachLimits)
        ->Result<(Self,ReachStats),Gf3Error>{
        if self.width!=other.width{return Err(Gf3Error::InvalidShape);}
        let mut stats=ReachStats::default();let mut builder=Builder::new(l.max_states);
        let root=if self.is_empty()||other.is_empty(){FALSE}
        else if self.diagram.root==TRUE||other.diagram.root==TRUE{TRUE}
        else{
            let a=builder.import(&self.diagram,&mut stats,l)?;
            let b=builder.import(&other.diagram,&mut stats,l)?;
            convolution(&mut builder,a,b,&mut stats,l)?
        };
        Self::finish(self.width,builder,root,stats,l)
    }
    /// Exactly n summands, with repetitions allowed. The zeroth
    /// power is {0}, even for an empty input. Binary powering shares
    /// one arena and work cap across all convolution steps.
    pub fn sum_power(&self,mut n:u64,l:ReachLimits)->Result<(Self,ReachStats),Gf3Error>{
        let mut stats=ReachStats::default();let mut builder=Builder::new(l.max_states);
        if n==0{
            let root=zero_point(&mut builder,self.width,&mut stats,l)?;
            return Self::finish(self.width,builder,root,stats,l);
        }
        let mut power=builder.import(&self.diagram,&mut stats,l)?;
        let mut result=None;
        while n!=0{
            tick(&mut stats,l,1)?;
            if n&1!=0{
                result=Some(match result{
                    None=>power,
                    Some(a)=>{
                        stats.symbolic_sum_steps+=1;
                        convolution(&mut builder,a,power,&mut stats,l)?
                    }
                });
            }
            n>>=1;
            if n==0{break;}
            stats.symbolic_sum_steps+=1;
            let next=convolution(&mut builder,power,power,&mut stats,l)?;
            if next==power{
                // Canonical root equality proves idempotence. Every
                // subsequent positive power of this block is itself.
                stats.symbolic_sum_fixed_points+=1;
                result=Some(match result{
                    None=>power,
                    Some(a)=>{
                        stats.symbolic_sum_steps+=1;
                        convolution(&mut builder,a,power,&mut stats,l)?
                    }
                });
                break;
            }
            power=next;
        }
        Self::finish(self.width,builder,result.ok_or(Gf3Error::Invariant)?,stats,l)
    }
}
impl TargetSpace{
    /// Sum independently compiled spaces without requiring the same
    /// internal quotient or affine basis. Pullbacks share the arena.
    pub fn minkowski_sum(&self,other:&Self,l:ReachLimits)
        ->Result<(SymbolicSet,ReachStats),Gf3Error>{
        if self.width!=other.width{return Err(Gf3Error::InvalidShape);}
        let mut stats=ReachStats::default();let mut builder=Builder::new(l.max_states);
        tick(&mut stats,l,self.width)?;
        let full=TargetCount::ONE.times_power(3,self.width)?;
        let root=if self.count==full||other.count==full{
            // Reachable target spaces always contain zero.
            TRUE
        }else{
            let (a,b)={
                let mut p=Pullback{builder:&mut builder,forms:BTreeMap::new()};
                (p.space(self,&mut stats,l)?,p.space(other,&mut stats,l)?)
            };
            convolution(&mut builder,a,b,&mut stats,l)?
        };
        SymbolicSet::finish(self.width,builder,root,stats,l)
    }
}

impl TargetSpace{
    /// For a Boolean-column image R, R+R is exactly the F3 span
    /// of its columns: every coefficient 0,1,2 is the sum of two
    /// Boolean coefficients. The saturation rows and independent
    /// projected residual rows span that same original subspace.
    /// No ambient decision diagram is required.
    pub fn additive_closure(&self,l:ReachLimits)->Result<(AffineHull,ReachStats),Gf3Error>{
        let mut stats=ReachStats::default();let mut hull=HullBuilder::new();
        for &(row,_) in &self.rows{hull.insert(row,&mut stats,l)?;}
        for component in &self.components{
            for &(_,row) in &component.basis{hull.insert(row.value,&mut stats,l)?;}
        }
        let result=hull.finish(self.width,TritVector::ZERO,&mut stats,l)?;
        Ok((result,stats))
    }
    pub fn is_additively_closed(&self,l:ReachLimits)->Result<bool,Gf3Error>{
        Ok(self.additive_closure(l)?.0.cardinality()==self.count)
    }
    /// Exact n-fold sum. For n>=2 the answer is the entire span.
    /// Prefer additive_closure when a compact linear basis suffices.
    pub fn sum_power(&self,n:u64,l:ReachLimits)->Result<(SymbolicSet,ReachStats),Gf3Error>{
        let mut stats=ReachStats::default();let mut builder=Builder::new(l.max_states);
        if n==0{
            let root=zero_point(&mut builder,self.width,&mut stats,l)?;
            return SymbolicSet::finish(self.width,builder,root,stats,l);
        }
        if n==1{return self.to_set(l);}
        // Carry preparation work into conversion, not a new budget.
        let (hull,mut stats)=self.additive_closure(l)?;
        stats.symbolic_sum_fixed_points=1;
        hull.to_set_with_stats(stats,l)
    }
}
/// Compact affine space origin + H. The rows are an independent
/// echelon basis of H, ordered by decreasing highest pivot.
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct AffineHull{
    width:usize,
    origin:TritVector,
    rows:Vec<(TritVector,usize)>,
    count:TargetCount,
}
struct HullBuilder{
    rows:[TritVector;128],
}
impl HullBuilder{
    fn new()->Self{Self{rows:[TritVector::ZERO;128]}}
    fn insert(&mut self,mut v:TritVector,stats:&mut ReachStats,l:ReachLimits)
        ->Result<(),Gf3Error>{
        stats.symbolic_hull_vectors+=1;
        tick(stats,l,1)?;
        while let Some(p)=v.pivot(){
            tick(stats,l,1)?;
            let row=self.rows[p];
            if row==TritVector::ZERO{
                self.rows[p]=v.normalized(p);break;
            }
            v=v.quotient(row,p);
        }
        Ok(())
    }
    fn finish(self,width:usize,origin:TritVector,stats:&mut ReachStats,l:ReachLimits)
        ->Result<AffineHull,Gf3Error>{
        tick(stats,l,128)?;
        let rows:Vec<_>=self.rows.into_iter().enumerate().rev()
            .filter_map(|(p,row)|(row!=TritVector::ZERO).then_some((row,p))).collect();
        stats.symbolic_hull_rank=rows.len();
        let count=TargetCount::ONE.times_power(3,rows.len())?;
        Ok(AffineHull{width,origin,rows,count})
    }
}
fn unit(p:usize)->TritVector{TritVector{ones:1u128<<p,twos:0}}
fn trit(p:usize,t:usize)->TritVector{unit(p).scaled(t as u8)}
fn mark_gap(mask:&mut u128,start:usize,end:usize)->Result<(),Gf3Error>{
    if end<start||end>128{return Err(Gf3Error::Invariant);}
    let prefix=|n:usize|if n==128{u128::MAX}else{(1u128<<n)-1};
    *mask|=prefix(end)&!prefix(start);Ok(())
}
/// Extract affine span generators from the DAG. Each live node has
/// one accepted suffix representative. Every nonempty edge supplies
/// a difference to that representative; a skipped level is free.
/// All such differences extend to differences of complete members
/// by choosing any reachable prefix. Conversely, telescoping along
/// each accepted path generates its difference to the root member.
fn hull_generators(diagram:&Diagram,width:usize,stats:&mut ReachStats,l:ReachLimits)
    ->Result<Option<(HullBuilder,TritVector)>,Gf3Error>{
    if diagram.root==FALSE{return Ok(None);}
    let mut hull=HullBuilder::new();let mut free=0u128;
    let mut representatives=vec![TritVector::ZERO;2];
    let level=|id:usize|if id<2{width}else{diagram.nodes[id-2].level};
    tick(stats,l,diagram.nodes.len())?;
    for node in &diagram.nodes{
        let mut first=None;
        for (t,&child) in node.children.iter().enumerate(){
            tick(stats,l,1)?;
            if child==FALSE{continue;}
            mark_gap(&mut free,node.level+1,level(child))?;
            let point=trit(node.level,t).add(representatives[child]);
            if let Some(base)=first{hull.insert(point.sub(base),stats,l)?;}
            else{first=Some(point);}
        }
        representatives.push(first.ok_or(Gf3Error::Invariant)?);
    }
    mark_gap(&mut free,0,level(diagram.root))?;
    for p in support_positions(free){hull.insert(unit(p),stats,l)?;}
    Ok(Some((hull,representatives[diagram.root])))
}
impl AffineHull{
    pub fn width(&self)->usize{self.width}
    pub fn origin(&self)->TritVector{self.origin}
    pub fn dimension(&self)->usize{self.rows.len()}
    pub fn cardinality(&self)->TargetCount{self.count}
    pub fn basis(&self)->impl Iterator<Item=TritVector>+'_{
        self.rows.iter().map(|&(row,_)|row)
    }
    pub fn contains(&self,target:TritVector)->Result<bool,Gf3Error>{
        if !target.valid(self.width){return Err(Gf3Error::InvalidShape);}
        let mut v=target.sub(self.origin);
        for &(row,p) in &self.rows{v=v.quotient(row,p);}
        Ok(v==TritVector::ZERO)
    }
    /// Optional conversion to the ambient diagram. The compact
    /// affine representation itself does not need such conversion.
    pub fn to_set(&self,l:ReachLimits)->Result<(SymbolicSet,ReachStats),Gf3Error>{
        self.to_set_with_stats(ReachStats::default(),l)
    }
    fn to_set_with_stats(&self,mut stats:ReachStats,l:ReachLimits)->Result<(SymbolicSet,ReachStats),Gf3Error>{
        let mut builder=Builder::new(l.max_states);
        if self.dimension()==self.width{
            return SymbolicSet::finish(self.width,builder,TRUE,stats,l);
        }
        let mut images=Vec::with_capacity(self.width);
        let mut offset=self.origin;
        for &(row,p) in &self.rows{tick(&mut stats,l,1)?;offset=offset.quotient(row,p);}
        for p in 0..self.width{
            tick(&mut stats,l,1)?;let mut v=unit(p);
            for &(row,q) in &self.rows{tick(&mut stats,l,1)?;v=v.quotient(row,q);}
            images.push(v);
        }
        let forms=transpose(&images,&mut stats,l)?;
        let mut root=TRUE;
        let mut pullback=Pullback{builder:&mut builder,forms:BTreeMap::new()};
        for p in 0..self.width{
            tick(&mut stats,l,1)?;
            let eq=pullback.predicates(forms[p],&mut stats,l)?[offset.coordinate(p) as usize];
            root=pullback.builder.combine(SetOp::Intersection,root,eq,&mut stats,l)?;
        }
        SymbolicSet::finish(self.width,builder,root,stats,l)
    }
}
impl SymbolicSet{
    /// Smallest affine space containing this set; the empty set has
    /// no affine hull in this API. No target enumeration is used.
    pub fn affine_hull(&self,l:ReachLimits)->Result<(Option<AffineHull>,ReachStats),Gf3Error>{
        let mut stats=ReachStats::default();
        let hull=match hull_generators(&self.diagram,self.width,&mut stats,l)?{
            None=>None,
            Some((h,origin))=>Some(h.finish(self.width,origin,&mut stats,l)?),
        };
        Ok((hull,stats))
    }
    /// Smallest additive subgroup containing the set. This is the
    /// exact closure under arbitrary finite sums, including the empty
    /// sum. Over F3 every additive subgroup is a linear subspace.
    /// Avoid iterated sum expansion by extracting the generators.
    pub fn additive_closure(&self,l:ReachLimits)->Result<(AffineHull,ReachStats),Gf3Error>{
        let mut stats=ReachStats::default();
        let mut hull=match hull_generators(&self.diagram,self.width,&mut stats,l)?{
            None=>HullBuilder::new(),
            Some((mut hull,origin))=>{hull.insert(origin,&mut stats,l)?;hull}
        };
        let result=hull.finish(self.width,TritVector::ZERO,&mut stats,l)?;
        Ok((result,stats))
    }
    /// S+S=S iff a nonempty finite set is an additive subgroup.
    /// Empty is also idempotent for Minkowski addition.
    pub fn is_additively_closed(&self,l:ReachLimits)->Result<bool,Gf3Error>{
        if self.is_empty(){return Ok(true);}
        Ok(self.additive_closure(l)?.0.cardinality()==self.count)
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use crate::gf3::incremental::IncrementalReach;
    fn v(n:usize)->TritVector{TritVector::from_trits(&[(n%3) as u8,(n/3) as u8]).unwrap()}
    fn set(columns:&[TritVector])->SymbolicSet{
        let mut i=IncrementalReach::new(2,ReachLimits::default()).unwrap();
        for (id,&column) in columns.iter().enumerate(){i.insert(id as u64,column).unwrap();}
        i.compile_target_space().unwrap().0.to_set(ReachLimits::default()).unwrap().0
    }
    #[test]
    fn minkowski_sum_matches_every_small_pair_of_two_column_sets(){
        let l=ReachLimits::default();
        let sets:Vec<_>=(0..9).flat_map(|a|(0..9).map(move|b|[v(a),v(b)]))
            .map(|cols|set(&cols)).collect();
        let members:Vec<Vec<_>>=sets.iter().map(|s|(0..9).map(v)
            .filter(|&t|s.contains(t).unwrap()).collect()).collect();
        for (i,a) in sets.iter().enumerate(){for (j,b) in sets.iter().enumerate(){
            let expected:BTreeSet<_>=members[i].iter().flat_map(|&x|
                members[j].iter().map(move|&y|x.add(y))).collect();
            let (actual,_)=a.minkowski_sum(b,l).unwrap();
            assert_eq!(actual.cardinality().as_u128(),Some(expected.len() as u128));
            for t in (0..9).map(v){assert_eq!(actual.contains(t).unwrap(),expected.contains(&t));}
        }}
    }
    #[test]
    fn repeated_sum_power_detects_exact_fixed_points_and_zero_power(){
        let l=ReachLimits::default();
        let a=set(&[v(1),v(3)]);
        let (full,stats)=a.sum_power(u64::MAX,l).unwrap();
        assert_eq!(full.cardinality().as_u128(),Some(9));
        assert_eq!(full.node_count(),0);
        assert!(stats.symbolic_sum_fixed_points>0);
        assert_eq!(a.sum_power(0,l).unwrap().0.cardinality().as_u128(),Some(1));
        let empty=full.complement(l).unwrap().0;
        assert!(empty.sum_power(5,l).unwrap().0.is_empty());
        assert_eq!(empty.sum_power(0,l).unwrap().0.cardinality().as_u128(),Some(1));
        let point=set(&[]).translated(v(4),l).unwrap().0;
        for n in 0..12{
            let actual=point.sum_power(n,l).unwrap().0;
            assert_eq!(actual.cardinality().as_u128(),Some(1));
            assert!(actual.contains(v(4).scaled((n%3) as u8)).unwrap());
        }
    }
    #[test]
    fn affine_hull_of_translated_line_preserves_offset_and_additive_closure(){
        let l=ReachLimits::default();
        let line=set(&[v(1),v(1)]).translated(v(3),l).unwrap().0;
        let (h,_)=line.affine_hull(l).unwrap();let h=h.unwrap();
        assert_eq!(h.dimension(),1);assert_eq!(h.cardinality().as_u128(),Some(3));
        assert!(!h.contains(TritVector::ZERO).unwrap());
        let (diagram,_)=h.to_set(l).unwrap();
        assert!(line.relation(&diagram,l).unwrap().0.equal());
        let (closure,_)=line.additive_closure(l).unwrap();
        assert_eq!(closure.dimension(),2);
        assert_eq!(closure.cardinality().as_u128(),Some(9));
        assert!(!line.is_additively_closed(l).unwrap());
        let full=closure.to_set(l).unwrap().0;
        assert!(full.is_additively_closed(l).unwrap());
        let empty=full.complement(l).unwrap().0;
        assert!(empty.affine_hull(l).unwrap().0.is_none());
        assert_eq!(empty.additive_closure(l).unwrap().0.cardinality(),TargetCount::ONE);
    }
    #[test]
    fn boolean_target_space_doubles_to_span_without_ambient_intermediate(){
        let l=ReachLimits::default();
        for a in 0..9{for b in 0..9{for c in 0..9{
            let mut i=IncrementalReach::new(2,l).unwrap();
            for (id,column) in [v(a),v(b),v(c)].into_iter().enumerate(){i.insert(id as u64,column).unwrap();}
            let (space,_)=i.compile_target_space().unwrap();
            let (hull,_)=space.additive_closure(l).unwrap();
            let (actual,_)=space.sum_power(2,l).unwrap();
            let (source,_)=space.to_set(l).unwrap();
            let (expected,_)=source.minkowski_sum(&source,l).unwrap();
            assert_eq!(hull.cardinality(),expected.cardinality());
            assert!(actual.relation(&expected,l).unwrap().0.equal());
            assert_eq!(space.is_additively_closed(l).unwrap(),source.is_additively_closed(l).unwrap());
            for n in 0..9{assert_eq!(hull.contains(v(n)).unwrap(),expected.contains(v(n)).unwrap());}
        }}}
    }
    #[test]
    fn all_small_ambient_subsets_have_exact_affine_and_additive_hulls(){
        let l=ReachLimits::default();
        for mask in 0..512u16{
            let mut stats=ReachStats::default();let mut builder=Builder::new(l.max_states);
            let mut branches=[FALSE;3];
            for x in 0..3{
                let children=std::array::from_fn(|y|usize::from(mask&(1u16<<(x+3*y))!=0));
                branches[x]=builder.intern(1,children,&mut stats,l).unwrap();
            }
            let root=builder.intern(0,branches,&mut stats,l).unwrap();
            let (set,_)=SymbolicSet::finish(2,builder,root,stats,l).unwrap();
            let members:Vec<_>=(0..9).filter(|&n|mask&(1u16<<n)!=0).map(v).collect();
            let explicit_span=|vectors:Vec<TritVector>|{
                let mut span=BTreeSet::from([TritVector::ZERO]);
                for vector in vectors{
                    let old:Vec<_>=span.iter().copied().collect();
                    for t in old{span.insert(t.add(vector));span.insert(t.sub(vector));}
                }
                span
            };
            let (linear,_)=set.additive_closure(l).unwrap();
            let expected=explicit_span(members.clone());
            assert_eq!(linear.cardinality().as_u128(),Some(expected.len() as u128));
            for n in 0..9{assert_eq!(linear.contains(v(n)).unwrap(),expected.contains(&v(n)));}
            let (affine,_)=set.affine_hull(l).unwrap();
            if let Some(&origin)=members.first(){
                let affine=affine.unwrap();
                let expected=explicit_span(members.iter().map(|&x|x.sub(origin)).collect());
                assert_eq!(affine.cardinality().as_u128(),Some(expected.len() as u128));
                for n in 0..9{assert_eq!(affine.contains(v(n)).unwrap(),expected.contains(&v(n).sub(origin)));}
            }else{assert!(affine.is_none());}
        }
    }

    #[test]
    fn full_width_closure_needs_no_decision_nodes(){
        let l=ReachLimits::default();
        let mut i=IncrementalReach::new(128,l).unwrap();
        for p in 0..128{i.insert(p as u64,unit(p)).unwrap();}
        let (cube,_)=i.compile_target_space().unwrap().0.to_set(l).unwrap();
        let (closure,stats)=cube.additive_closure(l).unwrap();
        assert_eq!(closure.dimension(),128);
        assert_eq!(stats.symbolic_nodes_built,0);
        let no_nodes=ReachLimits{max_states:0,..l};
        let full=closure.to_set(no_nodes).unwrap().0;
        assert_eq!(full.node_count(),0);
        assert_eq!(full.cardinality(),TargetCount::ONE.times_power(3,128).unwrap());
        assert_eq!(full.minkowski_sum(&cube,no_nodes).unwrap().0.cardinality(),full.cardinality());
    }
}
