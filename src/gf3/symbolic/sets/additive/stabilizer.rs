//! Exact translation transporters of reduced ternary decision diagrams.
//! E(A,B)={d : A+d=B} is empty or an affine coset of Stab(A).
//! Represent it by canonical reduced linear equations, not by points.
use super::*;

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
struct Equation{
    form:TritVector,
    rhs:u8,
}
#[derive(Clone,Default)]
struct Equations{
    // Reduced echelon form, ordered by increasing highest pivot.
    rows:Vec<Equation>,
}
fn sub(a:u8,b:u8)->u8{(a+3-b)%3}
impl Equations{
    fn insert(&mut self,mut row:Equation,stats:&mut ReachStats,l:ReachLimits)
        ->Result<bool,Gf3Error>{
        tick(stats,l,1)?;
        for old in self.rows.iter().rev(){
            tick(stats,l,1)?;
            let p=old.form.pivot().ok_or(Gf3Error::Invariant)?;
            let k=row.form.coordinate(p);
            if k!=0{
                row.form=row.form.sub(old.form.scaled(k));
                row.rhs=sub(row.rhs,(k*old.rhs)%3);
            }
        }
        let Some(p)=row.form.pivot()else{return Ok(row.rhs==0);};
        let k=row.form.coordinate(p);
        row.form=row.form.scaled(k);row.rhs=(row.rhs*k)%3;
        for old in &mut self.rows{
            tick(stats,l,1)?;
            let k=old.form.coordinate(p);
            if k!=0{
                old.form=old.form.sub(row.form.scaled(k));
                old.rhs=sub(old.rhs,(k*row.rhs)%3);
            }
        }
        let position=self.rows.partition_point(|old|old.form.pivot().unwrap()<p);
        self.rows.insert(position,row);
        stats.symbolic_transport_equations+=1;
        Ok(true)
    }
    fn intersect(&mut self,other:&Self,stats:&mut ReachStats,l:ReachLimits)
        ->Result<bool,Gf3Error>{
        for &row in &other.rows{
            if !self.insert(row,stats,l)?{return Ok(false);}
        }
        Ok(true)
    }
    fn hull(&self,width:usize,stats:&mut ReachStats,l:ReachLimits)
        ->Result<AffineHull,Gf3Error>{
        let mut origin=TritVector::ZERO;let mut pivots=0u128;
        for row in &self.rows{
            tick(stats,l,1)?;
            let p=row.form.pivot().ok_or(Gf3Error::Invariant)?;
            if p>=width{return Err(Gf3Error::Invariant);}
            pivots|=1u128<<p;
            origin=origin.add(trit(p,row.rhs as usize));
        }
        let mut hull=HullBuilder::new();
        for p in 0..width{
            if pivots&(1u128<<p)!=0{continue;}
            let mut v=unit(p);
            for row in &self.rows{
                tick(stats,l,1)?;
                let k=row.form.coordinate(p);
                if k!=0{v=v.sub(unit(row.form.pivot().unwrap()).scaled(k));}
            }
            hull.insert(v,stats,l)?;
        }
        hull.finish(width,origin,stats,l)
    }
}
/// Every nonempty finite set is a disjoint union of cosets of
/// its stabilizer, so 3^dim(H) divides its exact cardinality.
/// A count not divisible by three proves a trivial stabilizer.
fn divisible_by_three(count:TargetCount)->bool{
    // 2^64 is congruent to one modulo three.
    count.0.iter().fold(0u64,|r,&v|(r+v%3)%3)==0
}
type Answer=Option<Arc<Equations>>;
struct Transport<'a>{
    a:&'a Diagram,
    b:&'a Diagram,
    memo:BTreeMap<(usize,usize),Answer>,
    retained_rows:usize,
    unrestricted:Arc<Equations>,
}
const MEMO_ROW_CAP:usize=65_536;
impl Transport<'_>{
    fn solve(&mut self,a:usize,b:usize,stats:&mut ReachStats,l:ReachLimits)
        ->Result<Answer,Gf3Error>{
        tick(stats,l,1)?;
        if a<2||b<2{
            // A nonterminal reduced node denotes neither the empty
            // nor the full suffix set; translations preserve both.
            return Ok((a==b).then(||Arc::clone(&self.unrestricted)));
        }
        let key=(a,b);
        if let Some(answer)=self.memo.get(&key){
            stats.symbolic_transport_memo_hits+=1;return Ok(answer.clone());
        }
        stats.symbolic_transport_pairs+=1;
        let x=self.a.nodes[a-2];let y=self.b.nodes[b-2];
        // Coordinate dependence is preserved by translations.
        if x.level!=y.level{return Ok(None);}
        let mut fibers:[Option<Equations>;3]=std::array::from_fn(|_|None);
        for shift in 0..3{
            let mut equations=Equations::default();let mut feasible=true;
            for t in 0..3{
                let Some(child)=self.solve(x.children[t],y.children[(t+shift)%3],stats,l)?
                    else{feasible=false;break;};
                if !equations.intersect(&child,stats,l)?{feasible=false;break;}
            }
            if feasible{fibers[shift]=Some(equations);}
        }
        let count=fibers.iter().filter(|f|f.is_some()).count();
        let answer=match count{
            0=>None,
            1=>{
                let t=fibers.iter().position(Option::is_some).unwrap();
                let mut eq=fibers[t].take().unwrap();
                if !eq.insert(Equation{form:unit(x.level),rhs:t as u8},stats,l)?{
                    return Err(Gf3Error::Invariant);
                }
                Some(Arc::new(eq))
            }
            3=>{
                // All fibers are cosets of the same suffix
                // stabilizer (intersection of the child stabilizers).
                // Their canonical homogeneous equations must agree.
                // RHS depends affinely on the first shift coordinate.
                let a=fibers[0].take().unwrap();
                let b=fibers[1].take().unwrap();
                let c=fibers[2].take().unwrap();
                if a.rows.len()!=b.rows.len()||a.rows.len()!=c.rows.len(){
                    return Err(Gf3Error::Invariant);
                }
                let mut rows=Vec::with_capacity(a.rows.len());
                for ((a,b),c) in a.rows.into_iter().zip(b.rows).zip(c.rows){
                    tick(stats,l,1)?;
                    if a.form!=b.form||a.form!=c.form{return Err(Gf3Error::Invariant);}
                    let slope=sub(b.rhs,a.rhs);
                    if c.rhs!=(a.rhs+2*slope)%3{return Err(Gf3Error::Invariant);}
                    // L(d_suffix)=a+slope*d_p. All old pivots
                    // are above p, so this is still canonical RREF.
                    if a.form.coordinate(x.level)!=0{return Err(Gf3Error::Invariant);}
                    rows.push(Equation{form:a.form.sub(unit(x.level).scaled(slope)),rhs:a.rhs});
                }
                Some(Arc::new(Equations{rows}))
            }
            // Projection of a nonempty affine coset onto a single
            // F3 coordinate has cardinality one or three, never two.
            _=>return Err(Gf3Error::Invariant),
        };
        let rows=answer.as_ref().map_or(0,|eq|eq.rows.len());
        if self.memo.len()<l.max_states&&rows<=MEMO_ROW_CAP.saturating_sub(self.retained_rows){
            self.retained_rows+=rows;
            self.memo.insert(key,answer.clone());
        }
        Ok(answer)
    }
}
fn transporter(a:&Diagram,b:&Diagram,width:usize,stats:&mut ReachStats,l:ReachLimits)
    ->Result<Option<AffineHull>,Gf3Error>{
    let mut solver=Transport{a,b,memo:BTreeMap::new(),retained_rows:0,
        unrestricted:Arc::new(Equations::default())};
    let answer=solver.solve(a.root,b.root,stats,l)?;
    match answer{None=>Ok(None),Some(eq)=>Ok(Some(eq.hull(width,stats,l)?))}
}
impl SymbolicSet{
    /// All d satisfying self+d=other, represented as one exact
    /// affine coset, or None when no translation exists. Empty sets
    /// transport to each other under every ambient translation.
    pub fn translation_coset(&self,other:&Self,l:ReachLimits)
        ->Result<(Option<AffineHull>,ReachStats),Gf3Error>{
        if self.width!=other.width{return Err(Gf3Error::InvalidShape);}
        let mut stats=ReachStats::default();
        if self.count!=other.count{return Ok((None,stats));}
        let result=transporter(&self.diagram,&other.diagram,self.width,&mut stats,l)?;
        Ok((result,stats))
    }
    /// Exact full stabilizer, not just a set of tested directions.
    /// No new decision diagram or ambient enumeration is required.
    pub fn translation_stabilizer(&self,l:ReachLimits)->Result<(AffineHull,ReachStats),Gf3Error>{
        if !divisible_by_three(self.count){
            let mut stats=ReachStats::default();
            stats.symbolic_stabilizer_count_shortcuts=1;
            return Ok((HullBuilder::new().finish(self.width,TritVector::ZERO,&mut stats,l)?,stats));
        }
        let (hull,mut stats)=self.translation_coset(self,l)?;
        let hull=hull.ok_or(Gf3Error::Invariant)?;
        if hull.origin()!=TritVector::ZERO{return Err(Gf3Error::Invariant);}
        stats.symbolic_stabilizer_rank=hull.dimension();
        Ok((hull,stats))
    }
}
/// A compact quotient by the complete translation stabilizer.
/// Representatives live in the zero-pivot section of its echelon
/// basis; all omitted directions are unrestricted within each coset.
pub struct TranslationQuotient{
    directions:AffineHull,
    representatives:SymbolicSet,
    slots:Vec<usize>,
    original_count:TargetCount,
}
impl TranslationQuotient{
    pub fn stabilizer(&self)->&AffineHull{&self.directions}
    pub fn representatives(&self)->&SymbolicSet{&self.representatives}
    pub fn quotient_width(&self)->usize{self.slots.len()}
    pub fn cardinality(&self)->TargetCount{self.original_count}
    pub fn project(&self,mut target:TritVector)->Result<TritVector,Gf3Error>{
        if !target.valid(self.directions.width){return Err(Gf3Error::InvalidShape);}
        for &(row,p) in &self.directions.rows{target=target.quotient(row,p);}
        Ok(dense(target,&self.slots))
    }
    /// Embed reduced coordinates as the canonical zero-pivot
    /// representative. This does not imply membership in the set.
    pub fn representative(&self,target:TritVector)->Result<TritVector,Gf3Error>{
        if !target.valid(self.slots.len()){return Err(Gf3Error::InvalidShape);}
        let mut result=TritVector::ZERO;
        for (i,&p) in self.slots.iter().enumerate(){
            result=result.add(trit(p,target.coordinate(i) as usize));
        }
        Ok(result)
    }
    pub fn contains(&self,target:TritVector)->Result<bool,Gf3Error>{
        self.representatives.contains(self.project(target)?)
    }
}
/// Restrict pivot coordinates to zero and densely renumber the
/// remaining coordinates. Only reachable cofactor nodes are visited.
fn section(diagram:&Diagram,id:usize,levels:&[Option<usize>;128],
    builder:&mut Builder,memo:&mut BTreeMap<usize,usize>,
    stats:&mut ReachStats,l:ReachLimits)->Result<usize,Gf3Error>{
    tick(stats,l,1)?;
    if id<2{return Ok(id);}
    if let Some(&root)=memo.get(&id){return Ok(root);}
    let node=diagram.nodes[id-2];
    let root=if let Some(level)=levels[node.level]{
        let mut children=[FALSE;3];
        for t in 0..3{
            children[t]=section(diagram,node.children[t],levels,builder,memo,stats,l)?;
        }
        builder.intern(level,children,stats,l)?
    }else{
        section(diagram,node.children[0],levels,builder,memo,stats,l)?
    };
    if memo.len()<l.max_states{memo.insert(id,root);}
    Ok(root)
}
impl SymbolicSet{
    /// Exact quotient by the entire stabilizer, not merely by
    /// known saturated coordinate directions. Uses one work budget
    /// for the transporter calculation and cofactor construction.
    pub fn translation_quotient(&self,l:ReachLimits)
        ->Result<(TranslationQuotient,ReachStats),Gf3Error>{
        let (directions,mut stats)=self.translation_stabilizer(l)?;
        let pivots=directions.rows.iter().fold(0u128,|m,&(_,p)|m|(1u128<<p));
        let slots:Vec<_>=(0..self.width).filter(|&p|pivots&(1u128<<p)==0).collect();
        let mut levels=[None;128];
        for (i,&p) in slots.iter().enumerate(){levels[p]=Some(i);}
        let mut builder=Builder::new(l.max_states);
        let root=section(&self.diagram,self.diagram.root,&levels,&mut builder,
            &mut BTreeMap::new(),&mut stats,l)?;
        stats.symbolic_quotient_dimensions=slots.len();
        let (representatives,stats)=SymbolicSet::finish(slots.len(),builder,root,stats,l)?;
        if representatives.count.mul(directions.count)?!=self.count{
            return Err(Gf3Error::Invariant);
        }
        Ok((TranslationQuotient{directions,representatives,slots,original_count:self.count},stats))
    }
}

/// Invert the residual echelon coefficient matrix. Rows are indexed
/// in independent column coordinates, and their coefficients carry
/// the corresponding original projected vectors. This map permits
/// lifting local stabilizers without an ambient decision diagram.
fn inverse_basis(component:&SymbolicComponent,stats:&mut ReachStats,l:ReachLimits)
    ->Result<[Option<BasisRow>;128],Gf3Error>{
    let mut inverse=[None;128];
    for &(_,row) in &component.basis{
        tick(stats,l,1)?;
        let (residual,lifted)=decompose(row.coeff,&inverse,stats,l)?;
        let p=residual.pivot().ok_or(Gf3Error::Invariant)?;
        let k=residual.coordinate(p);
        inverse[p]=Some(BasisRow{value:residual.scaled(k),
            coeff:row.value.sub(lifted).scaled(k)});
    }
    Ok(inverse)
}
impl TargetSpace{
    /// Direct-product stabilizer of the compiled reachable set.
    /// Saturated directions are already known. Independent Boolean
    /// factors have trivial stabilizers; full ternary factors admit
    /// all directions; dependent diagrams use the exact transporter.
    /// Lift each local generator through its actual residual basis.
    /// This path never constructs the ambient decision diagram.
    pub fn translation_stabilizer(&self,l:ReachLimits)->Result<(AffineHull,ReachStats),Gf3Error>{
        let mut stats=ReachStats::default();let mut hull=HullBuilder::new();
        if !divisible_by_three(self.count){
            stats.symbolic_stabilizer_count_shortcuts=1;
            return Ok((hull.finish(self.width,TritVector::ZERO,&mut stats,l)?,stats));
        }
        for &(row,_) in &self.rows{hull.insert(row,&mut stats,l)?;}
        for component in &self.components{
            let rank=component.basis.len();
            let mask=if rank==128{u128::MAX}else{(1u128<<rank)-1};
            let mut used=0u128;let mut full=0usize;let mut generators=Vec::new();
            for factor in &component.factors{
                tick(&mut stats,l,1)?;
                match factor{
                    Factor::Boolean(bits)=>{
                        if used&bits!=0||bits&!mask!=0{return Err(Gf3Error::Invariant);}
                        used|=bits;
                    }
                    Factor::Full(n)=>{full+=*n;}
                    Factor::Diagram{slots,diagram,count}=>{
                        let bits=slots.iter().fold(0u128,|m,&p|m|(1u128<<p));
                        if used&bits!=0||bits&!mask!=0{return Err(Gf3Error::Invariant);}
                        used|=bits;
                        if !divisible_by_three(*count){
                            stats.symbolic_stabilizer_count_shortcuts+=1;continue;
                        }
                        let local=transporter(diagram,diagram,slots.len(),&mut stats,l)?
                            .ok_or(Gf3Error::Invariant)?;
                        if local.origin()!=TritVector::ZERO{return Err(Gf3Error::Invariant);}
                        for vector in local.basis(){
                            tick(&mut stats,l,slots.len())?;
                            let mut lifted=TritVector::ZERO;
                            for (i,&p) in slots.iter().enumerate(){
                                lifted=lifted.add(trit(p,vector.coordinate(i) as usize));
                            }
                            generators.push(lifted);
                        }
                    }
                }
            }
            // Full factors store only dimension. Their coordinate
            // union is exactly the complement of the other factors.
            if (mask&!used).count_ones() as usize!=full{return Err(Gf3Error::Invariant);}
            for p in support_positions(mask&!used){generators.push(unit(p));}
            if generators.is_empty(){continue;}
            let inverse=inverse_basis(component,&mut stats,l)?;
            for generator in generators{
                let (residual,lifted)=decompose(generator,&inverse,&mut stats,l)?;
                if residual!=TritVector::ZERO{return Err(Gf3Error::Invariant);}
                hull.insert(lifted,&mut stats,l)?;
            }
        }
        let result=hull.finish(self.width,TritVector::ZERO,&mut stats,l)?;
        stats.symbolic_stabilizer_rank=result.dimension();
        Ok((result,stats))
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn v(n:usize)->TritVector{TritVector::from_trits(&[(n%3) as u8,(n/3) as u8]).unwrap()}
    fn set(mask:u16)->SymbolicSet{
        let l=ReachLimits::default();let mut stats=ReachStats::default();
        let mut builder=Builder::new(l.max_states);let mut branches=[FALSE;3];
        for x in 0..3{
            let children=std::array::from_fn(|y|usize::from(mask&(1u16<<(x+3*y))!=0));
            branches[x]=builder.intern(1,children,&mut stats,l).unwrap();
        }
        let root=builder.intern(0,branches,&mut stats,l).unwrap();
        SymbolicSet::finish(2,builder,root,stats,l).unwrap().0
    }
    #[test]
    fn all_small_subsets_have_exact_full_translation_stabilizers(){
        let l=ReachLimits::default();
        for mask in 0..512u16{
            let a=set(mask);
            let (h,stats)=a.translation_stabilizer(l).unwrap();
            assert_eq!(stats.symbolic_nodes_built,0);
            let mut count=0u128;
            for d in 0..9{
                let expected=(0..9).all(|n|a.contains(v(n)).unwrap()==a.contains(v(n).add(v(d))).unwrap());
                assert_eq!(h.contains(v(d)).unwrap(),expected);
                count+=u128::from(expected);
            }
            assert_eq!(h.cardinality().as_u128(),Some(count));
        }
    }
    #[test]
    fn every_equal_size_pair_of_small_subsets_has_exact_transporter_coset(){
        let l=ReachLimits::default();let sets:Vec<_>=(0..512u16).map(set).collect();
        for (i,a) in sets.iter().enumerate(){for (j,b) in sets.iter().enumerate(){
            if i.count_ones()!=j.count_ones(){continue;}
            let (coset,_)=a.translation_coset(b,l).unwrap();
            let mut count=0u128;
            for d in 0..9{
                let expected=(0..9).all(|n|a.contains(v(n)).unwrap()==b.contains(v(n).add(v(d))).unwrap());
                assert_eq!(coset.as_ref().map_or(false,|h|h.contains(v(d)).unwrap()),expected);
                count+=u128::from(expected);
            }
            assert_eq!(coset.as_ref().map_or(Some(0),|h|h.cardinality().as_u128()),Some(count));
        }}
    }
    #[test]
    fn complete_quotient_preserves_membership_and_exact_coset_counts(){
        let l=ReachLimits::default();
        for mask in 0..512u16{
            let set=set(mask);let (q,_)=set.translation_quotient(l).unwrap();
            assert_eq!(q.cardinality(),set.cardinality());
            assert_eq!(q.quotient_width()+q.stabilizer().dimension(),2);
            assert_eq!(q.representatives().cardinality().mul(q.stabilizer().cardinality()).unwrap(),set.cardinality());
            for n in 0..9{
                let t=v(n);let p=q.project(t).unwrap();
                let representative=q.representative(p).unwrap();
                assert_eq!(q.project(representative).unwrap(),p);
                assert!(q.stabilizer().contains(t.sub(representative)).unwrap());
                assert_eq!(q.contains(t).unwrap(),set.contains(t).unwrap());
            }
        }
    }
    #[test]
    fn factorized_stabilizer_matches_ambient_for_all_small_column_images(){
        use crate::gf3::incremental::IncrementalReach;
        let l=ReachLimits::default();
        for a in 0..9{for b in 0..9{for c in 0..9{
            let mut index=IncrementalReach::new(2,l).unwrap();
            for (id,column) in [v(a),v(b),v(c)].into_iter().enumerate(){
                index.insert(id as u64,column).unwrap();
            }
            let (space,_)=index.compile_target_space().unwrap();
            let (direct,stats)=space.translation_stabilizer(l).unwrap();
            assert_eq!(stats.symbolic_nodes_built,0);
            let (ambient,_)=space.to_set(l).unwrap();
            let (expected,_)=ambient.translation_stabilizer(l).unwrap();
            assert_eq!(direct.cardinality(),expected.cardinality());
            for n in 0..9{assert_eq!(direct.contains(v(n)).unwrap(),expected.contains(v(n)).unwrap());}
        }}}
    }
    #[test]
    fn factorized_stabilizer_lifts_full_dependent_factors_and_oblique_saturation(){
        use crate::gf3::incremental::IncrementalReach;
        let l=ReachLimits::default();let mut index=IncrementalReach::new(4,l).unwrap();
        // Four distinct projective lines in a rank-two space fill it
        // without an initial collinear pair. Another pair saturates
        // the oblique line e2+e3.
        let a=unit(0);let b=unit(1);let c=unit(2).add(unit(3));
        for (id,column) in [a,b,a.add(b),a.sub(b),c,c].into_iter().enumerate(){
            index.insert(id as u64,column).unwrap();
        }
        let (space,_)=index.compile_target_space().unwrap();
        let (h,stats)=space.translation_stabilizer(l).unwrap();
        assert_eq!(stats.symbolic_nodes_built,0);
        assert_eq!(h.dimension(),3);assert_eq!(h.cardinality().as_u128(),Some(27));
        assert!(h.contains(c).unwrap());assert!(!h.contains(unit(2)).unwrap());
        assert_eq!(space.cardinality(),h.cardinality());
    }
    #[test]
    fn implicit_full_width_stabilizers_and_empty_quotients_need_no_nodes(){
        let l=ReachLimits{max_states:0,..ReachLimits::default()};
        let mut stats=ReachStats::default();
        let (full,_)=SymbolicSet::finish(128,Builder::new(0),TRUE,std::mem::take(&mut stats),l).unwrap();
        let (q,stats)=full.translation_quotient(l).unwrap();
        assert_eq!(q.stabilizer().dimension(),128);assert_eq!(q.quotient_width(),0);
        assert_eq!(stats.symbolic_nodes_built,0);
        assert_eq!(q.representatives().cardinality(),TargetCount::ONE);
        let (empty,_)=full.complement(l).unwrap();
        let (q,_)=empty.translation_quotient(l).unwrap();
        assert_eq!(q.quotient_width(),0);assert!(q.representatives().is_empty());
        assert!(!q.contains(TritVector::ZERO).unwrap());
    }

    #[test]
    fn exact_cardinality_proves_trivial_stabilizer_without_traversal(){
        let l=ReachLimits::default();
        let a=set((1<<0)|(1<<1)|(1<<3)|(1<<4));
        let (h,stats)=a.translation_stabilizer(l).unwrap();
        assert_eq!(h.dimension(),0);
        assert_eq!(stats.symbolic_stabilizer_count_shortcuts,1);
        assert_eq!(stats.symbolic_transport_pairs,0);
        assert!(!divisible_by_three(TargetCount::ONE.times_power(2,128).unwrap()));
        assert!(divisible_by_three(TargetCount::ONE.times_power(3,128).unwrap()));
    }
    #[test]
    fn nonaffine_periodic_set_reduces_to_two_cosets(){
        let l=ReachLimits::default();
        // Two parallel diagonal lines in F3^2, not an affine space.
        let a=set((1<<0)|(1<<4)|(1<<8)|(1<<1)|(1<<5)|(1<<6));
        let (q,_)=a.translation_quotient(l).unwrap();
        assert_eq!(q.stabilizer().dimension(),1);
        assert_eq!(q.quotient_width(),1);
        assert_eq!(q.representatives().cardinality().as_u128(),Some(2));
        let (remaining,_)=q.representatives().translation_stabilizer(l).unwrap();
        assert_eq!(remaining.dimension(),0);
        for n in 0..9{assert_eq!(q.contains(v(n)).unwrap(),a.contains(v(n)).unwrap());}
    }
    #[test]
    fn sixty_four_oblique_periods_reduce_a_full_width_diagram(){
        let l=ReachLimits::default();let mut stats=ReachStats::default();
        let mut builder=Builder::new(l.max_states);let mut root=TRUE;
        for p in (0..128).step_by(2).rev(){
            let mut children=[FALSE;3];
            for t in 0..3{
                let mut next=[FALSE;3];next[t]=root;
                children[t]=builder.intern(p+1,next,&mut stats,l).unwrap();
            }
            root=builder.intern(p,children,&mut stats,l).unwrap();
        }
        let (set,_)=SymbolicSet::finish(128,builder,root,stats,l).unwrap();
        let (q,_)=set.translation_quotient(l).unwrap();
        assert_eq!(q.stabilizer().dimension(),64);
        assert_eq!(q.quotient_width(),64);
        assert_eq!(set.cardinality(),TargetCount::ONE.times_power(3,64).unwrap());
        assert_eq!(q.representatives().cardinality(),TargetCount::ONE);
        assert!(q.contains(TritVector{ones:u128::MAX,twos:0}).unwrap());
        assert!(!q.contains(unit(127)).unwrap());
        for p in (0..128).step_by(2){
            assert!(q.stabilizer().contains(unit(p).add(unit(p+1))).unwrap());
        }
    }

    #[test]
    fn oblique_translation_direction_is_not_a_free_coordinate(){
        let l=ReachLimits::default();
        let a=set((1<<0)|(1<<4)|(1<<8));
        let (h,_)=a.translation_stabilizer(l).unwrap();
        assert_eq!(h.dimension(),1);
        assert!(h.contains(v(4)).unwrap());
        assert!(!h.contains(v(1)).unwrap());assert!(!h.contains(v(3)).unwrap());
        let b=a.translated(v(1),l).unwrap().0;
        let (coset,_)=a.translation_coset(&b,l).unwrap();
        let coset=coset.unwrap();
        assert!(coset.contains(v(1)).unwrap());
        assert!(!coset.contains(TritVector::ZERO).unwrap());
        assert_eq!(coset.dimension(),1);
    }
}
