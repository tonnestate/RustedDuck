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
        let (hull,mut stats)=self.translation_coset(self,l)?;
        let hull=hull.ok_or(Gf3Error::Invariant)?;
        if hull.origin()!=TritVector::ZERO{return Err(Gf3Error::Invariant);}
        stats.symbolic_stabilizer_rank=hull.dimension();
        Ok((hull,stats))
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
