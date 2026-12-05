//! Basis-independent canonicalization of bounded small-rank systems.
//! Include ALL Boolean columns, not just the current free columns.
//! Enumerate ordered independent projective frames and their signs;
//! identical projective copies need only one representative per line.
//! A completed orbit gives an exact key under GL(r,3), column
//! permutations and Boolean complements. No partial key is admitted.
use super::*;

const MAX_RANK:usize=4;
const MAX_FRAMES:usize=720;
const MAX_WORK:usize=200_000;

#[derive(Clone,Copy)]
struct Member{
    index:usize,
    negated:bool,
}
struct LineClass{
    vector:TritVector,
    members:Vec<Member>,
}

/// Dense-coordinate elimination on an independent ordered frame.
/// Each echelon row carries its coordinates in the selected original
/// frame. The same transform is applied to every column and target.
struct Frame{
    rows:[Option<BasisRow>;MAX_RANK],
}
impl Frame{
    fn decompose(&self,mut value:TritVector)->(TritVector,TritVector){
        let mut coeff=TritVector::ZERO;
        while let Some(p)=value.pivot(){
            let Some(row)=self.rows[p]else{break;};
            let k=value.coordinate(p);
            value=value.quotient(row.value,p);
            coeff=coeff.add(row.coeff.scaled(k));
        }
        (value,coeff)
    }
    fn new(lines:&[LineClass],order:&[usize])->Option<Self>{
        let mut frame=Self{rows:[None;MAX_RANK]};
        for (i,&j) in order.iter().enumerate(){
            let (v,coeff)=frame.decompose(lines[j].vector);
            let p=v.pivot()?;
            let k=v.coordinate(p);
            let unit=TritVector{ones:1u128<<i,twos:0};
            frame.rows[p]=Some(BasisRow{value:v.scaled(k),
                coeff:unit.sub(coeff).scaled(k)});
        }
        Some(frame)
    }
    fn coordinates(&self,v:TritVector)->Result<TritVector,Gf3Error>{
        let (residual,coeff)=self.decompose(v);
        if residual!=TritVector::ZERO{return Err(Gf3Error::Invariant);}
        Ok(coeff)
    }
}
fn projective(v:TritVector)->(TritVector,bool){
    let neg=v.neg();
    if neg<v{(neg,true)}else{(v,false)}
}
fn insert(groups:&mut BTreeMap<TritVector,Vec<Member>>,index:usize,value:TritVector){
    let (vector,negated)=projective(value);
    groups.entry(vector).or_default().push(Member{index,negated});
}
struct Search<'a>{
    lines:&'a [LineClass],
    zero:&'a [Member],
    centered:TritVector,
    rank:usize,
    order:Vec<usize>,
    used:Vec<bool>,
    best:Option<NormalForm>,
    frames:usize,
}
impl Search<'_>{
    fn visit(&mut self)->Result<(),Gf3Error>{
        if self.order.len()==self.rank{return self.evaluate();}
        for j in 0..self.lines.len(){
            if self.used[j]{continue;}
            self.used[j]=true;self.order.push(j);
            self.visit()?;
            self.order.pop();self.used[j]=false;
        }
        Ok(())
    }
    fn evaluate(&mut self)->Result<(),Gf3Error>{
        let Some(frame)=Frame::new(self.lines,&self.order)else{return Ok(());};
        let centered=frame.coordinates(self.centered)?;
        let coords:Vec<_>=self.lines.iter().map(|line|frame.coordinates(line.vector))
            .collect::<Result<_,_>>()?;
        let mask=(1u128<<self.rank)-1;
        // A nonzero target coordinate has a unique sign making it one.
        // Zero coordinates need both signs. With zero target, negating
        // the complete frame gives identical oriented columns; fix the
        // first sign as a gauge. These are orbit-invariant restrictions.
        let mut free_signs=mask&!support(centered);
        if centered==TritVector::ZERO{free_signs&=!1;}
        let mut subset=free_signs;
        loop{
            let signs=centered.twos|subset;
            self.evaluate_signs(&coords,centered,signs);
            if subset==0{break;}
            subset=(subset-1)&free_signs;
        }
        Ok(())
    }
    fn evaluate_signs(&mut self,coords:&[TritVector],centered:TritVector,signs:u128){
        self.frames+=1;
        let mut indices=Vec::new();let mut flips=Vec::new();
        // One distinct variable on each selected line is the pivot.
        // Any other member of that line is interchangeable after its
        // own complement bit is taken into account.
        for (p,&j) in self.order.iter().enumerate(){
            let member=self.lines[j].members[0];
            indices.push(member.index);
            flips.push(member.negated^(signs&(1u128<<p)!=0));
        }
        let mut free=Vec::new();
        for (j,line) in self.lines.iter().enumerate(){
            let (v,flip)=projective(flip_rows(coords[j],signs));
            let skip=usize::from(self.used[j]);
            for member in &line.members[skip..]{
                free.push((v,member.index,member.negated^flip));
            }
        }
        for member in self.zero{free.push((TritVector::ZERO,member.index,false));}
        free.sort_unstable();
        let key=NormalKey{rank:self.rank,centered:flip_rows(centered,signs),
            columns:free.iter().map(|&(v,_,_)|v).collect()};
        if self.best.as_ref().map_or(true,|old|key<old.key){
            indices.extend(free.iter().map(|&(_,i,_)|i));
            flips.extend(free.iter().map(|&(_,_,flip)|flip));
            self.best=Some(NormalForm{key,indices,flips});
        }
    }
}

/// A complete projective frame orbit is attempted only when the
/// conservative number of ordered signed frames and charged work fit.
/// The original basis is always among the candidates.
pub(super) fn basis_form(system:&AffineSystem,stats:&mut ReachStats,l:ReachLimits)
    ->Result<Option<NormalForm>,Gf3Error>{
    let rank=system.pivot_columns.len();
    if rank==0||rank>MAX_RANK{return Ok(None);}
    let n=rank.saturating_add(system.free_columns.len());
    let allowance=MAX_WORK.min(l.max_work.saturating_sub(stats.work)/8);
    let lg=usize::BITS as usize-n.max(1).leading_zeros() as usize;
    let setup=n.saturating_mul(rank.saturating_add(lg).saturating_add(8));
    if setup>allowance{return Ok(None);}
    tick(stats,l,setup)?;
    let slots:Vec<_>=system.pivot_columns.iter().map(|&(p,_)|p).collect();
    let mask=slots.iter().fold(0u128,|m,&p|m|(1u128<<p));
    let centered=remap(center(system,mask),&slots);
    let mut groups=BTreeMap::new();
    for (p,&(_,index)) in system.pivot_columns.iter().enumerate(){
        insert(&mut groups,index,TritVector{ones:1u128<<p,twos:0});
    }
    for &(index,value) in &system.free_columns{
        insert(&mut groups,index,remap(value,&slots));
    }
    let zero=groups.remove(&TritVector::ZERO).unwrap_or_default();
    let mut lines=Vec::new();
    for (vector,mut members) in groups{
        members.sort_unstable_by_key(|m|m.index);
        lines.push(LineClass{vector,members});
    }
    if lines.len()<rank{return Err(Gf3Error::Invariant);}
    let mut bound=1usize<<rank;
    for i in 0..rank{
        bound=bound.saturating_mul(lines.len()-i);
        if bound>MAX_FRAMES{return Ok(None);}
    }
    // Per-frame charge includes dependent frame attempts, coordinate
    // transformations and sorting all original variable occurrences.
    // These are conservative logical work units, not measured CPU time.
    let per=rank.saturating_mul(rank).saturating_add(1)
        .saturating_mul(lines.len().saturating_add(rank).saturating_add(1))
        .saturating_add(n.saturating_mul(lg.saturating_add(8)));
    let work=per.saturating_mul(bound);
    if work>allowance.saturating_sub(setup){return Ok(None);}
    tick(stats,l,work)?;
    let mut search=Search{lines:&lines,zero:&zero,centered,rank,
        order:Vec::with_capacity(rank),used:vec![false;lines.len()],best:None,frames:0};
    search.visit()?;
    let Some(form)=search.best else{return Err(Gf3Error::Invariant);};
    stats.normal_basis_forms+=1;
    stats.normal_basis_frames+=search.frames;
    stats.normal_basis_projective_copies+=n-zero.len()-lines.len();
    stats.normal_complemented_variables+=form.flips.iter().filter(|&&b|b).count();
    Ok(Some(form))
}

#[cfg(test)]
mod tests{
    use super::*;
    fn v(a:u8,b:u8)->TritVector{TritVector::from_trits(&[a,b]).unwrap()}
    fn form(columns:&[(usize,TritVector)],target:TritVector)->AffineSystem{
        AffineSystem{pivot_columns:vec![(0,0),(1,1)],free_columns:columns.to_vec(),target}
    }
    #[test]
    fn changing_the_selected_basis_preserves_full_normal_key(){
        // A=[e0,e1,e0+e1,e0-e1]. Change basis to (e0+e1,e1).
        // Coordinates in that basis are (a,b-a), and the pivot
        // variable indices change. Both targets encode the same sum.
        let a=form(&[(2,v(1,1)),(3,v(1,2))],v(2,2));
        let b=AffineSystem{pivot_columns:vec![(0,2),(1,1)],
            free_columns:vec![(0,v(1,2)),(3,v(1,1))],target:v(2,0)};
        let mut stats=ReachStats::default();let l=ReachLimits::default();
        assert_eq!(basis_form(&a,&mut stats,l).unwrap().unwrap().key,
            basis_form(&b,&mut stats,l).unwrap().unwrap().key);
        let mut cache=NormalCache::default();let mut selected=vec![false;4];
        assert!(cache.solve(&a,&mut selected,&mut stats,l,0).unwrap());
        assert!(verify_local(&a,&selected));
        assert!(cache.solve(&b,&mut selected,&mut stats,l,0).unwrap());
        assert!(verify_local(&b,&selected));
        assert_eq!(stats.normal_cache_hits,1);
    }
    #[test]
    fn same_centered_rank_and_column_counts_do_not_imply_equivalence(){
        let a=form(&[(2,v(1,1)),(3,v(1,1))],v(2,2));
        let b=form(&[(2,v(1,1)),(3,v(1,2))],v(2,2));
        let mut stats=ReachStats::default();let l=ReachLimits::default();
        assert_ne!(basis_form(&a,&mut stats,l).unwrap().unwrap().key,
            basis_form(&b,&mut stats,l).unwrap().unwrap().key);
    }
    #[test]
    fn every_basis_change_in_small_ternary_systems_preserves_key(){
        let l=ReachLimits::default();
        let values:Vec<_>=(0..9).map(|i|v(i%3,i/3)).collect();
        for &c in &values{for &d in &values{for &target in &values{
            let a=form(&[(2,c),(3,d)],target);
            let mut stats=ReachStats::default();
            let canonical=basis_form(&a,&mut stats,l).unwrap().unwrap();
            let all=[v(1,0),v(0,1),c,d];
            for i in 0..4{for j in 0..4{
                if i==j{continue;}
                let lines=[LineClass{vector:all[i],members:vec![]},
                    LineClass{vector:all[j],members:vec![]}];
                let Some(frame)=Frame::new(&lines,&[0,1])else{continue;};
                let b=AffineSystem{pivot_columns:vec![(0,i),(1,j)],
                    free_columns:all.iter().copied().enumerate().filter(|&(k,_)|k!=i&&k!=j)
                        .map(|(k,x)|(k,frame.coordinates(x).unwrap())).collect(),
                    target:frame.coordinates(target).unwrap()};
                let changed=basis_form(&b,&mut stats,l).unwrap().unwrap();
                assert_eq!(canonical.key,changed.key);
                for bits in 0..16usize{
                    let selected:Vec<_>=(0..4).map(|k|bits&(1<<k)!=0).collect();
                    let canonical_bits:Vec<_>=changed.indices.iter().zip(&changed.flips)
                        .map(|(&k,&flip)|selected[k]^flip).collect();
                    assert_eq!(verify_local(&a,&selected),verify_local(&b,&selected));
                    assert_eq!(verify_local(&b,&selected),verify_normal(&changed.key,&canonical_bits));
                }
            }}
        }}}
    }
    #[test]
    fn repeated_projective_lines_preserve_every_occurrence_and_complement(){
        let mut a=form(&[(2,v(1,1)),(3,v(2,2)),(4,v(0,0))],v(2,2));
        let mut stats=ReachStats::default();let l=ReachLimits::default();
        let first=basis_form(&a,&mut stats,l).unwrap().unwrap();
        a.target=a.target.sub(a.free_columns[1].1);
        a.free_columns[1].1=a.free_columns[1].1.neg();
        let second=basis_form(&a,&mut stats,l).unwrap().unwrap();
        assert_eq!(first.key,second.key);
        assert_eq!(second.indices.len(),5);
        assert!(stats.normal_basis_projective_copies>=2);
        for bits in 0..32usize{
            let selected:Vec<_>=(0..5).map(|i|bits&(1<<i)!=0).collect();
            let normalized:Vec<_>=second.indices.iter().zip(&second.flips)
                .map(|(&i,&flip)|selected[i]^flip).collect();
            assert_eq!(verify_local(&a,&selected),verify_normal(&second.key,&normalized));
        }
    }
}
