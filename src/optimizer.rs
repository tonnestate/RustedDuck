//! Bound logical optimizer for COUNT(*) over inner equality-join graphs.
//! No SQL parser, outer-join rewriting, or cost-optimality claim.
use crate::{Factor,Key,Var};
use crate::predicate::{Atom,Column,FilterProgram,Predicate};
use crate::query::{encode_i64,QueryError,Table};
use std::collections::{BTreeMap,BTreeSet,HashMap};
use std::sync::Arc;

// Query-local exact maps from native column IDs to a shared key space.
// Filters are always evaluated in the original coordinate space.
pub(crate) type KeyRecodes=BTreeMap<ColumnRef,Arc<[i64]>>;

#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
pub struct ColumnRef {
    pub relation:usize,
    pub column:usize,
}

/// Each occurrence denotes an independent input relation. Local filters
/// are deterministic nullable-i64 predicates evaluated before the join.
pub struct RelationSpec<'a> {
    pub width:usize,
    pub predicate:Option<&'a Predicate>,
}

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub struct CountPlanSummary {
    pub relations:usize,
    pub equality_classes:usize,
    pub components:usize,
    pub propagated_atoms:usize,
    pub statically_empty:bool,
}

struct UnionFind {parent:Vec<usize>,size:Vec<usize>}
impl UnionFind {
    fn new(n:usize)->Self {Self{parent:(0..n).collect(),size:vec![1;n]}}
    fn root(&mut self,mut x:usize)->usize {
        while self.parent[x]!=x {
            self.parent[x]=self.parent[self.parent[x]];
            x=self.parent[x];
        }
        x
    }
    fn union(&mut self,a:usize,b:usize) {
        let (mut a,mut b)=(self.root(a),self.root(b));
        if a==b {return;}
        if self.size[a]<self.size[b] {std::mem::swap(&mut a,&mut b);}
        self.parent[b]=a;
        self.size[a]+=self.size[b];
    }
}

/// All columns belonging to one class within the same relation must be
/// non-NULL and equal, not merely represented by a chosen column.
struct InputPlan {
    width:usize,
    filter:Option<FilterProgram>,
    bindings:Vec<(Var,Vec<usize>)>,
    recodes:BTreeMap<usize,Arc<[i64]>>,
}

pub struct PreparedCountPlan {
    inputs:Vec<InputPlan>,
    classes:Vec<Vec<ColumnRef>>,
    recoded_classes:Vec<bool>,
    summary:CountPlanSummary,
    max_input_factor_rows:usize,
}

/// Extract only atoms implied by truth of the complete predicate. OR and
/// NOT subtrees are barriers; no two-valued simplification of UNKNOWN.
fn conjuncts(predicate:Option<&Predicate>)->BTreeSet<Atom> {
    let mut out=BTreeSet::new();
    let mut stack:Vec<&Predicate>=predicate.into_iter().collect();
    while let Some(p)=stack.pop() {
        match p {
            Predicate::And(a,b)=>{stack.push(a.as_ref());stack.push(b.as_ref());}
            Predicate::Atom(atom)=>{out.insert(*atom);}
            _=>{}
        }
    }
    out
}

impl PreparedCountPlan {
    /// Equality edges are conjunctions of ordinary equality, including
    /// same-relation edges and self-equality. No NOT IN or NULL-safe equality.
    /// The input budget caps distinct rows of each initial factor, not
    /// intermediate factors, allocations, or final count.
    pub fn compile(relations:&[RelationSpec<'_>],equalities:&[(ColumnRef,ColumnRef)],
        max_input_factor_rows:usize)->Result<Self,QueryError>
    {
        Self::compile_recoded(relations,equalities,max_input_factor_rows,&KeyRecodes::new())
    }

    /// The caller certifies that maps are injective within each source
    /// and identify equal logical values across sources. All members
    /// of an equality class must use the same coordinate convention.
    pub(crate) fn compile_recoded(relations:&[RelationSpec<'_>],equalities:&[(ColumnRef,ColumnRef)],
        max_input_factor_rows:usize,recodes:&KeyRecodes)->Result<Self,QueryError>
    {
        if relations.is_empty() {return Err(QueryError::InvalidBindings);}
        // Bind every original filter even if an independent contradiction
        // later proves the result empty.
        let mut inputs=Vec::with_capacity(relations.len());
        let mut atoms=Vec::with_capacity(relations.len());
        for r in relations {
            inputs.push(InputPlan {
                width:r.width,filter:r.predicate.map(|p|FilterProgram::compile(r.width,p)).transpose()?,
                bindings:Vec::new(),recodes:BTreeMap::new(),
            });
            atoms.push(conjuncts(r.predicate));
        }
        let mut ids=BTreeMap::<ColumnRef,usize>::new();
        for &(a,b) in equalities {
            for c in [a,b] {
                let r=relations.get(c.relation).ok_or(QueryError::InvalidBindings)?;
                if c.column>=r.width {return Err(QueryError::MissingColumn(c.column));}
                let next=ids.len();
                ids.entry(c).or_insert(next);
            }
        }
        let mut uf=UnionFind::new(ids.len());
        let mut rel_uf=UnionFind::new(relations.len());
        for &(a,b) in equalities {
            uf.union(ids[&a],ids[&b]);
            rel_uf.union(a.relation,b.relation);
        }
        let mut members=BTreeMap::<usize,Vec<ColumnRef>>::new();
        for (&c,&id) in &ids {members.entry(uf.root(id)).or_default().push(c);}
        let mut classes:Vec<Vec<ColumnRef>>=members.into_values().collect();
        classes.sort_by_key(|c|c[0]);
        let mut class_of=BTreeMap::<ColumnRef,usize>::new();
        if recodes.keys().any(|c|!ids.contains_key(c)){return Err(QueryError::InvalidBindings);}
        let mut recoded_classes=Vec::with_capacity(classes.len());
        for (i,class) in classes.iter().enumerate() {
            let var=Var::try_from(i).map_err(|_|QueryError::Overflow)?;
            let recoded=recodes.contains_key(&class[0]);
            if class.iter().any(|c|recodes.contains_key(c)!=recoded){return Err(QueryError::InvalidBindings);}
            recoded_classes.push(recoded);
            for &c in class {
                if let Some(map)=recodes.get(&c){inputs[c.relation].recodes.insert(c.column,map.clone());}
                class_of.insert(c,i);
                let bindings=&mut inputs[c.relation].bindings;
                if bindings.last().is_some_and(|(v,_)|*v==var) {
                    bindings.last_mut().expect("existing binding").1.push(c.column);
                } else {bindings.push((var,vec![c.column]));}
            }
        }
        let mut impossible=false;
        let mut inferred=vec![BTreeSet::<Atom>::new();relations.len()];
        for (r,local) in atoms.iter().enumerate() {
            for &atom in local {
                let c=ColumnRef{relation:r,column:atom.column()};
                let class=class_of.get(&c).map(|&i|&classes[i]);
                match atom {
                    Atom::Compare{value:None,..}=>impossible=true,
                    Atom::IsNull{..} if class.is_some()=>impossible=true,
                    Atom::Compare{op,value:Some(value),..}=>{
                        // Native numeric bounds/literals are not portable
                        // across dictionary coordinate systems.
                        if let Some(class)=class.filter(|_|!recoded_classes[class_of[&c]]) {
                            for &target in class {
                                let next=Atom::Compare{column:target.column,op,value:Some(value)};
                                if !atoms[target.relation].contains(&next) {
                                    inferred[target.relation].insert(next);
                                }
                            }
                        }
                    }
                    _=>{}
                }
            }
        }
        let propagated_atoms=inferred.iter().map(|a|a.len()).sum();
        // Exact semijoin at the dictionary level, before any page load.
        // Optional discovery is bounded; omitted filters do not affect
        // correctness. IDs in these sets are still LOCAL physical IDs.
        let mut membership:Vec<Vec<Predicate>>=(0..relations.len()).map(|_|Vec::new()).collect();
        let mut work=1_048_576usize;
        for (class,&recoded) in classes.iter().zip(&recoded_classes){
            if !recoded{continue;}
            let maps:Vec<_>=class.iter().map(|c|&recodes[c]).collect();
            // Count all passes conservatively, including duplicate maps.
            let cost=maps.iter().try_fold(0usize,|n,m|n.checked_add(m.len()))
                .and_then(|n|n.checked_mul(3));
            let Some(cost)=cost else{continue;};
            if cost>work{continue;}work-=cost;
            let smallest=maps.iter().min_by_key(|m|m.len()).expect("nonempty class");
            let mut common:BTreeSet<i64>=smallest.iter().copied().collect();
            for map in &maps{
                if common.is_empty(){break;}
                if Arc::ptr_eq(map,*smallest){continue;}
                let mut next=BTreeSet::new();
                for &v in map.iter(){if common.contains(&v){next.insert(v);}}
                common=next;
            }
            if common.is_empty(){impossible=true;continue;}
            for (c,map) in class.iter().zip(maps){
                if common.len()==map.len(){continue;}
                let values:Vec<i64>=map.iter().enumerate().filter_map(|(id,v)|
                    common.contains(v).then_some(id as i64)).collect();
                membership[c.relation].push(Predicate::Membership{column:c.column,values:values.into()});
            }
        }
        for (i,extra) in inferred.into_iter().enumerate() {
            if extra.is_empty() && membership[i].is_empty(){continue;}
            let mut predicate=relations[i].predicate.cloned();
            for atom in extra {
                let next=Predicate::Atom(atom);
                predicate=Some(match predicate {
                    Some(old)=>Predicate::And(Box::new(old),Box::new(next)),
                    None=>next,
                });
            }
            for next in membership[i].drain(..){
                predicate=Some(match predicate{
                    Some(old)=>Predicate::And(Box::new(old),Box::new(next)),None=>next,
                });
            }
            inputs[i].filter=predicate.as_ref().map(|p|FilterProgram::compile(inputs[i].width,p)).transpose()?;
        }
        let mut groups=BTreeMap::<usize,Vec<usize>>::new();
        for i in 0..relations.len() {groups.entry(rel_uf.root(i)).or_default().push(i);}
        let components:Vec<Vec<usize>>=groups.into_values().collect();
        let summary=CountPlanSummary{relations:relations.len(),equality_classes:classes.len(),
            components:components.len(),propagated_atoms,statically_empty:impossible};
        Ok(Self{inputs,classes,recoded_classes,summary,max_input_factor_rows})
    }

    pub fn explain(&self)->CountPlanSummary {self.summary}

    /// Exact preflight: intersect conservative, unfiltered non-NULL
    /// ranges of all members of each equality class. Disjoint or empty
    /// support proves zero, but overlapping ranges prove nothing.
    fn disjoint_ranges(&self,tables:&[&mut Table])->bool {
        for (class,&recoded) in self.classes.iter().zip(&self.recoded_classes) {
            let (mut lower,mut upper)=(i64::MIN,i64::MAX);
            for &c in class {
                let range=tables[c.relation].column_range(c.column);
                let Some((lo,hi))=range else {return true;};
                if recoded{continue;} // Local ID ranges are not comparable.
                lower=lower.max(lo);upper=upper.min(hi);
                if lower>upper {return true;}
            }
        }
        false
    }

    pub fn execute(&self,tables:&mut [&mut Table])->Result<u128,QueryError> {
        if tables.len()!=self.inputs.len() {return Err(QueryError::InvalidBindings);}
        for (table,input) in tables.iter().zip(&self.inputs) {
            if table.column_count()!=input.width {return Err(QueryError::SchemaWidth);}
        }
        if self.summary.statically_empty || self.disjoint_ranges(tables) {return Ok(0);}
        // Construct one weighted projection per relation; no joined rows.
        // Discover empty inputs before contracting any component.
        let mut factors=Vec::with_capacity(tables.len());
        for (table,input) in tables.iter_mut().zip(&self.inputs) {
            let factor=collect_factor(table,input,self.max_input_factor_rows)?;
            if factor.rows().is_empty() {return Ok(0);}
            factors.push(Some(factor));
        }
        // Initial logical components remain in EXPLAIN. The execution
        // engine recomputes them on actual factor scopes after rewrites.
        let local:Vec<Factor<u128>>=factors.into_iter().map(|f|f.expect("collected input")).collect();
        // All keys here still encode signed i64 values. The affine
        // solver must run before normalization produces opaque codes.
        let local=match crate::affine::reduce_i64(&local) {
            Some(crate::affine::Reduction::Empty)=>return Ok(0),
            Some(crate::affine::Reduction::Factors(next))=>next,
            None=>local,
        };
        Ok(crate::transform::count(local)?)
    }
}

fn add_weight(rows:&mut HashMap<Vec<Key>,u128>,key:&[Key],weight:u128,limit:usize)
    ->Result<(),QueryError>
{
    if let Some(old)=rows.get_mut(key) {
        *old=old.checked_add(weight).ok_or(QueryError::Overflow)?;
    } else {
        if rows.len()>=limit {return Err(QueryError::InputFactorLimit);}
        rows.insert(key.to_vec(),weight);
    }
    Ok(())
}

fn recode(value:i64,map:Option<&Arc<[i64]>>)->Result<i64,QueryError>{
    match map{
        None=>Ok(value),
        Some(m)=>usize::try_from(value).ok().and_then(|id|m.get(id)).copied()
            .ok_or(QueryError::InvalidBindings),
    }
}
fn collect_factor(table:&mut Table,input:&InputPlan,limit:usize)->Result<Factor<u128>,QueryError> {
    let scope=input.bindings.iter().map(|(v,_)|*v).collect();
    let mut rows=HashMap::<Vec<Key>,u128>::new();
    table.visit_indexed(input.filter.as_ref(),|_,block,selection| {
        let columns:Vec<Vec<&Column>>=input.bindings.iter().map(|(_,cols)|
            cols.iter().map(|&c|block.column(c).expect("bound column")).collect()).collect();
        if columns.iter().flatten().any(|c|c.range().is_none()) {return Ok(());}
        let maps:Vec<Vec<_>>=input.bindings.iter().map(|(_,cols)|
            cols.iter().map(|c|input.recodes.get(c)).collect()).collect();
        let mut key=Vec::with_capacity(columns.len());
        // All participating columns provably constant and non-NULL:
        // verify local equality and count the entire selection at once.
        if columns.iter().flatten().all(|c|c.validity_words().is_none() &&
            c.range().is_some_and(|(lo,hi)|lo==hi)) {
            for (group,maps) in columns.iter().zip(&maps) {
                let v=recode(group[0].range().expect("nonempty range").0,maps[0])?;
                for (c,m) in group[1..].iter().zip(&maps[1..]){
                    if recode(c.range().expect("nonempty range").0,*m)?!=v{return Ok(());}
                }
                key.push(encode_i64(v));
            }
            return add_weight(&mut rows,&key,selection.selected_count() as u128,limit);
        }
        'row: for row in selection.rows() {
            key.clear();
            for (group,maps) in columns.iter().zip(&maps) {
                let Some(v)=group[0].get(row) else {continue 'row;};
                let v=recode(v,maps[0])?;
                for (c,m) in group[1..].iter().zip(&maps[1..]){
                    let Some(w)=c.get(row)else{continue 'row;};
                    if recode(w,*m)?!=v{continue 'row;}
                }
                key.push(encode_i64(v));
            }
            add_weight(&mut rows,&key,1,limit)?;
        }
        Ok(())
    })?;
    Ok(Factor::new(scope,rows)?)
}
