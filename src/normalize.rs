//! Exact incidence-block normalization for scalar factor queries.
//! Coordinates with identical incident factor sets become a compound
//! coordinate. Only observed compound states are assigned identifiers.
//! Admit this route only if the resulting incidence graph is a forest.
use crate::{forest,Error,Factor,Key,Var};
use std::collections::{BTreeMap,HashMap};

struct Block {
    representative:Var,
    variables:Vec<Var>,
    incident:Vec<usize>,
    anchor:usize,
    // Exact tuple -> dense identifier. Identifiers are local to the block.
    codes:HashMap<Vec<Key>,Key>,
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
    fn connect(&mut self,a:usize,b:usize)->bool {
        let (mut a,mut b)=(self.root(a),self.root(b));
        if a==b {return false;}
        if self.size[a]<self.size[b] {std::mem::swap(&mut a,&mut b);}
        self.parent[b]=a;
        self.size[a]+=self.size[b];
        true
    }
}

/// A structural admission certificate precedes all tuple scans.
/// None means no admitted block-normalized forest; keep the original
/// factors untouched and use the ordinary exact elimination planner.
/// The work guard is a coordinate-visit proxy, not a byte/RSS guarantee.
pub(crate) fn count(factors:&[Factor<u128>])->Result<Option<u128>,Error> {
    const MAX_SCOPE_INCIDENCES:usize=16_384;
    const MAX_INPUT_CELLS:usize=262_144;
    if factors.iter().any(|f|f.rows().is_empty()) {return Ok(Some(0));}
    let mut incidences=0usize;
    let mut cells=0usize;
    for f in factors {
        incidences=incidences.saturating_add(f.scope().len());
        cells=cells.saturating_add(f.rows().len().saturating_mul(f.scope().len().max(1)));
    }
    if incidences>MAX_SCOPE_INCIDENCES || cells>MAX_INPUT_CELLS {return Ok(None);}

    // Each variable has one unique sorted incident-factor signature.
    let mut by_var=BTreeMap::<Var,Vec<usize>>::new();
    for (i,f) in factors.iter().enumerate() {
        for &v in f.scope() {by_var.entry(v).or_default().push(i);}
    }
    let mut by_signature=BTreeMap::<Vec<usize>,Vec<Var>>::new();
    for (v,signature) in by_var {
        by_signature.entry(signature).or_default().push(v);
    }
    if by_signature.values().all(|vs|vs.len()==1) {return Ok(None);}
    let mut blocks:Vec<Block>=by_signature.into_iter().map(|(incident,variables)| {
        let anchor=*incident.iter().min_by_key(|&&i|(factors[i].rows().len(),i)).expect("nonempty incidence");
        Block{representative:variables[0],variables,incident,anchor,codes:HashMap::new()}
    }).collect();
    blocks.sort_by_key(|b|b.representative);

    // Check acyclicity of the normalized bipartite graph. Each block
    // has exactly one edge per incident factor; singleton blocks stay.
    let mut uf=UnionFind::new(factors.len()+blocks.len());
    for (j,b) in blocks.iter().enumerate() {
        for &i in &b.incident {
            if !uf.connect(i,factors.len()+j) {return Ok(None);}
        }
    }

    // Only observed tuples in a smallest incident factor can contribute
    // to the product. No enumeration of Cartesian domain combinations.
    // Codes are collision-free identifiers via exact tuple equality,
    // not hashes or approximate signatures.
    for b in &mut blocks {
        if b.variables.len()==1 {continue;}
        let anchor=&factors[b.anchor];
        let positions:Vec<usize>=b.variables.iter().map(|v|
            anchor.scope().binary_search(v).expect("incident coordinate")).collect();
        let mut tuple=Vec::with_capacity(positions.len());
        for row in anchor.rows().keys() {
            tuple.clear();
            tuple.extend(positions.iter().map(|&p|row[p]));
            if !b.codes.contains_key(tuple.as_slice()) {
                let code=Key::try_from(b.codes.len()).map_err(|_|Error::Overflow)?;
                b.codes.insert(tuple.clone(),code);
            }
        }
    }

    // Factor memberships and positions are compiled once, in
    // representative-variable order. Every original coordinate is
    // covered by one disjoint block, so accepted row recoding is injective.
    let mut layouts=vec![Vec::<(usize,Vec<usize>)>::new();factors.len()];
    for (j,b) in blocks.iter().enumerate() {
        for &i in &b.incident {
            let positions=b.variables.iter().map(|v|
                factors[i].scope().binary_search(v).expect("incident coordinate")).collect();
            layouts[i].push((j,positions));
        }
    }
    let mut normalized=Vec::with_capacity(factors.len());
    for (i,f) in factors.iter().enumerate() {
        let layout=&layouts[i];
        let scope=layout.iter().map(|(j,_)|blocks[*j].representative).collect();
        let mut rows=BTreeMap::<Vec<Key>,u128>::new();
        let mut tuple=Vec::new();
        let mut key=Vec::with_capacity(layout.len());
        'row: for (row,&weight) in f.rows() {
            key.clear();
            for (j,positions) in layout {
                if positions.len()==1 {
                    key.push(row[positions[0]]);
                } else {
                    tuple.clear();
                    tuple.extend(positions.iter().map(|&p|row[p]));
                    let Some(&code)=blocks[*j].codes.get(tuple.as_slice()) else {continue 'row;};
                    key.push(code);
                }
            }
            // Injectivity follows because the disjoint coordinate blocks
            // cover the original scope and codes identify exact tuples.
            // Use checked accumulation defensively even though collisions
            // between different source rows are impossible.
            let entry=rows.entry(key.clone()).or_default();
            *entry=entry.checked_add(weight).ok_or(Error::Overflow)?;
        }
        if rows.is_empty() {return Ok(Some(0));}
        normalized.push(Factor::new(scope,rows)?);
    }
    // Codebooks and layouts have no consumer during message passing.
    drop(blocks);
    drop(layouts);
    forest::count(&normalized)
}
