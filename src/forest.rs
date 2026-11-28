//! Exact scalar counting on acyclic factor-variable incidence graphs.
//! No intermediate joins: only sparse messages on one shared variable.
use crate::{Error,Factor,Key,Semiring,Var};
use std::collections::{BTreeMap,HashMap};

type Message<S>=HashMap<Key,S>;

/// None means the incidence graph is cyclic; the ordinary planner must
/// handle it. A leaf variable sends an implicit multiplicative identity.
pub(crate) fn count(factors:&[Factor<u128>])->Result<Option<u128>,Error> {
    let refs:Vec<&Factor<u128>>=factors.iter().collect();
    count_refs(&refs)
}

/// Borrow unchanged factors across conditioned branches without copying
/// their row maps. Each invocation owns only its traversal and messages.
pub(crate) fn count_refs(factors:&[&Factor<u128>])->Result<Option<u128>,Error> {
    count_generic_refs(factors)
}

// Same certified incidence-forest traversal for signed algebraic
// observations as well as natural counts. Zero messages are omitted.
pub(crate) fn count_generic<S:Semiring>(factors:&[Factor<S>])->Result<Option<S>,Error>{
    let refs:Vec<_>=factors.iter().collect();
    count_generic_refs(&refs)
}
pub(crate) fn count_generic_refs<S:Semiring>(factors:&[&Factor<S>])->Result<Option<S>,Error>{
    if factors.iter().any(|f|f.rows().is_empty()) {return Ok(Some(S::zero()));}
    let n=factors.len();
    let mut ids=BTreeMap::<Var,usize>::new();
    for f in factors {
        for &v in f.scope() {
            let next=n+ids.len();
            ids.entry(v).or_insert(next);
        }
    }
    let mut adj=vec![Vec::<(usize,usize)>::new();n+ids.len()];
    for (i,f) in factors.iter().enumerate() {
        for (pos,v) in f.scope().iter().enumerate() {
            let j=ids[v];
            adj[i].push((j,pos));
            adj[j].push((i,pos));
        }
    }

    // Certify the forest before doing any arithmetic. Iterative traversal
    // avoids recursion depth proportional to the query graph.
    let mut parent=vec![None;adj.len()];
    let mut parent_pos=vec![0usize;adj.len()];
    let mut roots=(0..n).collect::<Vec<_>>();
    roots.sort_by_key(|&i|(factors[i].rows().len(),i));
    let mut order=Vec::with_capacity(adj.len());
    let mut component_roots=Vec::new();
    for root in roots {
        if parent[root].is_some() {continue;}
        parent[root]=Some(root);
        component_roots.push(root);
        let mut pending=vec![root];
        while let Some(node)=pending.pop() {
            order.push(node);
            for &(next,pos) in &adj[node] {
                if parent[node]==Some(next) {continue;}
                if parent[next].is_some() {return Ok(None);}
                parent[next]=Some(node);
                parent_pos[next]=pos;
                pending.push(next);
            }
        }
    }

    let mut messages:Vec<Option<Message<S>>>=(0..adj.len()).map(|_|None).collect();
    let mut counts=Vec::with_capacity(component_roots.len());
    let mut weights=Vec::<S>::new();
    for &node in order.iter().rev() {
        let p=parent[node].expect("visited node");
        let children:Vec<(usize,usize)>=adj[node].iter().copied().filter(|(j,_)|*j!=p).collect();
        if node<n {
            let root=p==node;
            let mut out=Message::<S>::new();
            let mut total=S::zero();
            'row: for (row,base) in factors[node].rows() {
                weights.clear();
                // First prove compatibility with every child. Missing
                // support contributes zero; never multiply that row.
                for &(child,pos) in &children {
                    if let Some(message)=&messages[child] {
                        match message.get(&row[pos]) {
                            Some(v)=>weights.push(v.clone()),
                            None=>continue 'row,
                        }
                    }
                }
                let mut value=base.clone();
                for w in &weights {value=value.mul(w)?;}
                if root {
                    total=total.add(&value)?;
                } else {
                    let key=row[parent_pos[node]];
                    let next=out.get(&key).map_or_else(||Ok(value.clone()),|old:&S|old.add(&value))?;
                    if next==S::zero(){out.remove(&key);}else{out.insert(key,next);}
                }
            }
            if root {
                if total==S::zero() {return Ok(Some(S::zero()));}
                counts.push(total);
            } else {
                if out.is_empty() {return Ok(Some(S::zero()));}
                messages[node]=Some(out);
            }
        } else {
            // At a variable node, combine child factors pointwise on the
            // common key. Iterate the smallest observed support, not the
            // product of supports. No children means unrestricted identity.
            if let Some(&(anchor,_))=children.iter().min_by_key(|(j,_)|
                messages[*j].as_ref().expect("factor message").len()) {
                let mut out=Message::<S>::new();
                'key: for (&key,base) in messages[anchor].as_ref().expect("anchor message") {
                    weights.clear();
                    for &(child,_) in &children {
                        if child==anchor {continue;}
                        match messages[child].as_ref().expect("factor message").get(&key) {
                            Some(v)=>weights.push(v.clone()),
                            None=>continue 'key,
                        }
                    }
                    let mut value=base.clone();
                    for w in &weights {value=value.mul(w)?;}
                    if value!=S::zero(){out.insert(key,value);}
                }
                if out.is_empty() {return Ok(Some(S::zero()));}
                messages[node]=Some(out);
            }
        }
        // Each child message has exactly one consumer in a forest.
        for (child,_) in children {messages[child]=None;}
    }
    let total=counts.into_iter().try_fold(S::one(),|a,b|a.mul(&b))?;
    Ok(Some(total))
}
