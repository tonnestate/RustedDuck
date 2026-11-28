//! Exact scalar counting on acyclic factor-variable incidence graphs.
//! No intermediate joins: only sparse messages on one shared variable.
use crate::{Error,Factor,Key,Var};
use std::collections::{BTreeMap,HashMap};

type Message=HashMap<Key,u128>;

/// None means the incidence graph is cyclic; the ordinary planner must
/// handle it. A leaf variable sends an implicit multiplicative identity.
pub(crate) fn count(factors:&[Factor<u128>])->Result<Option<u128>,Error> {
    let refs:Vec<&Factor<u128>>=factors.iter().collect();
    count_refs(&refs)
}

/// Borrow unchanged factors across conditioned branches without copying
/// their row maps. Each invocation owns only its traversal and messages.
pub(crate) fn count_refs(factors:&[&Factor<u128>])->Result<Option<u128>,Error> {
    if factors.iter().any(|f|f.rows().is_empty()) {return Ok(Some(0));}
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

    let mut messages:Vec<Option<Message>>=(0..adj.len()).map(|_|None).collect();
    let mut counts=Vec::with_capacity(component_roots.len());
    let mut weights=Vec::<u128>::new();
    for &node in order.iter().rev() {
        let p=parent[node].expect("visited node");
        let children:Vec<(usize,usize)>=adj[node].iter().copied().filter(|(j,_)|*j!=p).collect();
        if node<n {
            let root=p==node;
            let mut out=Message::new();
            let mut total=0u128;
            'row: for (row,&base) in factors[node].rows() {
                weights.clear();
                // First prove compatibility with every child. Missing
                // support contributes zero; never multiply that row.
                for &(child,pos) in &children {
                    if let Some(message)=&messages[child] {
                        match message.get(&row[pos]) {
                            Some(&v)=>weights.push(v),
                            None=>continue 'row,
                        }
                    }
                }
                let mut value=base;
                for &w in &weights {value=value.checked_mul(w).ok_or(Error::Overflow)?;}
                if root {
                    total=total.checked_add(value).ok_or(Error::Overflow)?;
                } else {
                    let slot=out.entry(row[parent_pos[node]]).or_default();
                    *slot=slot.checked_add(value).ok_or(Error::Overflow)?;
                }
            }
            if root {
                if total==0 {return Ok(Some(0));}
                counts.push(total);
            } else {
                if out.is_empty() {return Ok(Some(0));}
                messages[node]=Some(out);
            }
        } else {
            // At a variable node, combine child factors pointwise on the
            // common key. Iterate the smallest observed support, not the
            // product of supports. No children means unrestricted identity.
            if let Some(&(anchor,_))=children.iter().min_by_key(|(j,_)|
                messages[*j].as_ref().expect("factor message").len()) {
                let mut out=Message::new();
                'key: for (&key,&base) in messages[anchor].as_ref().expect("anchor message") {
                    weights.clear();
                    for &(child,_) in &children {
                        if child==anchor {continue;}
                        match messages[child].as_ref().expect("factor message").get(&key) {
                            Some(&v)=>weights.push(v),
                            None=>continue 'key,
                        }
                    }
                    let mut value=base;
                    for &w in &weights {value=value.checked_mul(w).ok_or(Error::Overflow)?;}
                    out.insert(key,value);
                }
                if out.is_empty() {return Ok(Some(0));}
                messages[node]=Some(out);
            }
        }
        // Each child message has exactly one consumer in a forest.
        for (child,_) in children {messages[child]=None;}
    }
    let total=counts.into_iter().try_fold(1u128,|a,b|a.checked_mul(b).ok_or(Error::Overflow))?;
    Ok(Some(total))
}
