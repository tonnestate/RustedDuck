//! Snapshot-local exact delta evaluation for the mathematical DAG.
//! No global cache is needed: the prior node value and its prior input
//! values are an immutable certificate of the baseline. For a natural
//! semiring, remove all changed old contributions before adding any new
//! contributions; neither signed weights nor transient overflow is needed.
use super::*;
use crate::Key;

const MAX_CHANGED_KEYS:usize=256;
const MAX_DELTA_PRODUCTS:usize=32768;
const MAX_DELTA_SCRATCH_CELLS:usize=MAX_CELLS;
pub(super) type RowChanges=Vec<(Vec<Key>,u128,u128)>;
pub(super) type SourceHints=BTreeMap<NodeId,RowChanges>;
type Rows=BTreeMap<Vec<Key>,u128>;
type SliceRows=BTreeMap<Vec<Key>,Rows>;

#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct DependencyDeltaStats{
    pub projected_rows:usize,
    pub joined_keys:usize,
    pub contracted_keys:usize,
    pub old_products_upper:usize,
    pub new_products_upper:usize,
}
impl DependencyDeltaStats{
    pub(super) fn accumulate(&mut self,other:Self){
        self.projected_rows=self.projected_rows.saturating_add(other.projected_rows);
        self.joined_keys=self.joined_keys.saturating_add(other.joined_keys);
        self.contracted_keys=self.contracted_keys.saturating_add(other.contracted_keys);
        self.old_products_upper=self.old_products_upper.saturating_add(other.old_products_upper);
        self.new_products_upper=self.new_products_upper.saturating_add(other.new_products_upper);
    }
}
pub(super) struct Outcome{
    pub(super) value:Value,
    pub(super) stats:DependencyDeltaStats,
}

/// Sorted merge over exact row maps. Report only genuinely changed rows,
/// retaining both old and new weights, including insertions/deletions.
fn changed_rows(old:&Value,new:&Value,hint:Option<&RowChanges>,mut emit:impl FnMut(&[Key],u128,u128)->Result<bool>)
    ->Result<bool>{
    if old.scope()!=new.scope(){return Ok(false);}
    if let Some(hint)=hint{
        // Only the private row-CAS preparation can construct these
        // hints. It has already checked every expected old weight and
        // produced the entire replacement from precisely these edits.
        for (row,a,b) in hint{
            if a!=b&&!emit(row,*a,*b)?{return Ok(false);}
        }
        return Ok(true);
    }
    let mut a=old.rows().iter().peekable();
    let mut b=new.rows().iter().peekable();
    loop{
        let (key,prior,next)=match (a.peek(),b.peek()){
            (None,None)=>return Ok(true),
            (Some((ak,_)),Some((bk,_)))=>match ak.cmp(bk){
                std::cmp::Ordering::Less=>{let (k,w)=a.next().unwrap();(k,*w,0)}
                std::cmp::Ordering::Greater=>{let (k,w)=b.next().unwrap();(k,0,*w)}
                std::cmp::Ordering::Equal=>{
                    let (k,w)=a.next().unwrap();let (_,v)=b.next().unwrap();(k,*w,*v)
                }
            },
            (Some(_),None)=>{let (k,w)=a.next().unwrap();(k,*w,0)}
            (None,Some(_))=>{let (k,w)=b.next().unwrap();(k,0,*w)}
        };
        if prior!=next&&!emit(key,prior,next)?{return Ok(false);}
    }
}
fn replace(rows:&mut Rows,key:Vec<Key>,weight:u128,subtract:bool)->Result<()>{
    if weight==0{return Ok(());}
    if subtract{
        let n=rows.get(&key).copied().and_then(|n|n.checked_sub(weight))
            .ok_or(DependencyError::InvalidScope)?;
        if n==0{rows.remove(&key);}else{rows.insert(key,n);}
    }else{
        let n=rows.get(&key).copied().unwrap_or(0).checked_add(weight)
            .ok_or(DependencyError::Arithmetic(Error::Overflow))?;
        if !rows.contains_key(&key)&&rows.len()>=MAX_ROWS{return Err(DependencyError::SizeLimit);}
        rows.insert(key,n);
    }
    Ok(())
}
fn finish(scope:&[Var],rows:Rows)->Result<Value>{
    let out=Factor{scope:scope.to_vec(),rows};cells(&out)?;Ok(out)
}
fn selected(row:&[Key],pos:&[usize])->Vec<Key>{pos.iter().map(|&i|row[i]).collect()}
fn positions(scope:&[Var],keys:&[Var])->Option<Vec<usize>>{
    keys.iter().map(|v|scope.binary_search(v).ok()).collect()
}
fn scan_cost(old:&Value,new:&Value)->Result<usize>{
    cells(old)?.checked_add(cells(new)?).ok_or(DependencyError::WorkLimit)
}

fn project(old:&Value,new:&Value,out:&Value,scope:&[Var],hint:Option<&RowChanges>,left:&mut usize)->Result<Option<Outcome>>{
    if old.scope()!=new.scope()||out.scope()!=scope{return Ok(None);}
    let Some(pos)=positions(old.scope(),scope)else{return Ok(None);};
    let scan=if let Some(hint)=hint{hint.len().saturating_mul(old.scope().len()+4)}
        else{scan_cost(old,new)?};
    // Full projection already has a linear path. Use direct trusted row
    // hints when cheaper; with snapshot replacement only, compare
    // larger inputs with a potentially compact retained boundary.
    if hint.is_none()&&(new.rows().len()<128||scope.len()<4){return Ok(None);}
    if hint.is_some()&&scan.saturating_add(cells(out)?)>=cells(new)?{return Ok(None);}
    if scan.saturating_add(cells(out)?)>MAX_DELTA_SCRATCH_CELLS{return Ok(None);}
    let mut edits=Vec::new();
    if scan>*left{return Ok(None);}
    charge(left,scan)?;
    if !changed_rows(old,new,hint,|row,a,b|{
        if edits.len()>=MAX_CHANGED_KEYS{return Ok(false);}
        edits.push((selected(row,&pos),a,b));Ok(true)
    })?{return Ok(None);}
    charge(left,cells(out)?)?;
    charge(left,edits.len().checked_mul(2*(scope.len()+3)).ok_or(DependencyError::WorkLimit)?)?;
    let mut rows=out.rows().clone();
    for (key,a,_) in &edits{replace(&mut rows,key.clone(),*a,true)?;}
    for (key,_,b) in &edits{replace(&mut rows,key.clone(),*b,false)?;}
    Ok(Some(Outcome{value:finish(scope,rows)?,stats:DependencyDeltaStats{
        projected_rows:edits.len(),..DependencyDeltaStats::default()}}))
}

fn slices(f:&Value,pos:&[usize],changed:&BTreeSet<Vec<Key>>,left:&mut usize)->Result<SliceRows>{
    let mut groups=SliceRows::new();
    if pos.iter().copied().eq(0..pos.len()){
        // Native Factor rows are lexicographically ordered by scope.
        // A shared-key prefix has one contiguous range. Disjoint key
        // ranges cannot visit the same matching row twice.
        let search=(usize::BITS-f.rows().len().leading_zeros()) as usize+1;
        for key in changed{
            charge(left,search.saturating_mul(key.len()+1))?;
            for (row,&weight) in f.rows().range(key.clone()..){
                charge(left,f.scope().len()+2)?;
                if !row.starts_with(key){break;}
                groups.entry(key.clone()).or_default().insert(row.clone(),weight);
            }
        }
        return Ok(groups);
    }
    charge(left,cells(f)?)?;
    for (row,&w) in f.rows(){
        let key=selected(row,pos);
        if changed.contains(&key){
            groups.entry(key).or_default().insert(row.clone(),w);
        }
    }
    Ok(groups)
}

/// A changed-key class is complete across every input. For natural joins
/// it uses all shared coordinates; for a bucket it uses the eliminated
/// coordinate, which every input contains. No tuple crosses classes.
fn keyed(op:&Operator,old:&[&Value],new:&[&Value],out:&Value,keys:&[Var],
    hints:&[Option<&RowChanges>],left:&mut usize)->Result<Option<Outcome>>{
    if keys.is_empty()||old.len()!=new.len()||old.len()!=hints.len()||old.len()<2{return Ok(None);}
    let Some(pos)=old.iter().map(|f|positions(f.scope(),keys)).collect::<Option<Vec<_>>>()
        else{return Ok(None);};
    if old.iter().zip(new).any(|(a,b)|a.scope()!=b.scope()){return Ok(None);}
    let arity=out.scope().len();
    let full_upper=new.iter().fold(1usize,|n,f|n.saturating_mul(f.rows().len().max(1)));
    let full_work=full_upper.saturating_mul(arity+3)
        .saturating_mul(if matches!(op,Operator::Bucket(..)){new.len()+1}else{1});
    let scan=old.iter().zip(new).try_fold(0usize,|n,(a,b)|{
        n.checked_add(scan_cost(a,b)?).ok_or(DependencyError::WorkLimit)
    })?;
    let overhead=scan.saturating_mul(2).saturating_add(cells(out)?);
    // Do not probe a tiny product or spend a large fraction of the full
    // path on scans alone. Saturation is used only for this admission.
    if overhead>=full_work/2||overhead>*left||overhead>MAX_DELTA_SCRATCH_CELLS{return Ok(None);}
    let mut changed=BTreeSet::new();
    for i in 0..old.len(){
        if std::ptr::eq(old[i],new[i]){continue;}
        let diff_cost=if let Some(hint)=hints[i]{hint.len().saturating_mul(old[i].scope().len()+4)}
            else{scan_cost(old[i],new[i])?};
        charge(left,diff_cost)?;
        if !changed_rows(old[i],new[i],hints[i],|row,_,_|{
            changed.insert(selected(row,&pos[i]));
            Ok(changed.len()<=MAX_CHANGED_KEYS)
        })?{return Ok(None);}
    }
    if changed.is_empty(){return Ok(None);}
    let prior=old.iter().zip(&pos).map(|(f,p)|slices(f,p,&changed,left)).collect::<Result<Vec<_>>>()?;
    let current=new.iter().zip(&pos).map(|(f,p)|slices(f,p,&changed,left)).collect::<Result<Vec<_>>>()?;

    // Count work before constructing native subfactors. The upper bound
    // includes prefixes even if a later input has no matching row.
    fn cost(groups:&[SliceRows],changed:&BTreeSet<Vec<Key>>)->Option<usize>{
        changed.iter().try_fold(0usize,|n,key|{
            if groups.iter().any(|g|!g.contains_key(key)){return Some(n);}
            let k=groups.iter().try_fold(1usize,|k,g|k.checked_mul(g.get(key)?.len()))?;
            n.checked_add(k)
        })
    }
    let Some(removed)=cost(&prior,&changed)else{return Ok(None);};
    let Some(added)=cost(&current,&changed)else{return Ok(None);};
    let Some(products)=removed.checked_add(added)else{return Ok(None);};
    if products>MAX_DELTA_PRODUCTS{return Ok(None);}
    let work=products.saturating_mul(arity+keys.len()+3).saturating_mul(new.len()+2);
    if overhead.saturating_add(work)>=full_work||work.saturating_add(cells(out)?)>*left{return Ok(None);}
    charge(left,work)?;
    charge(left,cells(out)?)?;
    let mut result=out.rows().clone();
    for (groups,inputs,subtract) in [(&prior,old,true),(&current,new,false)]{
        for key in &changed{
            if groups.iter().any(|g|!g.contains_key(key)){continue;}
            let factors=groups.iter().zip(inputs).map(|(g,f)|Factor{
                scope:f.scope().to_vec(),rows:g[key].clone()
            }).collect::<Vec<_>>();
            let value=match op{
                Operator::Join(..)=>factors[0].join(&factors[1])?,
                Operator::Bucket(_,var)=>{
                    let refs=factors.iter().collect::<Vec<_>>();
                    let parts=crate::planner::execute_bucket(refs,*var)?;
                    crate::evaluate(parts,&[])?
                }
                _=>return Ok(None),
            };
            if value.scope()!=out.scope(){return Ok(None);}
            for (row,&weight) in value.rows(){
                replace(&mut result,row.clone(),weight,subtract)?;
            }
        }
    }
    let stats=DependencyDeltaStats{
        joined_keys:if matches!(op,Operator::Join(..)){changed.len()}else{0},
        contracted_keys:if matches!(op,Operator::Bucket(..)){changed.len()}else{0},
        old_products_upper:removed,new_products_upper:added,..DependencyDeltaStats::default()
    };
    Ok(Some(Outcome{value:finish(out.scope(),result)?,stats}))
}

pub(super) fn try_update(op:&Operator,prior:&[Arc<Value>],current:&[Arc<Value>],
    id:NodeId,hints:Option<&SourceHints>,left:&mut usize)->Result<Option<Outcome>>{
    let hint=|id:&NodeId|hints.and_then(|h|h.get(id));
    let out=get(prior,id)?;
    match op{
        Operator::Source=>Ok(None),
        Operator::Project(a,scope)=>project(get(prior,*a)?,get(current,*a)?,out,scope,hint(a),left),
        Operator::Join(a,b)=>{
            let old=[get(prior,*a)?,get(prior,*b)?];
            let new=[get(current,*a)?,get(current,*b)?];
            let keys=old[0].scope().iter().filter(|v|old[1].scope().binary_search(v).is_ok())
                .copied().collect::<Vec<_>>();
            keyed(op,&old,&new,out,&keys,&[hint(a),hint(b)],left)
        }
        Operator::Bucket(ids,var)=>{
            let old=ids.iter().map(|&id|get(prior,id)).collect::<Result<Vec<_>>>()?;
            let new=ids.iter().map(|&id|get(current,id)).collect::<Result<Vec<_>>>()?;
            let hints=ids.iter().map(hint).collect::<Vec<_>>();
            keyed(op,&old,&new,out,&[*var],&hints,left)
        }
    }
}
