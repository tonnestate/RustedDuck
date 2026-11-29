//! Persistent exact profile membership and locally maintained Q=B C.
//! Profile equality uses original target IDs and binary64 probability
//! bits. Hash collisions never imply equality. Class IDs are stable
//! within a version lineage, not dense execution coordinates.
use super::{GraphError,MAX_NODES};
use super::persistent_index::Index;
use std::collections::{BTreeMap,BTreeSet};
use std::hash::{Hash,Hasher,DefaultHasher};
use std::sync::Arc;

type Profile=Arc<Vec<(i64,f64)>>;
#[derive(Clone,Debug)]
struct Class{
    row:Profile,
    count:usize,
    quotient:Profile,
}
#[derive(Clone,Debug,Default)]
pub(super) struct QuotientIndex{
    membership:Index<i64>,
    classes:Index<Class>,
    buckets:Index<Index<()>>,
    references:Index<Index<()>>,
    next_id:i64,
    stored_edges:usize,
    quotient_edges:usize,
}
fn fingerprint(row:&[(i64,f64)])->i64{
    let mut h=DefaultHasher::new();
    row.len().hash(&mut h);
    for &(id,p) in row{id.hash(&mut h);p.to_bits().hash(&mut h);}
    h.finish() as i64
}
fn equal(a:&[(i64,f64)],b:&[(i64,f64)])->bool{
    a.len()==b.len()&&a.iter().zip(b).all(|(a,b)|a.0==b.0&&a.1.to_bits()==b.1.to_bits())
}
fn set_member(index:&mut Index<Index<()>>,key:i64,id:i64,present:bool){
    let mut set=index.get(key).cloned().unwrap_or_default();
    if present{set.insert(id,());}else{set.remove(id);}
    if set.is_empty(){index.remove(key);}else{index.insert(key,set);}
}
impl QuotientIndex{
    pub(super) fn count(&self)->usize{self.classes.len()}
    pub(super) fn stored_edges(&self)->usize{self.stored_edges}
    pub(super) fn quotient_edges(&self)->usize{self.quotient_edges}
    pub(super) fn membership(&self,id:i64)->Option<i64>{self.membership.get(id).copied()}
    pub(super) fn row(&self,id:i64)->Option<&[(i64,f64)]>{self.classes.get(id).map(|c|c.row.as_slice())}
    pub(super) fn rows(&self)->impl Iterator<Item=(i64,&[(i64,f64)],&[(i64,f64)])>{
        self.classes.iter().map(|(id,c)|(id,c.row.as_slice(),c.quotient.as_slice()))
    }
    fn cost(&self)->usize{8*(self.classes.depth()+self.membership.depth()+self.references.depth()+self.buckets.depth()+1)}
    /// No approximate equality; the caller charges candidate comparisons.
    fn intern(&mut self,row:&[(i64,f64)],work:&mut usize,charge:&impl Fn(&mut usize,usize)->Result<(),GraphError>,new:&mut BTreeSet<i64>)->Result<i64,GraphError>{
        charge(work,self.cost()+row.len())?;
        let key=fingerprint(row);
        if let Some(bucket)=self.buckets.get(key){
            for (id,_) in bucket.iter(){
                let c=self.classes.get(id).ok_or(GraphError::NumericalFailure)?;
                charge(work,1+row.len().min(c.row.len()))?;
                if equal(row,&c.row){return Ok(id);}
            }
        }
        let id=self.next_id;
        self.next_id=self.next_id.checked_add(1).ok_or(GraphError::SizeLimit)?;
        self.stored_edges=self.stored_edges.checked_add(row.len()).ok_or(GraphError::SizeLimit)?;
        self.classes.insert(id,Class{row:Arc::new(row.to_vec()),count:0,quotient:Arc::new(Vec::new())});
        set_member(&mut self.buckets,key,id,true);
        for &(target,_) in row{
            charge(work,self.cost()+8*(self.references.get(target).map_or(0,Index::depth)+1))?;
            set_member(&mut self.references,target,id,true);
        }
        new.insert(id);
        Ok(id)
    }
    /// Input describes final normalized rows of touched IDs, not
    /// transient states inside the raw edit batch. Empty classes are
    /// retired only after all assignments, so swaps retain class IDs.
    pub(super) fn update<'a>(&mut self,changes:impl IntoIterator<Item=(i64,Option<&'a [(i64,f64)]>)>,work:&mut usize,
        charge:&impl Fn(&mut usize,usize)->Result<(),GraphError>)->Result<usize,GraphError>{
        let mut new=BTreeSet::new();
        let mut maybe_empty=BTreeSet::new();
        let mut moved=Vec::new();
        for (node,row) in changes{
            charge(work,self.cost())?;
            let old=self.membership(node);
            let next=if let Some(row)=row{
                if let Some(id)=old{
                    let c=self.classes.get(id).ok_or(GraphError::NumericalFailure)?;
                    charge(work,1+row.len().min(c.row.len()))?;
                    if equal(row,&c.row){continue;}
                }
                Some(self.intern(row,work,charge,&mut new)?)
            }else{None};
            if old==next{continue;}
            if let Some(id)=old{
                let mut c=self.classes.get(id).cloned().ok_or(GraphError::NumericalFailure)?;
                c.count=c.count.checked_sub(1).ok_or(GraphError::NumericalFailure)?;
                self.classes.insert(id,c);
                maybe_empty.insert(id);
                self.membership.remove(node);
            }
            if let Some(id)=next{
                let mut c=self.classes.get(id).cloned().ok_or(GraphError::NumericalFailure)?;
                c.count+=1;
                self.classes.insert(id,c);
                self.membership.insert(node,id);
            }
            moved.push(node);
        }
        for id in maybe_empty{
            let c=self.classes.get(id).cloned().ok_or(GraphError::NumericalFailure)?;
            if c.count!=0{continue;}
            charge(work,self.cost()+c.row.len())?;
            for &(target,_) in c.row.iter(){
                charge(work,self.cost()+8*(self.references.get(target).map_or(0,Index::depth)+1))?;
                set_member(&mut self.references,target,id,false);
            }
            set_member(&mut self.buckets,fingerprint(&c.row),id,false);
            self.stored_edges-=c.row.len();
            self.quotient_edges-=c.quotient.len();
            self.classes.remove(id);
            new.remove(&id);
        }
        let mut dirty=new;
        for node in moved{
            if let Some(refs)=self.references.get(node){
                charge(work,refs.len())?;
                dirty.extend(refs.iter().map(|(id,_)|id));
            }
        }
        let updated=dirty.len();
        for id in dirty{
            let mut c=self.classes.get(id).cloned().ok_or(GraphError::NumericalFailure)?;
            charge(work,self.cost()+c.row.len().saturating_mul(2+self.membership.depth()+self.classes.depth()))?;
            let mut sums=BTreeMap::<i64,f64>::new();
            for &(target,p) in c.row.iter(){
                let target=self.membership(target).ok_or(GraphError::NumericalFailure)?;
                *sums.entry(target).or_default()+=p;
            }
            let next=sums.into_iter().collect::<Vec<_>>();
            self.quotient_edges=self.quotient_edges-c.quotient.len()+next.len();
            c.quotient=Arc::new(next);
            self.classes.insert(id,c);
        }
        if self.membership.len()>MAX_NODES{return Err(GraphError::SizeLimit);}
        Ok(updated)
    }
}
