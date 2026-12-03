//! Immutable ordered AVL index. Updating a key copies only the search
//! path and rotation nodes; values and untouched subtrees stay shared.
use std::sync::Arc;
type Link<V>=Option<Arc<Node<V>>>;
#[derive(Debug)]
struct Node<V>{key:i64,value:V,left:Link<V>,right:Link<V>,height:u8,size:usize}
#[derive(Clone,Debug)]
pub(super) struct Index<V>{root:Link<V>}
impl<V> Default for Index<V>{fn default()->Self{Self{root:None}}}
fn height<V>(n:&Link<V>)->u8{n.as_ref().map_or(0,|n|n.height)}
fn size<V>(n:&Link<V>)->usize{n.as_ref().map_or(0,|n|n.size)}
fn node<V>(key:i64,value:V,left:Link<V>,right:Link<V>)->Arc<Node<V>>{
    let height=1+height(&left).max(height(&right));
    let size=1+size(&left)+size(&right);
    Arc::new(Node{key,value,left,right,height,size})
}
fn balance<V:Clone>(key:i64,value:V,left:Link<V>,right:Link<V>)->Arc<Node<V>>{
    let hl=height(&left);let hr=height(&right);
    if hl>hr+1{
        let l=left.as_ref().expect("left-heavy AVL");
        if height(&l.left)>=height(&l.right){
            let r=node(key,value,l.right.clone(),right);
            return node(l.key,l.value.clone(),l.left.clone(),Some(r));
        }
        let m=l.right.as_ref().expect("left-right AVL");
        let a=node(l.key,l.value.clone(),l.left.clone(),m.left.clone());
        let b=node(key,value,m.right.clone(),right);
        return node(m.key,m.value.clone(),Some(a),Some(b));
    }
    if hr>hl+1{
        let r=right.as_ref().expect("right-heavy AVL");
        if height(&r.right)>=height(&r.left){
            let l=node(key,value,left,r.left.clone());
            return node(r.key,r.value.clone(),Some(l),r.right.clone());
        }
        let m=r.left.as_ref().expect("right-left AVL");
        let a=node(key,value,left,m.left.clone());
        let b=node(r.key,r.value.clone(),m.right.clone(),r.right.clone());
        return node(m.key,m.value.clone(),Some(a),Some(b));
    }
    node(key,value,left,right)
}
fn put<V:Clone>(root:&Link<V>,key:i64,value:V)->Arc<Node<V>>{
    let Some(n)=root else{return node(key,value,None,None);};
    if key<n.key{
        balance(n.key,n.value.clone(),Some(put(&n.left,key,value)),n.right.clone())
    }else if key>n.key{
        balance(n.key,n.value.clone(),n.left.clone(),Some(put(&n.right,key,value)))
    }else{node(key,value,n.left.clone(),n.right.clone())}
}
fn take_min<V:Clone>(n:&Arc<Node<V>>)->(i64,V,Link<V>){
    let Some(l)=&n.left else{return (n.key,n.value.clone(),n.right.clone());};
    let (key,value,left)=take_min(l);
    (key,value,Some(balance(n.key,n.value.clone(),left,n.right.clone())))
}
fn remove<V:Clone>(root:&Link<V>,key:i64)->Link<V>{
    let n=root.as_ref()?;
    if key<n.key{
        Some(balance(n.key,n.value.clone(),remove(&n.left,key),n.right.clone()))
    }else if key>n.key{
        Some(balance(n.key,n.value.clone(),n.left.clone(),remove(&n.right,key)))
    }else{
        match (&n.left,&n.right){
            (None,_)=>n.right.clone(),(_,None)=>n.left.clone(),
            (Some(_),Some(r))=>{
                let (key,value,right)=take_min(r);
                Some(balance(key,value,n.left.clone(),right))
            }
        }
    }
}
impl<V> Index<V>{
    pub(super) fn len(&self)->usize{size(&self.root)}
    pub(super) fn is_empty(&self)->bool{self.root.is_none()}
    pub(super) fn depth(&self)->usize{height(&self.root) as usize}
    pub(super) fn get(&self,key:i64)->Option<&V>{
        let mut current=self.root.as_deref();
        while let Some(n)=current{
            if key==n.key{return Some(&n.value);}
            current=if key<n.key{n.left.as_deref()}else{n.right.as_deref()};
        }
        None
    }
    pub(super) fn contains(&self,key:i64)->bool{self.get(key).is_some()}
    pub(super) fn iter(&self)->Iter<'_,V>{let mut it=Iter{stack:Vec::new()};it.push(self.root.as_deref());it}
}
impl<V:Clone> Index<V>{
    pub(super) fn insert(&mut self,key:i64,value:V){self.root=Some(put(&self.root,key,value));}
    pub(super) fn remove(&mut self,key:i64)->Option<V>{
        let value=self.get(key)?.clone();
        self.root=remove(&self.root,key);
        Some(value)
    }
    /// Input must already be unique and sorted by the signed key.
    pub(super) fn from_sorted(values:&[(i64,V)])->Self{
        fn build<V:Clone>(a:&[(i64,V)])->Link<V>{
            if a.is_empty(){return None;}
            let m=a.len()/2;
            Some(node(a[m].0,a[m].1.clone(),build(&a[..m]),build(&a[m+1..])))
        }
        Self{root:build(values)}
    }
}
pub(super) struct Iter<'a,V>{stack:Vec<&'a Node<V>>}
impl<'a,V> Iter<'a,V>{
    fn push(&mut self,mut n:Option<&'a Node<V>>){
        while let Some(v)=n{self.stack.push(v);n=v.left.as_deref();}
    }
}
impl<'a,V> Iterator for Iter<'a,V>{
    type Item=(i64,&'a V);
    fn next(&mut self)->Option<Self::Item>{
        let n=self.stack.pop()?;
        self.push(n.right.as_deref());
        Some((n.key,&n.value))
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn audit<V>(root:&Link<V>,lo:Option<i64>,hi:Option<i64>)->(u8,usize){
        let Some(n)=root else{return (0,0);};
        assert!(lo.is_none_or(|v|v<n.key)&&hi.is_none_or(|v|n.key<v));
        let (a,x)=audit(&n.left,lo,Some(n.key));
        let (b,y)=audit(&n.right,Some(n.key),hi);
        assert!(a.abs_diff(b)<=1);
        assert_eq!(n.height,1+a.max(b));assert_eq!(n.size,1+x+y);
        (n.height,n.size)
    }
    #[test]
    fn persistent_rotations_and_removals(){
        let mut a=Index::default();
        for i in 0..1024{a.insert(i,i*3);}
        audit(&a.root,None,None);
        let old=a.clone();
        let right=old.root.as_ref().unwrap().right.clone().unwrap();
        a.insert(-1,9);
        assert!(Arc::ptr_eq(&right,a.root.as_ref().unwrap().right.as_ref().unwrap()));
        for i in (0..1024).step_by(3){assert_eq!(a.remove(i),Some(i*3));audit(&a.root,None,None);}
        assert_eq!(old.len(),1024);assert_eq!(a.len(),683);
        assert!(a.iter().map(|(k,_)|k).is_sorted());
        assert_eq!(old.get(-1),None);assert_eq!(old.get(0),Some(&0));
    }
    #[test]
    fn signed_extremes_and_bulk_build(){
        let a=Index::from_sorted(&[(i64::MIN,1),(0,2),(i64::MAX,3)]);
        audit(&a.root,None,None);
        assert_eq!(a.iter().map(|(k,v)|(k,*v)).collect::<Vec<_>>(),vec![(i64::MIN,1),(0,2),(i64::MAX,3)]);
    }
}
