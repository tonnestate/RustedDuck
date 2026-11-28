//! Bounded structural separation without expanding local polynomials.
//! Original SQL type and overflow certification remains in symbolic.rs.
use super::*;

const MAX_NODES:usize=1024;
type PairTerms=BTreeMap<[usize;2],i128>;

#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
enum Node{Column(usize,usize),Literal(i128),Binary(Arithmetic,usize,usize)}

#[derive(Clone,Debug,PartialEq,Eq)]
pub(super) struct Program{nodes:Vec<Node>,roots:Vec<usize>}
impl Program{
    pub(super) fn len(&self)->usize{self.roots.len()}
    pub(super) fn evaluate(&self,block:&PredicateBlock,row:usize,scratch:&mut Vec<Option<i128>>){
        scratch.clear();
        for &node in &self.nodes{
            let value=match node{
                Node::Column(_,c)=>block.column(c).and_then(|c|c.get(row)).map(i128::from),
                Node::Literal(v)=>Some(v),
                Node::Binary(op,a,b)=>match (scratch[a],scratch[b]){
                    (Some(a),Some(b))=>arithmetic(op,a,b).ok(),
                    _=>None,
                },
            };
            scratch.push(value);
        }
    }
    pub(super) fn values<'a>(&'a self,scratch:&'a [Option<i128>])->impl Iterator<Item=Option<i128>>+'a{
        self.roots.iter().map(|&r|scratch[r])
    }
}
#[derive(Default)]
struct Dag{
    nodes:Vec<Node>,masks:Vec<u8>,intern:BTreeMap<Node,usize>,
    separated:BTreeMap<usize,PairTerms>,
}
impl Dag{
    fn node(&mut self,mut node:Node)->Result<usize,QueryError>{
        // Commutative local arithmetic can share an exact value node.
        // The separate original SQL guard still checks each original op.
        if let Node::Binary(op,a,b)=node{
            if op!=Arithmetic::Subtract && a>b{node=Node::Binary(op,b,a);}
        }
        if let Some(&id)=self.intern.get(&node){return Ok(id);}
        if self.nodes.len()>=MAX_NODES{return Err(QueryError::InputFactorLimit);}
        let mask=match node{
            Node::Literal(_)=>0,
            Node::Column(s,_)=>1u8<<s,
            Node::Binary(_,a,b)=>self.masks[a]|self.masks[b],
        };
        let id=self.nodes.len();self.nodes.push(node);self.masks.push(mask);
        self.intern.insert(node,id);Ok(id)
    }
    fn bind(&mut self,e:&Scalar,types:&[Vec<LogicalType>],
        bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>)->Result<usize,DatabaseError>{
        Ok(match e{
            Scalar::Column(n)=>{
                let c=bind(n)?;
                self.node(Node::Column(c.relation,wide::start(&types[c.relation],c.column)))?
            }
            Scalar::Literal(Some(v))=>self.node(Node::Literal(*v as i128))?,
            Scalar::Binary(op,a,b)=>{
                let a=self.bind(a,types,bind)?;let b=self.bind(b,types,bind)?;
                self.node(Node::Binary(*op,a,b))?
            }
            _=>return Err(error("unsupported separated expression")),
        })
    }
    fn put(out:&mut PairTerms,key:[usize;2],v:i128)->Result<(),QueryError>{
        let v=out.get(&key).copied().unwrap_or(0).checked_add(v).ok_or(QueryError::UncertifiedExpression)?;
        if v==0{out.remove(&key);}else{out.insert(key,v);}
        if out.len()>MAX_TERMS{return Err(QueryError::InputFactorLimit);}
        Ok(())
    }
    fn multiply_local(&mut self,a:usize,b:usize,one:usize)->Result<usize,QueryError>{
        if a==one{return Ok(b);}
        if b==one{return Ok(a);}
        self.node(Node::Binary(Arithmetic::Multiply,a,b))
    }
    fn separate(&mut self,id:usize,one:usize)->Result<PairTerms,QueryError>{
        if let Some(terms)=self.separated.get(&id){return Ok(terms.clone());}
        let mut out=PairTerms::new();
        if self.masks[id]!=3{
            let pair=if self.masks[id]==2{[one,id]}else{[id,one]};
            out.insert(pair,1);
        }else{
            let Node::Binary(op,a,b)=self.nodes[id]else{return Err(QueryError::InvalidBindings);};
            let left=self.separate(a,one)?;let right=self.separate(b,one)?;
            match op{
                Arithmetic::Add|Arithmetic::Subtract=>{
                    // If both are single terms with a shared opposite
                    // factor, preserve the local addition/subtraction.
                    let mut combined=false;
                    if left.len()==1&&right.len()==1{
                        let (&x,&cx)=left.iter().next().expect("single term");
                        let (&y,&cy)=right.iter().next().expect("single term");
                        if cx==1&&cy==1{
                            for side in 0..2{
                                if x[1-side]==y[1-side]{
                                    let mut pair=x;
                                    pair[side]=self.node(Node::Binary(op,x[side],y[side]))?;
                                    out.insert(pair,1);combined=true;break;
                                }
                            }
                        }
                    }
                    if !combined{
                        out=left;
                        for (m,c) in right{
                            let c=if op==Arithmetic::Subtract{c.checked_neg().ok_or(QueryError::UncertifiedExpression)?}else{c};
                            Self::put(&mut out,m,c)?;
                        }
                    }
                }
                Arithmetic::Multiply=>{
                    // Keep products of rank-one factors intact. General
                    // products of sums stay with the old polynomial path.
                    if left.len()>1&&right.len()>1{return Err(QueryError::InputFactorLimit);}
                    for (a,ca) in &left{for (b,cb) in &right{
                        let pair=[self.multiply_local(a[0],b[0],one)?,self.multiply_local(a[1],b[1],one)?];
                        let c=ca.checked_mul(*cb).ok_or(QueryError::UncertifiedExpression)?;
                        Self::put(&mut out,pair,c)?;
                    }}
                }
            }
        }
        self.separated.insert(id,out.clone());Ok(out)
    }
    fn program(&self,side:usize,roots:&[usize])->Result<Program,QueryError>{
        let mut needed=BTreeSet::new();let mut stack=roots.to_vec();
        while let Some(id)=stack.pop(){
            if !needed.insert(id){continue;}
            if self.masks[id] & !(1u8<<side)!=0{return Err(QueryError::InvalidBindings);}
            if let Node::Binary(_,a,b)=self.nodes[id]{stack.push(a);stack.push(b);}
        }
        // IDs are topological: dependencies were interned first.
        let mut map=BTreeMap::new();let mut nodes=Vec::with_capacity(needed.len());
        for id in needed{
            let node=match self.nodes[id]{
                Node::Binary(op,a,b)=>Node::Binary(op,map[&a],map[&b]),
                n=>n,
            };
            map.insert(id,nodes.len());nodes.push(node);
        }
        Ok(Program{nodes,roots:roots.iter().map(|r|map[r]).collect()})
    }
}
pub(super) fn compile(e:&Scalar,types:&[Vec<LogicalType>],
    bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>)
    ->Result<([Program;2],Vec<Term>),DatabaseError>
{
    let mut dag=Dag::default();
    let root=dag.bind(e,types,bind)?;
    let one=dag.node(Node::Literal(1))?;
    let separated=dag.separate(root,one)?;
    let roots=[0,1].map(|s|separated.keys().map(|p|p[s]).collect::<BTreeSet<_>>().into_iter().collect::<Vec<_>>());
    let programs=[dag.program(0,&roots[0])?,dag.program(1,&roots[1])?];
    let terms=separated.into_iter().map(|(p,coefficient)|Term{
        coefficient,indices:[0,1].map(|s|roots[s].binary_search(&p[s]).expect("bound root"))
    }).collect();
    Ok((programs,terms))
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn recursive_rank_one_structure_does_not_expand_degree(){
        let mut dag=Dag::default();
        let x=dag.node(Node::Column(0,0)).unwrap();
        let y=dag.node(Node::Column(1,0)).unwrap();
        let one=dag.node(Node::Literal(1)).unwrap();
        let mut root=dag.node(Node::Binary(Arithmetic::Multiply,x,y)).unwrap();
        for _ in 0..20{root=dag.node(Node::Binary(Arithmetic::Multiply,root,root)).unwrap();}
        let terms=dag.separate(root,one).unwrap();
        assert_eq!(terms.len(),1);
        let pair=*terms.keys().next().unwrap();
        let a=dag.program(0,&[pair[0]]).unwrap();
        let b=dag.program(1,&[pair[1]]).unwrap();
        assert_eq!(a.nodes.len(),21);assert_eq!(b.nodes.len(),21);
    }
}
