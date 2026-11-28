//! Bounded structural separation without expanding local polynomials.
//! Original SQL type and overflow certification remains in symbolic.rs.
use super::*;

const MAX_NODES:usize=1024;
// Bound mixed expansion independently of the final observation count.
const MAX_PAIR_WORK:usize=4096;
const MAX_TEMP_TERMS:usize=1024;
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
#[derive(Clone,Default)]
struct Dag{
    nodes:Vec<Node>,masks:Vec<u8>,intern:BTreeMap<Node,usize>,
    separated:BTreeMap<usize,PairTerms>,
    pair_work:usize,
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
        if out.len()>MAX_TEMP_TERMS{return Err(QueryError::InputFactorLimit);}
        Ok(())
    }
    fn multiply_local(&mut self,a:usize,b:usize,one:usize)->Result<usize,QueryError>{
        if a==one{return Ok(b);}
        if b==one{return Ok(a);}
        self.node(Node::Binary(Arithmetic::Multiply,a,b))
    }
    // Factor a sparse coefficient matrix along the cheaper axis.
    // For a fixed local root, sum all opposite roots with their exact
    // coefficients as one local DAG. No division or numerical rank test.
    fn regroup(&mut self,terms:&PairTerms)->Result<PairTerms,QueryError>{
        let distinct=[0,1].map(|s|terms.keys().map(|p|p[s]).collect::<BTreeSet<_>>().len());
        let side=if distinct[0]<=distinct[1]{0}else{1};
        if distinct[side]>=terms.len(){return Ok(terms.clone());}
        let mut groups=BTreeMap::<usize,Vec<(usize,i128)>>::new();
        for (p,&c) in terms{groups.entry(p[side]).or_default().push((p[1-side],c));}
        let mut out=PairTerms::new();
        for (root,group) in groups{
            // Preserve singleton coefficients outside the local program.
            if group.len()==1{
                let (other,c)=group[0];let mut pair=[root;2];pair[1-side]=other;
                Self::put(&mut out,pair,c)?;continue;
            }
            let mut work=Vec::with_capacity(group.len());
            for (other,c) in group{
                let node=if c==1{other}else{
                    let scalar=self.node(Node::Literal(c))?;
                    self.node(Node::Binary(Arithmetic::Multiply,scalar,other))?
                };
                work.push(node);
            }
            // Balanced reductions avoid manufacturing a long serial chain.
            while work.len()>1{
                let mut next=Vec::with_capacity((work.len()+1)/2);
                for chunk in work.chunks(2){
                    next.push(if chunk.len()==2{self.node(Node::Binary(Arithmetic::Add,chunk[0],chunk[1]))?}else{chunk[0]});
                }
                work=next;
            }
            let mut pair=[root;2];pair[1-side]=work[0];
            Self::put(&mut out,pair,1)?;
        }
        Ok(out)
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
                    // Compose separated factors directly, without
                    // expanding their local arithmetic subgraphs.
                    let same=a==b;
                    let count=if same{
                        left.len().checked_mul(left.len()+1).map(|n|n/2)
                    }else{left.len().checked_mul(right.len())}.ok_or(QueryError::InputFactorLimit)?;
                    self.pair_work=self.pair_work.checked_add(count).ok_or(QueryError::InputFactorLimit)?;
                    if self.pair_work>MAX_PAIR_WORK{return Err(QueryError::InputFactorLimit);}
                    for (i,(a,ca)) in left.iter().enumerate(){
                        for (j,(b,cb)) in right.iter().enumerate(){
                            if same&&j<i{continue;}
                            let pair=[self.multiply_local(a[0],b[0],one)?,self.multiply_local(a[1],b[1],one)?];
                            let c=ca.checked_mul(*cb).and_then(|v|if same&&i!=j{v.checked_mul(2)}else{Some(v)})
                                .ok_or(QueryError::UncertifiedExpression)?;
                            Self::put(&mut out,pair,c)?;
                        }
                    }
                }
            }
        }
        // Try exact factor regrouping transactionally: a failed attempt
        // must not consume the DAG budget of the existing representation.
        if out.len()>1{
            let distinct=[0,1].map(|s|out.keys().map(|p|p[s]).collect::<BTreeSet<_>>().len());
            if distinct[0].min(distinct[1])<out.len(){
                let mut trial=self.clone();
                if let Ok(reduced)=trial.regroup(&out){
                    if reduced.len()<out.len(){*self=trial;out=reduced;}
                }
            }
        }
        if out.len()>MAX_TERMS{return Err(QueryError::InputFactorLimit);}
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
    fn evaluate(dag:&Dag,id:usize,x:&[i128;2],y:&[i128;2])->i128{
        match dag.nodes[id]{
            Node::Literal(v)=>v,
            Node::Column(0,c)=>x[c],
            Node::Column(1,c)=>y[c],
            Node::Binary(op,a,b)=>arithmetic(op,evaluate(dag,a,x,y),evaluate(dag,b,x,y)).unwrap(),
            _=>panic!("invalid column"),
        }
    }
    #[test]
    fn mixed_squares_share_pairs_and_keep_local_subgraphs(){
        let mut dag=Dag::default();
        let x=dag.node(Node::Column(0,0)).unwrap();
        let z=dag.node(Node::Column(0,1)).unwrap();
        let y=dag.node(Node::Column(1,0)).unwrap();
        let w=dag.node(Node::Column(1,1)).unwrap();
        let one=dag.node(Node::Literal(1)).unwrap();
        let mut high=x;
        for _ in 0..4{high=dag.node(Node::Binary(Arithmetic::Multiply,high,high)).unwrap();}
        let a=dag.node(Node::Binary(Arithmetic::Multiply,high,y)).unwrap();
        let b=dag.node(Node::Binary(Arithmetic::Multiply,z,w)).unwrap();
        let sum=dag.node(Node::Binary(Arithmetic::Subtract,a,b)).unwrap();
        let root=dag.node(Node::Binary(Arithmetic::Multiply,sum,sum)).unwrap();
        let terms=dag.separate(root,one).unwrap();
        assert_eq!(terms.len(),3);
        assert!(dag.pair_work<=5);
        for x in [-2,0,2]{for z in [-3,1]{for y in [-2,1]{for w in [-1,3]{
            let (left,right)=([x,z],[y,w]);
            let expected=evaluate(&dag,root,&left,&right);
            let actual:i128=terms.iter().map(|(p,c)|*c*evaluate(&dag,p[0],&left,&right)*evaluate(&dag,p[1],&left,&right)).sum();
            assert_eq!(actual,expected);
        }}}}
    }
    #[test]
    fn coefficient_rows_regroup_exactly(){
        let mut dag=Dag::default();
        let x=dag.node(Node::Column(0,0)).unwrap();
        let z=dag.node(Node::Column(0,1)).unwrap();
        let y=dag.node(Node::Column(1,0)).unwrap();
        let w=dag.node(Node::Column(1,1)).unwrap();
        let terms=PairTerms::from([([x,y],2),([x,w],-3),([z,y],1),([z,w],4)]);
        let reduced=dag.regroup(&terms).unwrap();
        assert_eq!(reduced.len(),2);
        for a in [-3,0,2]{for b in [-2,1,3]{
            let (left,right)=([a,b],[b,a]);
            let eval=|t:&PairTerms|t.iter().map(|(p,c)|*c*evaluate(&dag,p[0],&left,&right)*evaluate(&dag,p[1],&left,&right)).sum::<i128>();
            assert_eq!(eval(&terms),eval(&reduced));
        }}
    }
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
