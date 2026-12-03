//! Bounded structural separation without expanding local polynomials.
//! Original SQL type and overflow certification remains in symbolic.rs.
use super::*;
mod rank;

const MAX_NODES:usize=1024;
// Bound mixed expansion independently of the final observation count.
const MAX_PAIR_WORK:usize=4096;
const MAX_TEMP_TERMS:usize=1024;
type PairTerms=BTreeMap<[usize;2],i128>;
type LinearForm=BTreeMap<usize,i128>;
const MAX_MATRIX_PRODUCTS:usize=8192;

#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
enum Node{Column(usize,usize),Literal(i128),Binary(Arithmetic,usize,usize)}

#[derive(Clone,Debug,PartialEq,Eq)]
pub(super) struct Program{nodes:Vec<Node>,roots:Vec<usize>}
impl Program{
    pub(super) fn len(&self)->usize{self.roots.len()}
    /// Exact internal observation roots, not SQL arithmetic expressions.
    /// Subtract a fixed integer origin before forming products, so large
    /// absolute BIGINT offsets need not inflate the second moments.
    pub(super) fn shifted_moments(side:usize,origins:&BTreeMap<usize,i64>,monomials:&[Vec<usize>])->Result<Self,QueryError>{
        let mut dag=Dag::default();
        let mut roots=Vec::new();
        let one=dag.node(Node::Literal(1))?;
        for term in monomials{
            let mut root=one;
            for lane in term{
                let c=dag.node(Node::Column(side,*lane))?;
                let origin=dag.node(Node::Literal(i128::from(*origins.get(lane).ok_or(QueryError::InvalidBindings)?)))?;
                let shifted=dag.node(Node::Binary(Arithmetic::Subtract,c,origin))?;
                root=dag.multiply_local(root,shifted,one)?;
            }
            roots.push(root);
        }
        Ok(Self{nodes:dag.nodes,roots})
    }
    /// Reuse structural DAG sharing while lowering every local root
    /// into a certified polynomial of the common affine block index.
    pub(super) fn affine_polynomials(&self,block:&PredicateBlock)->Option<Vec<super::AffinePolynomial>>{
        let mut values:Vec<super::AffinePolynomial>=Vec::with_capacity(self.nodes.len());
        for &node in &self.nodes{
            let p=match node{
                Node::Column(_,c)=>super::AffinePolynomial::column(block,c)?,
                Node::Literal(v)=>super::AffinePolynomial::literal(v)?,
                Node::Binary(op,a,b)=>values.get(a)?.combine(op,values.get(b)?)?,
            };
            values.push(p);
        }
        self.roots.iter().map(|&r|values.get(r).cloned()).collect()
    }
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
    // Expand only linear combinations of existing local DAG roots.
    // Products of two nonliteral expressions remain opaque basis nodes.
    // This recovers coefficients hidden by earlier regrouping without
    // expanding the underlying nonlinear polynomials.
    fn linear_form(&self,id:usize,one:usize,memo:&mut BTreeMap<usize,LinearForm>)->Option<LinearForm>{
        if let Some(v)=memo.get(&id){return Some(v.clone());}
        let mut form=LinearForm::new();
        match self.nodes[id]{
            Node::Literal(v)=>{if v!=0{form.insert(one,v);}}
            Node::Binary(op,a,b) if op!=Arithmetic::Multiply=>{
                form=self.linear_form(a,one,memo)?;
                let rhs=self.linear_form(b,one,memo)?;
                Self::add_scaled(&mut form,&rhs,if op==Arithmetic::Subtract{-1}else{1})?;
            }
            Node::Binary(Arithmetic::Multiply,a,b)=>{
                let scaled=match (self.nodes[a],self.nodes[b]){
                    (Node::Literal(c),_)=>Some((c,b)),
                    (_,Node::Literal(c))=>Some((c,a)),
                    _=>None,
                };
                if let Some((c,root))=scaled{
                    Self::add_scaled(&mut form,&self.linear_form(root,one,memo)?,c)?;
                }else{form.insert(id,1);}
            }
            _=>{form.insert(id,1);}
        }
        memo.insert(id,form.clone());Some(form)
    }
    fn add_scaled(out:&mut LinearForm,input:&LinearForm,scale:i128)->Option<()>{
        for (&root,&c) in input{
            let v=out.get(&root).copied().unwrap_or(0).checked_add(c.checked_mul(scale)?)?;
            if v==0{out.remove(&root);}else{out.insert(root,v);}
            if out.len()>rank::MAX_DIM{return None;}
        }
        Some(())
    }
    fn weighted_root(&mut self,roots:&[usize],coeffs:impl Iterator<Item=i128>)->Result<usize,QueryError>{
        let mut nodes=Vec::new();
        for (&root,c) in roots.iter().zip(coeffs){
            if c==0{continue;}
            if c==1{nodes.push(root);}
            else{
                let scale=self.node(Node::Literal(c))?;
                nodes.push(self.node(Node::Binary(Arithmetic::Multiply,root,scale))?);
            }
        }
        if nodes.is_empty(){return self.node(Node::Literal(0));}
        while nodes.len()>1{
            let mut next=Vec::with_capacity((nodes.len()+1)/2);
            for p in nodes.chunks(2){
                next.push(if p.len()==2{self.node(Node::Binary(Arithmetic::Add,p[0],p[1]))?}else{p[0]});
            }
            nodes=next;
        }
        Ok(nodes[0])
    }
    fn rank_reduce(&mut self,terms:&PairTerms,one:usize)->Option<PairTerms>{
        if terms.len()<2{return None;}
        let mut memo=BTreeMap::new();let mut basis=[BTreeSet::new(),BTreeSet::new()];
        let mut forms=Vec::new();let mut work=0usize;
        for (pair,&c) in terms{
            let a=self.linear_form(pair[0],one,&mut memo)?;
            let b=self.linear_form(pair[1],one,&mut memo)?;
            basis[0].extend(a.keys().copied());basis[1].extend(b.keys().copied());
            if basis.iter().any(|s|s.len()>rank::MAX_DIM){return None;}
            work=work.checked_add(a.len().checked_mul(b.len())?)?;
            if work>MAX_MATRIX_PRODUCTS{return None;}
            forms.push((a,b,c));
        }
        let [a,b]=basis.map(|s|s.into_iter().collect::<Vec<_>>());
        if a.is_empty()||b.is_empty(){return Some(PairTerms::new());}
        let mut matrix=vec![vec![0i128;b.len()];a.len()];
        for (x,y,c) in forms{for (i,ci) in &x{for (j,cj) in &y{
            let i=a.binary_search(i).ok()?;let j=b.binary_search(j).ok()?;
            let delta=c.checked_mul(*ci)?.checked_mul(*cj)?;
            matrix[i][j]=matrix[i][j].checked_add(delta)?;
        }}}
        let (u,v)=rank::factor(&matrix)?;
        let r=v.len();
        if r>=terms.len(){return None;}
        // Require fewer contractions without increasing total observed
        // roots. This is a conservative structural cost heuristic.
        let old_roots=(0..2).map(|s|terms.keys().map(|p|p[s]).collect::<BTreeSet<_>>().len()).sum::<usize>();
        if 2*r>old_roots{return None;}
        let mut out=PairTerms::new();
        for k in 0..r{
            let left=self.weighted_root(&a,u.iter().map(|row|row[k])).ok()?;
            let right=self.weighted_root(&b,v[k].iter().copied()).ok()?;
            Self::put(&mut out,[left,right],1).ok()?;
        }
        if out.len()<terms.len(){Some(out)}else{None}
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
    let mut separated=dag.separate(root,one)?;
    // Final bounded rank discovery is optional and transactional.
    // The original program stays available if compilation/certificate
    // arithmetic fails. Original SQL guards live outside this DAG.
    let mut trial=dag.clone();
    if let Some(reduced)=trial.rank_reduce(&separated,one){
        dag=trial;separated=reduced;
    }
    let roots=[0,1].map(|s|separated.keys().map(|p|p[s]).collect::<BTreeSet<_>>().into_iter().collect::<Vec<_>>());
    let programs=[dag.program(0,&roots[0])?,dag.program(1,&roots[1])?];
    let terms=separated.into_iter().map(|(p,coefficient)|Term{
        coefficient,indices:[0,1].map(|s|roots[s].binary_search(&p[s]).expect("bound root"))
    }).collect();
    Ok((programs,terms))
}

// Multiway structural separation reuses the same interned local DAG,
// checked evaluator and observation program as the two-input compiler.
// A separated term has one local root per input and a scalar coefficient.
type MultiRoots=BTreeMap<Vec<usize>,i128>;

// Shared attempt budget for the complete expression.
const MAX_INTERFACE_ATTEMPTS:usize=64;
struct InterfaceReduction{remaining:usize,applied:bool}
impl InterfaceReduction{
    fn disabled()->Self{Self{remaining:0,applied:false}}
}
struct MultiDag{
    dag:Dag,
    axes:usize,
    memo:BTreeMap<usize,MultiRoots>,
    work:usize,
}
impl MultiDag{
    fn put(out:&mut MultiRoots,key:Vec<usize>,c:i128)->Result<(),QueryError>{
        let c=out.get(&key).copied().unwrap_or(0).checked_add(c)
            .ok_or(QueryError::UncertifiedExpression)?;
        if c==0{out.remove(&key);}else{out.insert(key,c);}
        if out.len()>MAX_TEMP_TERMS{return Err(QueryError::InputFactorLimit);}
        Ok(())
    }

    // Merge terms that agree on every axis except one. The exceptional
    // local coordinate becomes a balanced weighted observation DAG.
    // In particular a product of independent local sums never expands.
    fn regroup_axis(dag:&mut Dag,terms:&MultiRoots,axis:usize,one:usize)
        ->Result<MultiRoots,QueryError>
    {
        let mut groups=BTreeMap::<Vec<usize>,Vec<(usize,i128)>>::new();
        for (roots,&c) in terms{
            let mut key=roots.clone();key[axis]=one;
            groups.entry(key).or_default().push((roots[axis],c));
        }
        if groups.len()>=terms.len(){return Ok(terms.clone());}
        let mut out=MultiRoots::new();
        for (mut key,group) in groups{
            if group.len()==1{
                let (root,c)=group[0];key[axis]=root;Self::put(&mut out,key,c)?;
            }else{
                let roots:Vec<_>=group.iter().map(|p|p.0).collect();
                key[axis]=dag.weighted_root(&roots,group.iter().map(|p|p.1))?;
                Self::put(&mut out,key,1)?;
            }
        }
        Ok(out)
    }

    // Construct the exact local interface from the downstream contexts.
    // For context q, its required function is sum_j M[q,j] * f_j.
    // Factor M=UV and observe only sum_j V[k,j] * f_j. Nonlinear local
    // subgraphs remain opaque, so no high-degree expansion is required.
    fn eliminate_axis(dag:&mut Dag,terms:&MultiRoots,axis:usize,one:usize)
        ->Option<MultiRoots>
    {
        let old_roots:Vec<_>=terms.keys().map(|p|p[axis]).collect::<BTreeSet<_>>()
            .into_iter().collect();
        if old_roots.len()<2||old_roots.len()>rank::MAX_DIM{return None;}
        let old_nodes=dag.program(axis,&old_roots).ok()?.nodes.len();
        let mut memo=BTreeMap::new();let mut basis=BTreeSet::new();
        let mut forms=BTreeMap::new();
        for &root in &old_roots{
            let form=dag.linear_form(root,one,&mut memo)?;
            basis.extend(form.keys().copied());
            if basis.len()>rank::MAX_DIM{return None;}
            forms.insert(root,form);
        }
        let basis:Vec<_>=basis.into_iter().collect();
        if basis.is_empty(){return Some(MultiRoots::new());}
        let mut contexts=BTreeMap::<Vec<usize>,Vec<i128>>::new();
        let mut work=0usize;
        for (roots,&c) in terms{
            let mut context=roots.clone();context[axis]=one;
            let row=contexts.entry(context).or_insert_with(||vec![0;basis.len()]);
            let form=forms.get(&roots[axis])?;
            work=work.checked_add(form.len())?;
            if work>MAX_MATRIX_PRODUCTS{return None;}
            for (root,&v) in form{
                let j=basis.binary_search(root).ok()?;
                row[j]=row[j].checked_add(c.checked_mul(v)?)?;
            }
            if contexts.len()>rank::MAX_DIM{return None;}
        }
        let (keys,matrix):(Vec<_>,Vec<_>)=contexts.into_iter().unzip();
        let (u,v)=rank::factor(&matrix)?;
        let reduced_rank=v.len();
        if reduced_rank>=old_roots.len(){return None;}
        let mut roots=Vec::with_capacity(reduced_rank);
        for row in &v{roots.push(dag.weighted_root(&basis,row.iter().copied()).ok()?);}
        let mut out=MultiRoots::new();
        for (context,row) in keys.into_iter().zip(u){
            for (k,c) in row.into_iter().enumerate(){
                if c==0{continue;}
                let mut key=context.clone();key[axis]=roots[k];
                Self::put(&mut out,key,c).ok()?;
            }
        }
        // Reject a reduction that grows the actual executable local DAG
        // or the global sparse contraction. Count only live roots/nodes.
        let new_roots:Vec<_>=out.keys().map(|p|p[axis]).collect::<BTreeSet<_>>()
            .into_iter().collect();
        let new_nodes=dag.program(axis,&new_roots).ok()?.nodes.len();
        if new_roots.len()>=old_roots.len()||new_nodes>old_nodes||out.len()>terms.len(){return None;}
        Some(out)
    }

    // Each accepted axis rewrite strictly reduces its observation
    // count, never grows its live DAG or sparse term count, and cannot
    // introduce roots on other axes. Revisit earlier axes when later
    // rewrites change their downstream contexts. Bound rejected attempts.
    fn close_interfaces(dag:&mut Dag,terms:&mut MultiRoots,axes:usize,one:usize,
        reduction:&mut InterfaceReduction)
    {
        while reduction.remaining>0&&!terms.is_empty(){
            let mut changed=false;
            for axis in 0..axes{
                if reduction.remaining==0||terms.is_empty(){break;}
                let mut roots=terms.keys().map(|p|p[axis]);
                let Some(first)=roots.next()else{break;};
                if !roots.any(|root|root!=first){continue;}
                reduction.remaining-=1;
                let mut trial=dag.clone();
                if let Some(reduced)=Self::eliminate_axis(&mut trial,terms,axis,one){
                    *dag=trial;*terms=reduced;
                    changed=true;reduction.applied=true;
                }
            }
            if !changed{break;}
        }
    }

    #[cfg(test)]
    fn separate(&mut self,id:usize,one:usize)->Result<MultiRoots,QueryError>{
        self.separate_with_reduction(id,one,&mut InterfaceReduction::disabled())
    }
    fn separate_with_reduction(&mut self,id:usize,one:usize,reduction:&mut InterfaceReduction)
        ->Result<MultiRoots,QueryError>
    {
        if let Some(terms)=self.memo.get(&id){return Ok(terms.clone());}
        let mask=self.dag.masks[id];
        let mut out=MultiRoots::new();
        if mask.count_ones()<=1{
            // Preserve a whole local subtree, irrespective of formal
            // degree. Constants are assigned to the first coordinate.
            if !matches!(self.dag.nodes[id],Node::Literal(0)){
                let mut roots=vec![one;self.axes];
                let axis=if mask==0{0}else{mask.trailing_zeros() as usize};
                roots[axis]=id;out.insert(roots,1);
            }
        }else{
            let Node::Binary(op,a,b)=self.dag.nodes[id]else{return Err(QueryError::InvalidBindings);};
            let left=self.separate_with_reduction(a,one,reduction)?;
            let right=self.separate_with_reduction(b,one,reduction)?;
            match op{
                Arithmetic::Add|Arithmetic::Subtract=>{
                    out=left;
                    for (roots,c) in right{
                        let c=if op==Arithmetic::Subtract{c.checked_neg()
                            .ok_or(QueryError::UncertifiedExpression)?}else{c};
                        Self::put(&mut out,roots,c)?;
                    }
                }
                Arithmetic::Multiply=>{
                    let same=a==b;
                    let count=if same{left.len().checked_mul(left.len()+1).map(|n|n/2)}
                        else{left.len().checked_mul(right.len())}.ok_or(QueryError::InputFactorLimit)?;
                    self.work=self.work.checked_add(count).ok_or(QueryError::InputFactorLimit)?;
                    if self.work>MAX_PAIR_WORK{return Err(QueryError::InputFactorLimit);}
                    for (i,(x,c)) in left.iter().enumerate(){
                        for (j,(y,d)) in right.iter().enumerate(){
                            if same&&j<i{continue;}
                            let roots=x.iter().zip(y).map(|(&x,&y)|self.dag.multiply_local(x,y,one))
                                .collect::<Result<Vec<_>,_>>()?;
                            let c=c.checked_mul(*d).and_then(|v|
                                if same&&i!=j{v.checked_mul(2)}else{Some(v)})
                                .ok_or(QueryError::UncertifiedExpression)?;
                            Self::put(&mut out,roots,c)?;
                        }
                    }
                }
            }
        }
        // A bounded pass over axes. A failed speculative regrouping
        // does not consume any node capacity of the retained DAG.
        for axis in 0..self.axes{
            if out.len()<2{break;}
            let mut trial=self.dag.clone();
            if let Ok(reduced)=Self::regroup_axis(&mut trial,&out,axis,one){
                if reduced.len()<out.len(){self.dag=trial;out=reduced;}
            }
        }
        // Reduce intermediate interfaces before their parents form
        // mixed products. Every rewrite is an identity of local
        // functions, not a product-of-sums approximation.
        if mask.count_ones()>1{
            Self::close_interfaces(&mut self.dag,&mut out,self.axes,one,reduction);
        }
        if out.len()>MAX_TERMS{return Err(QueryError::InputFactorLimit);}
        self.memo.insert(id,out.clone());Ok(out)
    }
}

/// Compile an exact multi-axis sum of products of local DAG observations.
/// No polynomial expansion is required for a successfully separated plan.
pub(super) fn compile_multi(e:&Scalar,types:&[Vec<LogicalType>],
    bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>)
    ->Result<(Vec<Program>,Vec<(i128,Vec<usize>)>),DatabaseError>
{
    compile_multi_with_elimination(e,types,bind,false).map(|(p,t,_)|(p,t))
}

pub(super) fn compile_multi_with_elimination(e:&Scalar,types:&[Vec<LogicalType>],
    bind:&impl Fn(&Name)->Result<ColumnRef,DatabaseError>,eliminate:bool)
    ->Result<(Vec<Program>,Vec<(i128,Vec<usize>)>,bool),DatabaseError>
{
    if !(3..=8).contains(&types.len()){return Err(QueryError::InvalidBindings.into());}
    let mut compiler=MultiDag{dag:Dag::default(),axes:types.len(),memo:BTreeMap::new(),work:0};
    let root=compiler.dag.bind(e,types,bind)?;
    let one=compiler.dag.node(Node::Literal(1))?;
    // Reserve sixteen of the shared attempts for the final output
    // interface even when intermediate nodes exhaust their allowance.
    const FINAL_ATTEMPTS:usize=16;
    let mut reduction=if eliminate{
        InterfaceReduction{remaining:MAX_INTERFACE_ATTEMPTS-FINAL_ATTEMPTS,applied:false}
    }else{InterfaceReduction::disabled()};
    let mut terms=compiler.separate_with_reduction(root,one,&mut reduction)?;
    if eliminate{
        reduction.remaining+=FINAL_ATTEMPTS;
        MultiDag::close_interfaces(&mut compiler.dag,&mut terms,types.len(),one,&mut reduction);
    }
    let eliminated=reduction.applied;
    // Backward observation selection: only roots used by the final
    // separated interface, and their reachable local nodes, are kept.
    let roots:Vec<Vec<usize>>=(0..types.len()).map(|s|
        terms.keys().map(|p|p[s]).collect::<BTreeSet<_>>().into_iter().collect()).collect();
    let programs=roots.iter().enumerate().map(|(s,r)|compiler.dag.program(s,r))
        .collect::<Result<Vec<_>,_>>()?;
    let terms=terms.into_iter().map(|(p,c)|(c,p.iter().enumerate().map(|(s,id)|
        roots[s].binary_search(id).expect("bound multiway root")).collect())).collect();
    Ok((programs,terms,eliminated))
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
    fn later_axis_unlocks_earlier_interface(){
        let mut dag=Dag::default();
        let one=dag.node(Node::Literal(1)).unwrap();
        let zero=dag.node(Node::Literal(0)).unwrap();
        let x=dag.node(Node::Column(0,0)).unwrap();
        let w=dag.node(Node::Column(0,1)).unwrap();
        let plus=dag.node(Node::Binary(Arithmetic::Add,x,w)).unwrap();
        let minus=dag.node(Node::Binary(Arithmetic::Subtract,x,w)).unwrap();
        let y=dag.node(Node::Column(1,0)).unwrap();
        let same=dag.node(Node::Binary(Arithmetic::Add,y,zero)).unwrap();
        let z=dag.node(Node::Column(2,0)).unwrap();
        let mut terms=MultiRoots::from([(vec![plus,y,z],1),(vec![minus,same,z],1)]);
        // Axis zero is full rank until axis one's equal functions
        // have been identified. No numerical data is used.
        assert!(MultiDag::eliminate_axis(&mut dag.clone(),&terms,0,one).is_none());
        let mut reduction=InterfaceReduction{remaining:8,applied:false};
        MultiDag::close_interfaces(&mut dag,&mut terms,3,one,&mut reduction);
        assert!(reduction.applied);
        assert_eq!(terms.len(),1);
        let (roots,&coefficient)=terms.iter().next().unwrap();
        assert_eq!(roots[1],y);
        assert_eq!(roots[2],z);
        for a in -3i128..=3{for b in -3i128..=3{
            assert_eq!(coefficient*evaluate(&dag,roots[0],&[a,b],&[0,0]),2*a);
        }}
        assert!(reduction.remaining<8);
    }

    #[test]
    fn intermediate_reduction_precedes_parent_mixed_square(){
        let mut dag=Dag::default();
        let one=dag.node(Node::Literal(1)).unwrap();
        let zero=dag.node(Node::Literal(0)).unwrap();
        let x=dag.node(Node::Column(0,0)).unwrap();
        let w=dag.node(Node::Column(0,1)).unwrap();
        let plus=dag.node(Node::Binary(Arithmetic::Add,x,w)).unwrap();
        let minus=dag.node(Node::Binary(Arithmetic::Subtract,x,w)).unwrap();
        let y=dag.node(Node::Column(1,0)).unwrap();
        let same=dag.node(Node::Binary(Arithmetic::Add,y,zero)).unwrap();
        let a=dag.node(Node::Binary(Arithmetic::Multiply,plus,y)).unwrap();
        let b=dag.node(Node::Binary(Arithmetic::Multiply,minus,same)).unwrap();
        let sum=dag.node(Node::Binary(Arithmetic::Add,a,b)).unwrap();
        let square=dag.node(Node::Binary(Arithmetic::Multiply,sum,sum)).unwrap();
        let mut baseline=MultiDag{dag:dag.clone(),axes:3,memo:BTreeMap::new(),work:0};
        baseline.separate(square,one).unwrap();
        let mut optimized=MultiDag{dag,axes:3,memo:BTreeMap::new(),work:0};
        let mut reduction=InterfaceReduction{remaining:64,applied:false};
        let terms=optimized.separate_with_reduction(square,one,&mut reduction).unwrap();
        assert!(reduction.applied);
        assert_eq!(optimized.memo[&sum].len(),1);
        assert_eq!(terms.len(),1);
        assert_eq!(baseline.work,5);
        assert_eq!(optimized.work,3);
        for x in -2i128..=2{for w in -2i128..=2{for y in -2i128..=2{
            let input=[x,w];let other=[y,0];
            let actual:i128=terms.iter().map(|(p,&c)|p.iter().fold(c,|v,&id|
                v*evaluate(&optimized.dag,id,&input,&other))).sum();
            assert_eq!(actual,evaluate(&optimized.dag,square,&input,&other));
        }}}
    }

    #[test]
    fn interface_attempt_budget_is_shared_and_exhaustible(){
        let mut dag=Dag::default();
        let one=dag.node(Node::Literal(1)).unwrap();
        let x=dag.node(Node::Column(0,0)).unwrap();
        let w=dag.node(Node::Column(0,1)).unwrap();
        let y=dag.node(Node::Column(1,0)).unwrap();
        let z=dag.node(Node::Column(1,1)).unwrap();
        let mut terms=MultiRoots::from([(vec![x,y,one],1),(vec![w,z,one],1)]);
        let original=terms.clone();
        let mut reduction=InterfaceReduction{remaining:1,applied:false};
        MultiDag::close_interfaces(&mut dag,&mut terms,3,one,&mut reduction);
        assert_eq!(reduction.remaining,0);
        assert!(!reduction.applied);
        assert_eq!(terms,original);
        MultiDag::close_interfaces(&mut dag,&mut terms,3,one,&mut reduction);
        assert_eq!(terms,original);
    }

    #[test]
    fn eliminate_observations_before_local_program_construction(){
        let mut dag=Dag::default();
        let one=dag.node(Node::Literal(1)).unwrap();
        let x=dag.node(Node::Column(0,0)).unwrap();
        let two=dag.node(Node::Literal(2)).unwrap();
        let three=dag.node(Node::Literal(3)).unwrap();
        let a=dag.node(Node::Binary(Arithmetic::Multiply,x,two)).unwrap();
        let b=dag.node(Node::Binary(Arithmetic::Multiply,x,three)).unwrap();
        let y=dag.node(Node::Column(1,0)).unwrap();
        let z=dag.node(Node::Column(2,0)).unwrap();
        let terms=MultiRoots::from([(vec![a,y,one],1),(vec![b,one,z],1)]);
        let old=dag.program(0,&[a,b]).unwrap();
        let reduced=MultiDag::eliminate_axis(&mut dag,&terms,0,one).unwrap();
        assert_eq!(reduced,MultiRoots::from([(vec![x,y,one],2),(vec![x,one,z],3)]));
        let new=dag.program(0,&[x]).unwrap();
        assert_eq!((old.len(),new.len()),(2,1));
        assert_eq!((old.nodes.len(),new.nodes.len()),(5,1));
    }
    #[test]
    fn eliminate_zero_interface_keeps_no_value_roots(){
        let mut dag=Dag::default();
        let one=dag.node(Node::Literal(1)).unwrap();
        let x=dag.node(Node::Column(0,0)).unwrap();
        let y=dag.node(Node::Column(1,0)).unwrap();
        let zero=dag.node(Node::Binary(Arithmetic::Subtract,x,x)).unwrap();
        let two=dag.node(Node::Literal(2)).unwrap();
        let zero2=dag.node(Node::Binary(Arithmetic::Multiply,zero,two)).unwrap();
        let z=dag.node(Node::Column(2,0)).unwrap();
        let terms=MultiRoots::from([(vec![zero,y,one],1),(vec![zero2,one,z],1)]);
        assert!(MultiDag::eliminate_axis(&mut dag,&terms,0,one).unwrap().is_empty());
    }
    #[test]
    fn multiway_repeated_squaring_preserves_local_dag(){
        let mut m=MultiDag{dag:Dag::default(),axes:3,memo:BTreeMap::new(),work:0};
        let one=m.dag.node(Node::Literal(1)).unwrap();
        let mut local=Vec::new();
        for axis in 0..3{
            let mut root=m.dag.node(Node::Column(axis,0)).unwrap();
            for _ in 0..20{
                root=m.dag.node(Node::Binary(Arithmetic::Multiply,root,root)).unwrap();
            }
            local.push(root);
        }
        let ab=m.dag.node(Node::Binary(Arithmetic::Multiply,local[0],local[1])).unwrap();
        let abc=m.dag.node(Node::Binary(Arithmetic::Multiply,ab,local[2])).unwrap();
        let terms=m.separate(abc,one).unwrap();
        assert_eq!(terms.len(),1);
        assert_eq!(terms.get(&local),Some(&1));
        for axis in 0..3{
            let p=m.dag.program(axis,&[local[axis]]).unwrap();
            assert_eq!(p.nodes.len(),21);
            assert_eq!(p.len(),1);
        }
        assert_eq!(m.work,2);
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
    fn rank_reduces_distinct_local_linear_combinations(){
        let mut dag=Dag::default();
        let x=dag.node(Node::Column(0,0)).unwrap();
        let z=dag.node(Node::Column(0,1)).unwrap();
        let y=dag.node(Node::Column(1,0)).unwrap();
        let w=dag.node(Node::Column(1,1)).unwrap();
        let one=dag.node(Node::Literal(1)).unwrap();
        let a=dag.node(Node::Binary(Arithmetic::Add,x,z)).unwrap();
        let b=dag.node(Node::Binary(Arithmetic::Add,y,w)).unwrap();
        let terms=PairTerms::from([([x,y],1),([z,w],1),([a,b],1)]);
        let reduced=dag.rank_reduce(&terms,one).unwrap();
        assert_eq!(reduced.len(),2);
        // No equal root pair exists in the source representation.
        for x in [-2,0,3]{for z in [-1,2]{for y in [-3,1]{for w in [-2,4]{
            let (l,r)=([x,z],[y,w]);
            let calc=|t:&PairTerms|t.iter().map(|(p,c)|*c*evaluate(&dag,p[0],&l,&r)*evaluate(&dag,p[1],&l,&r)).sum::<i128>();
            assert_eq!(calc(&terms),calc(&reduced));
        }}}}
        let cancel=PairTerms::from([([x,y],1),([z,y],1),([a,y],-1)]);
        assert!(dag.rank_reduce(&cancel,one).unwrap().is_empty());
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
