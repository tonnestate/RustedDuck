//! Bound strict signed-i64 expressions. No SQL coercion, volatility or
//! evaluation-order promises beyond this explicitly admitted operator set.
use crate::predicate::{Column, PredicateBlock, PredicateError};
use std::collections::BTreeMap;
use crate::types::LogicalType;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Arithmetic { Add, Subtract, Multiply }

impl Arithmetic {
    pub(crate) fn apply(self, a:i64, b:i64) -> Result<i64,PredicateError> {
        match self {
            Self::Add => a.checked_add(b),
            Self::Subtract => a.checked_sub(b),
            Self::Multiply => a.checked_mul(b),
        }.ok_or(PredicateError::ArithmeticOverflow)
    }
}

#[derive(Clone, Debug)]
pub enum Expression {
    Column(usize),
    Literal(Option<i64>),
    Cast{input:Box<Expression>,target:LogicalType,try_cast:bool},
    Binary { op: Arithmetic, left: Box<Expression>, right: Box<Expression> },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Node {
    Column(usize),
    Literal(Option<i64>),
    Binary(Arithmetic,usize,usize),
    Cast(usize,LogicalType,bool),
}

/// A topologically ordered, bound expression DAG. Identical subexpressions
/// share one evaluation. No reassociation or cancellation across checked
/// operations: overflow is observable.
pub struct ExpressionProgram {
    width:usize,
    nodes:Vec<Node>,
    outputs:Vec<usize>,
}

impl ExpressionProgram {
    pub fn compile(width:usize, expressions:&[Expression]) -> Result<Self,PredicateError> {
        enum Task<'a> { Visit(&'a Expression), Binary(Arithmetic),Cast(LogicalType,bool) }
        let mut nodes=Vec::new();
        let mut intern=BTreeMap::<Node,usize>::new();
        let mut outputs=Vec::with_capacity(expressions.len());
        for expression in expressions {
            let mut work=vec![Task::Visit(expression)];
            let mut stack=Vec::new();
            while let Some(task)=work.pop() {
                let node=match task {
                    Task::Visit(Expression::Column(i)) => {
                        if *i>=width { return Err(PredicateError::MissingColumn(*i)); }
                        Node::Column(*i)
                    }
                    Task::Visit(Expression::Literal(v)) => Node::Literal(*v),
                    Task::Visit(Expression::Cast{input,target,try_cast})=>{
                        work.push(Task::Cast(*target,*try_cast));work.push(Task::Visit(input.as_ref()));continue;
                    }
                    Task::Cast(t,b)=>Node::Cast(stack.pop().expect("cast operand"),t,b),
                    Task::Visit(Expression::Binary {op,left,right}) => {
                        work.push(Task::Binary(*op));
                        work.push(Task::Visit(right.as_ref()));
                        work.push(Task::Visit(left.as_ref()));
                        continue;
                    }
                    Task::Binary(op) => {
                        let b=stack.pop().expect("right operand");
                        let a=stack.pop().expect("left operand");
                        Node::Binary(op,a,b)
                    }
                };
                let idx=*intern.entry(node).or_insert_with(|| {
                    let idx=nodes.len();
                    nodes.push(node);
                    idx
                });
                stack.push(idx);
            }
            outputs.push(stack.pop().expect("expression root"));
        }
        Ok(Self {width,nodes,outputs})
    }

    pub fn schema_width(&self)->usize { self.width }
    pub fn output_count(&self)->usize { self.outputs.len() }
    pub fn instruction_count(&self)->usize { self.nodes.len() }

    /// Evaluate only selected rows. The caller's order and multiplicity
    /// are preserved. No arithmetic is performed on filtered-out rows.
    pub fn execute(&self, block:&PredicateBlock, rows:Option<&[usize]>) -> Result<Vec<Column>,PredicateError> {
        if block.column_count()!=self.width { return Err(PredicateError::SchemaWidth); }
        if rows.is_some_and(|r| r.iter().any(|&i| i>=block.row_count())) {
            return Err(PredicateError::InvalidRowIndex);
        }
        let len=rows.map_or(block.row_count(), |r|r.len());
        // Count uses including outputs; release dead temporaries promptly.
        let mut uses=vec![0usize;self.nodes.len()];
        for &node in &self.nodes {
            if let Node::Binary(_,a,b)=node { uses[a]+=1; uses[b]+=1; }
            if let Node::Cast(a,..)=node{uses[a]+=1;}
        }
        for &i in &self.outputs { uses[i]+=1; }
        let mut values:Vec<Option<Column>>=(0..self.nodes.len()).map(|_|None).collect();
        for (i,&node) in self.nodes.iter().enumerate() {
            let value=match node {
                Node::Column(c) => {
                    let input=block.column(c).expect("bound column");
                    match rows { Some(r)=>input.take(r)?, None=>input.clone() }
                }
                Node::Literal(v)=>Column::constant(v,len),
                Node::Cast(a,t,try_cast)=>{
                    let result=t.cast(values[a].as_ref().expect("live cast"),try_cast)?;
                    uses[a]-=1;if uses[a]==0{values[a]=None;}
                    result
                }
                Node::Binary(op,a,b)=>{
                    let result=values[a].as_ref().expect("live left").arithmetic(
                        values[b].as_ref().expect("live right"),op)?;
                    for operand in [a,b] {
                        uses[operand]-=1;
                        if uses[operand]==0 { values[operand]=None; }
                    }
                    result
                }
            };
            if uses[i]!=0 { values[i]=Some(value); }
        }
        let mut result=Vec::with_capacity(self.outputs.len());
        for &i in &self.outputs {
            uses[i]-=1;
            result.push(if uses[i]==0 { values[i].take().expect("live output") }
                else { values[i].as_ref().expect("live output").clone() });
        }
        Ok(result)
    }
}
