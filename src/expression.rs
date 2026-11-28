//! Bound strict signed-i64 expressions. No SQL coercion, volatility or
//! evaluation-order promises beyond this explicitly admitted operator set.
use crate::predicate::{Column, PredicateBlock, PredicateError, TruthMask};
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
    Recode{input:Box<Expression>,source:LogicalType,target:LogicalType,try_cast:bool},
    UnsignedBinary{op:Arithmetic,left:Box<Expression>,right:Box<Expression>},
    Not(Box<Expression>),
    Logic{conjunction:bool,left:Box<Expression>,right:Box<Expression>},
    Binary { op: Arithmetic, left: Box<Expression>, right: Box<Expression> },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Node {
    Column(usize),
    Literal(Option<i64>),
    Binary(Arithmetic,usize,usize),
    Cast(usize,LogicalType,LogicalType,bool),
    UnsignedBinary(Arithmetic,usize,usize),
    Not(usize),Logic(bool,usize,usize),
}

// A DAG slot can keep its native column, truth mask, or both. Convert
// once only on demand; logical chains never expand intermediate masks.
struct RuntimeValue {column:Option<Column>,truth:Option<TruthMask>}
impl RuntimeValue {
    fn column(c:Column)->Self{Self{column:Some(c),truth:None}}
    fn truth(t:TruthMask)->Self{Self{column:None,truth:Some(t)}}
    fn ensure_truth(&mut self){
        if self.truth.is_none(){
            self.truth=Some(TruthMask::from_boolean(self.column.as_ref().expect("live value")));
        }
    }
    fn ensure_column(&mut self){
        if self.column.is_none(){
            self.column=Some(self.truth.as_ref().expect("live mask").boolean_column());
        }
    }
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
        enum Task<'a> { Visit(&'a Expression), Binary(Arithmetic),Cast(LogicalType,LogicalType,bool),UnsignedBinary(Arithmetic),Not,Logic(bool) }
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
                    Task::Visit(Expression::Not(input))=>{
                        work.push(Task::Not);work.push(Task::Visit(input.as_ref()));continue;
                    }
                    Task::Visit(Expression::Logic{conjunction,left,right})=>{
                        work.push(Task::Logic(*conjunction));
                        work.push(Task::Visit(right.as_ref()));work.push(Task::Visit(left.as_ref()));continue;
                    }
                    Task::Not=>Node::Not(stack.pop().expect("not operand")),
                    Task::Logic(and)=>{
                        let b=stack.pop().expect("right logic operand");
                        let a=stack.pop().expect("left logic operand");
                        Node::Logic(and,a,b)
                    }
                    Task::Visit(Expression::Cast{input,target,try_cast})=>{
                        work.push(Task::Cast(LogicalType::BigInt,*target,*try_cast));work.push(Task::Visit(input.as_ref()));continue;
                    }
                    Task::Visit(Expression::Recode{input,source,target,try_cast})=>{
                        work.push(Task::Cast(*source,*target,*try_cast));work.push(Task::Visit(input.as_ref()));continue;
                    }
                    Task::Cast(s,t,b)=>Node::Cast(stack.pop().expect("cast operand"),s,t,b),
                    Task::Visit(Expression::UnsignedBinary{op,left,right})=>{
                        work.push(Task::UnsignedBinary(*op));work.push(Task::Visit(right.as_ref()));
                        work.push(Task::Visit(left.as_ref()));continue;
                    }
                    Task::UnsignedBinary(op)=>{
                        let b=stack.pop().expect("right operand");let a=stack.pop().expect("left operand");
                        Node::UnsignedBinary(op,a,b)
                    }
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
            match node{
                Node::Binary(_,a,b)|Node::UnsignedBinary(_,a,b)|Node::Logic(_,a,b)=>{uses[a]+=1;uses[b]+=1;}
                Node::Cast(a,..)|Node::Not(a)=>uses[a]+=1,
                _=>{}
            }
        }
        for &i in &self.outputs { uses[i]+=1; }
        let mut values:Vec<Option<RuntimeValue>>=(0..self.nodes.len()).map(|_|None).collect();
        for (i,&node) in self.nodes.iter().enumerate() {
            let value=match node {
                Node::Column(c)=>{
                    let input=block.column(c).expect("bound column");
                    RuntimeValue::column(match rows{Some(r)=>input.take(r)?,None=>input.clone()})
                }
                Node::Literal(v)=>RuntimeValue::column(Column::constant(v,len)),
                Node::Cast(a,s,t,try_cast)=>{
                    let input=values[a].as_mut().expect("live cast");
                    input.ensure_column();
                    let result=t.cast_from(input.column.as_ref().expect("column"),s,try_cast)?;
                    uses[a]-=1;if uses[a]==0{values[a]=None;}
                    RuntimeValue::column(result)
                }
                Node::Not(a)=>{
                    let input=values[a].as_mut().expect("live not");
                    input.ensure_truth();
                    let result=input.truth.as_ref().expect("mask").negate();
                    uses[a]-=1;if uses[a]==0{values[a]=None;}
                    RuntimeValue::truth(result)
                }
                Node::Logic(and,a,b)=>{
                    values[a].as_mut().expect("live left").ensure_truth();
                    values[b].as_mut().expect("live right").ensure_truth();
                    let result=values[a].as_ref().expect("left").truth.as_ref().expect("mask")
                        .combine(values[b].as_ref().expect("right").truth.as_ref().expect("mask"),and);
                    for operand in [a,b]{
                        uses[operand]-=1;if uses[operand]==0{values[operand]=None;}
                    }
                    RuntimeValue::truth(result)
                }
                Node::Binary(op,a,b)|Node::UnsignedBinary(op,a,b)=>{
                    values[a].as_mut().expect("live left").ensure_column();
                    values[b].as_mut().expect("live right").ensure_column();
                    let left=values[a].as_ref().expect("left").column.as_ref().expect("column");
                    let right=values[b].as_ref().expect("right").column.as_ref().expect("column");
                    let result=if matches!(node,Node::UnsignedBinary(..)){
                        LogicalType::unsigned_binary(left,right,op)?
                    }else{left.arithmetic(right,op)?};
                    for operand in [a,b]{
                        uses[operand]-=1;if uses[operand]==0{values[operand]=None;}
                    }
                    RuntimeValue::column(result)
                }
            };
            if uses[i]!=0{values[i]=Some(value);}
        }
        let mut result=Vec::with_capacity(self.outputs.len());
        for &i in &self.outputs{
            uses[i]-=1;
            let value=values[i].as_mut().expect("live output");
            value.ensure_column();
            result.push(if uses[i]==0{value.column.take().expect("column")}
                else{value.column.as_ref().expect("column").clone()});
        }
        Ok(result)
    }
}
