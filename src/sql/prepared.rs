//! Lexical prepared templates. Bound values become literal tokens, never
//! text concatenated into executable SQL. Schema binding is per execution.
use super::{lex_mode,parse_tokens,Token,Statement,LogicalType};
use std::collections::{BTreeMap,BTreeSet};

pub const MAX_PREPARED_PARAMETERS:usize=1024;
const MAX_BOUND_BYTES:usize=1_048_576;
#[derive(Clone,Debug)]
pub enum ParameterValue{
    Null,Boolean(bool),Signed(i128),Unsigned(u128),Double(f64),
    Decimal(crate::numeric::Decimal),Text(String),
}
impl ParameterValue{
    pub(crate) fn admission_bytes(&self)->usize{
        match self{Self::Text(s)=>s.len().saturating_mul(2).saturating_add(2),_=>128}
    }
    fn tokens(&self)->Result<Vec<Token>,String>{
        fn signed(negative:bool,t:Token)->Vec<Token>{
            if negative{vec![Token::Minus,t]}else{vec![t]}
        }
        Ok(match self{
            Self::Null=>vec![Token::Word("null".into())],
            Self::Boolean(b)=>vec![Token::Word(if *b{"true"}else{"false"}.into())],
            Self::Signed(n)=>signed(*n<0,Token::Int(n.unsigned_abs())),
            Self::Unsigned(n)=>vec![Token::Int(*n)],
            Self::Double(n)=>{
                if !n.is_finite(){return Err("nonfinite prepared DOUBLE".into());}
                signed(n.is_sign_negative(),Token::Real(format!("{:e}",n.abs())))
            }
            Self::Decimal(n)=>{
                let text=n.to_string();
                let abs=text.trim_start_matches('-');
                let real=if abs.contains('.') {abs.to_owned()}else{format!("{abs}.0")};
                signed(text.starts_with('-'),Token::Real(real))
            }
            Self::Text(s)=>vec![Token::Text(s.clone())],
        })
    }
}
#[derive(Clone)]
enum Part{Literal(Token),Parameter(usize)}
#[derive(Clone)]
pub struct PreparedSql{parts:Vec<Part>,names:Vec<String>,source_bytes:usize}
impl PreparedSql{
    pub fn new(source:&str)->Result<Self,String>{
        let mut tokens=lex_mode(source,true)?;
        if tokens.last()==Some(&Token::Semi){tokens.pop();}
        if tokens.is_empty()||tokens.iter().any(|t|*t==Token::Semi){
            return Err("prepare requires exactly one statement".into());
        }
        if !matches!(tokens.first(),Some(Token::Word(w)) if matches!(w.as_str(),"select"|"with"|"values"|"table"|"insert"|"update"|"delete"))
            &&tokens.first()!=Some(&Token::L){
            return Err("unsupported prepared statement kind".into());
        }
        let mut names=Vec::<String>::new();let mut indexed=BTreeSet::<usize>::new();
        let mut style=None;let mut parts=Vec::with_capacity(tokens.len());
        for token in tokens{
            let marker=match &token{Token::Word(w)=>w.strip_prefix("\0param:"),_=>None};
            let Some(name)=marker else{parts.push(Part::Literal(token));continue;};
            let kind=if name=="?"{0}else if name.as_bytes().iter().all(u8::is_ascii_digit){1}else{2};
            if style.is_some_and(|s|s!=kind){return Err("mixed parameter styles are not supported".into());}
            style=Some(kind);
            let index=match kind{
                0=>{
                    if names.len()==MAX_PREPARED_PARAMETERS{return Err("prepared parameter limit".into());}
                    names.push((names.len()+1).to_string());names.len()-1
                }
                1=>{
                    let n=name.parse::<usize>().map_err(|_|"invalid parameter index")?;
                    if n==0||n>MAX_PREPARED_PARAMETERS{return Err("prepared parameter index out of range".into());}
                    indexed.insert(n);
                    while names.len()<n{names.push((names.len()+1).to_string());}
                    n-1
                }
                _=>{
                    if !name.as_bytes().first().is_some_and(|b|b.is_ascii_alphabetic()||*b==b'_'){
                        return Err("invalid named parameter".into());
                    }
                    if let Some(i)=names.iter().position(|v|v==name){i}else{
                        if names.len()==MAX_PREPARED_PARAMETERS{return Err("prepared parameter limit".into());}
                        names.push(name.to_owned());names.len()-1
                    }
                }
            };
            parts.push(Part::Parameter(index));
        }
        if style==Some(1)&&indexed.len()!=names.len(){return Err("numbered parameter indices must be contiguous".into());}
        Ok(Self{parts,names,source_bytes:source.len()})
    }
    pub fn parameter_count(&self)->usize{self.names.len()}
    pub fn parameter_name(&self,index:usize)->Option<&str>{self.names.get(index).map(String::as_str)}
    pub(crate) fn parse(&self,values:&[ParameterValue],aliases:&BTreeMap<String,LogicalType>)
        ->Result<Statement,String>{
        if values.len()!=self.names.len(){return Err("wrong number of bound parameters".into());}
        let mut budget=self.source_bytes;let mut tokens=Vec::with_capacity(self.parts.len());
        for part in &self.parts{
            match part{
                Part::Literal(t)=>tokens.push(t.clone()),
                Part::Parameter(i)=>{
                    let value=&values[*i];
                    budget=budget.checked_add(value.admission_bytes()).ok_or("prepared byte budget overflow")?;
                    if budget>MAX_BOUND_BYTES{return Err("expanded prepared statement exceeds byte budget".into());}
                    tokens.extend(value.tokens()?);
                }
            }
            if tokens.len()>200_000{return Err("expanded prepared statement exceeds token budget".into());}
        }
        let stmt=parse_tokens(tokens,aliases)?;
        if !matches!(&stmt,Statement::Select(_)|Statement::Insert(..)|Statement::InsertSelect(..)|
            Statement::Update(..)|Statement::Delete(..)|Statement::Merge(..)|Statement::Returning(..)){
            return Err("prepared statement is not a query or data mutation".into());
        }
        Ok(stmt)
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use crate::database::{MvccDatabase,ResultSet,Value};
    #[test]
    fn prepared_merge_binds_values_once_and_preserves_returning(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT,v BIGINT)").unwrap();
        c.execute("CREATE TABLE s(id BIGINT,v BIGINT)").unwrap();
        c.execute("INSERT INTO t VALUES (1,10)").unwrap();
        c.execute("INSERT INTO s VALUES (1,2),(2,3)").unwrap();
        let p=PreparedSql::new("MERGE INTO t USING s ON t.id=s.id WHEN MATCHED THEN UPDATE SET v=s.v+$1 WHEN NOT MATCHED THEN INSERT RETURNING merge_action,id,v").unwrap();
        let ResultSet::Rows{rows,..}=c.execute_prepared(&p,&[ParameterValue::Signed(5)]).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Text("UPDATE".into()),Value::Integer(1),Value::Integer(7)],
            vec![Value::Text("INSERT".into()),Value::Integer(2),Value::Integer(3)]]);
    }
    #[test]
    fn text_binding_is_literal_and_named_slots_repeat(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id BIGINT,s VARCHAR)").unwrap();
        let p=PreparedSql::new("INSERT INTO t VALUES ($1,$2)").unwrap();
        let text="'; DELETE FROM t; -- ?";
        c.execute_prepared(&p,&[ParameterValue::Signed(1),ParameterValue::Text(text.into())]).unwrap();
        c.execute_prepared(&p,&[ParameterValue::Signed(2),ParameterValue::Null]).unwrap();
        let q=PreparedSql::new("SELECT s FROM t WHERE id=$id OR id=$id").unwrap();
        assert_eq!(q.parameter_count(),1);assert_eq!(q.parameter_name(0),Some("id"));
        let ResultSet::Rows{rows,..}=c.execute_prepared(&q,&[ParameterValue::Signed(1)]).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Text(std::sync::Arc::from(text))]]);
        let ResultSet::Rows{rows,..}=c.execute_prepared(&q,&[ParameterValue::Signed(2)]).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Null]]);
    }
    #[test]
    fn lexical_boundaries_and_styles(){
        for s in ["SELECT ?; DELETE FROM t","SELECT $2","SELECT $1,?","SELECT $0"]{
            assert!(PreparedSql::new(s).is_err());
        }
        let p=PreparedSql::new("SELECT '?' AS s,? /* $ignored */; -- ?").unwrap();
        assert_eq!(p.parameter_count(),1);
    }
    #[test]
    fn binding_uses_transaction_snapshot(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(x BIGINT); INSERT INTO t VALUES (1)").unwrap();
        let p=PreparedSql::new("SELECT x FROM t WHERE x=?").unwrap();
        a.begin().unwrap();b.execute("ALTER TABLE t RENAME COLUMN x TO y").unwrap();
        assert!(a.execute_prepared(&p,&[ParameterValue::Signed(1)]).is_ok());
        a.commit().unwrap();
        assert!(a.execute_prepared(&p,&[ParameterValue::Signed(1)]).is_err());
    }
}
