//! Table-local immutable UTF-8 dictionary with stable physical IDs.
use std::collections::BTreeMap;
use std::sync::Arc;
use crate::predicate::{Atom,Compare,Predicate};
use crate::types::LogicalType;
use crate::wide;
pub(crate) const MAX_ENTRIES:usize=65_536;
pub(crate) const MAX_BYTES:usize=16*1024*1024;
#[derive(Clone,Default)]
struct Data{values:Vec<Arc<str>>,ids:BTreeMap<Arc<str>,i64>,bytes:usize}
#[derive(Clone,Default)]
pub(crate) struct Dictionary(Arc<Data>);
impl Dictionary{
    pub(crate) fn len(&self)->usize{self.0.values.len()}
    pub(crate) fn values(&self)->&[Arc<str>]{&self.0.values}
    pub(crate) fn get(&self,id:i64)->Option<&Arc<str>>{self.0.values.get(usize::try_from(id).ok()?)}
    pub(crate) fn intern(&mut self,s:&str)->Result<i64,String>{
        if let Some(&id)=self.0.ids.get(s){return Ok(id);}
        let bytes=self.0.bytes.checked_add(s.len()).ok_or("text size overflow")?;
        if self.len()>=MAX_ENTRIES||bytes>MAX_BYTES{return Err("table text dictionary limit".into());}
        let data=Arc::make_mut(&mut self.0);let id=data.values.len() as i64;
        let s:Arc<str>=Arc::from(s);
        data.values.push(s.clone());data.ids.insert(s,id);data.bytes=bytes;Ok(id)
    }
    pub(crate) fn encode(&mut self,t:LogicalType,v:Option<crate::sql::Input>)->Result<Vec<Option<i64>>,String>{
        match (t,v){
            (LogicalType::Varchar,None)=>Ok(vec![None]),
            (LogicalType::Varchar,Some(crate::sql::Input::Text(s)))=>Ok(vec![Some(self.intern(&s)?)]),
            (LogicalType::Varchar,_)=>Err("VARCHAR requires a string literal".into()),
            (_,Some(crate::sql::Input::Text(_)))=>Err("numeric column requires an integer literal".into()),
            (_,v)=>wide::encode_value(t,v.map(|v|match v{
                crate::sql::Input::Number(n)=>n,_=>unreachable!()
            })).ok_or_else(||format!("value out of range for {t:?}")),
        }
    }
    pub(crate) fn compare(&self,column:usize,op:Compare,value:&str)->Predicate{
        if matches!(op,Compare::Eq|Compare::Ne){
            return Predicate::Atom(Atom::Compare{column,op,value:Some(self.0.ids.get(value).copied().unwrap_or(-1))});
        }
        let ids=self.0.values.iter().enumerate().filter_map(|(i,s)|{
            let cmp=s.as_ref().cmp(value);
            let yes=match op{
                Compare::Lt=>cmp.is_lt(),Compare::Le=>cmp.is_le(),
                Compare::Gt=>cmp.is_gt(),Compare::Ge=>cmp.is_ge(),_=>unreachable!()
            };
            yes.then_some(i as i64)
        }).collect::<Vec<_>>();
        Predicate::Membership{column,values:ids.into()}
    }
    pub(crate) fn regex_ids(&self,spec:&crate::sql::RegexSpec)->Result<Option<Arc<[i64]>>,String>{
        let Some(pattern)=&spec.pattern else{return Ok(None);};
        let (re,_)=compile_regex(pattern,&spec.options,spec.full,false)?;
        let ids=self.0.values.iter().enumerate().filter_map(|(i,s)|
            re.is_match(s).then_some(i as i64)).collect::<Vec<_>>();
        Ok(Some(ids.into()))
    }
    pub(crate) fn regex_predicate(&self,column:usize,spec:&crate::sql::RegexSpec)->Result<Predicate,String>{
        Ok(match self.regex_ids(spec)?{
            Some(values)=>Predicate::Membership{column,values},
            None=>Predicate::Atom(Atom::Compare{column,op:Compare::Eq,value:None}),
        })
    }
}
// All regex operations share the same bounded compiler.
fn compile_regex(pattern:&str,options:&str,full:bool,replace:bool)->Result<(regex::Regex,bool),String>{
    if pattern.len()>4096{return Err("regex pattern limit".into());}
    let mut insensitive=false;let mut literal=false;let mut dot_newline=false;let mut global=false;
    for flag in options.chars(){match flag{
        'c'=>insensitive=false,'i'=>insensitive=true,'l'=>literal=true,'s'=>dot_newline=true,
        'g' if replace=>global=true,
        _=>return Err(format!("unsupported regex option {flag}")),
    }}
    let pattern=if literal{regex::escape(pattern)}else{pattern.to_owned()};
    let pattern=if full{format!(r"\A(?:{pattern})\z")}else{pattern};
    let re=regex::RegexBuilder::new(&pattern).case_insensitive(insensitive)
        .dot_matches_new_line(dot_newline).size_limit(1024*1024)
        .dfa_size_limit(1024*1024).nest_limit(64).build()
        .map_err(|e|format!("invalid regex: {e}"))?;
    Ok((re,global))
}

use crate::database::Value;
use crate::sql::{TextOp,TextSpec};

// Charge payloads and conservative fixed costs before allocating.
// The query-local cache shares output strings/lists across rows.
pub(crate) struct TransformBudget{remaining:usize}
impl TransformBudget{
    pub(crate) fn new()->Self{Self{remaining:32*1024*1024}}
    fn charge(&mut self,n:usize)->Result<(),String>{
        self.remaining=self.remaining.checked_sub(n).ok_or("regex transform output limit")?;Ok(())
    }
    fn text(&mut self,s:&str)->Result<Arc<str>,String>{
        self.charge(s.len().checked_add(48).ok_or("text size overflow")?)?;
        Ok(Arc::from(s))
    }
}
enum Rewrite<'a>{Literal(&'a str),Group(usize)}
fn replacement_parts(s:&str,groups:usize)->Result<Vec<Rewrite<'_>>,String>{
    if s.len()>4096{return Err("regex replacement limit".into());}
    let mut parts=Vec::new();let bytes=s.as_bytes();let mut start=0;let mut i=0;
    while i<bytes.len(){
        if bytes[i]!=b'\\'{i+=1;continue;}
        if start<i{parts.push(Rewrite::Literal(&s[start..i]));}
        let next=*bytes.get(i+1).ok_or("invalid trailing replacement escape")?;
        match next{
            b'\\'=>parts.push(Rewrite::Literal("\\")),
            b'0'..=b'9'=>{
                let group=(next-b'0') as usize;
                if group>=groups{return Err("replacement capture group not present".into());}
                parts.push(Rewrite::Group(group));
            }
            _=>return Err("unsupported replacement escape".into()),
        }
        i+=2;start=i;
    }
    if start<s.len(){parts.push(Rewrite::Literal(&s[start..]));}
    Ok(parts)
}
fn append(out:&mut String,s:&str,budget:&mut TransformBudget)->Result<(),String>{
    budget.charge(s.len())?;out.push_str(s);Ok(())
}
fn replace_text(re:&regex::Regex,s:&str,parts:&[Rewrite<'_>],global:bool,
    budget:&mut TransformBudget)->Result<Value,String>
{
    let mut out=String::new();let mut end=0;
    for captures in re.captures_iter(s){
        let m=captures.get(0).expect("whole match");
        append(&mut out,&s[end..m.start()],budget)?;
        for part in parts{
            match part{
                Rewrite::Literal(s)=>append(&mut out,s,budget)?,
                Rewrite::Group(g)=>if let Some(m)=captures.get(*g){append(&mut out,m.as_str(),budget)?;},
            }
        }
        end=m.end();
        if !global{break;}
    }
    append(&mut out,&s[end..],budget)?;
    // Arc allocation is a second copy, so charge it as well.
    Ok(Value::Text(budget.text(&out)?))
}

impl Dictionary{
    pub(crate) fn transform(&self,spec:&TextSpec,budget:&mut TransformBudget)
        ->Result<Arc<[Value]>,String>
    {
        budget.charge(self.len().checked_mul(std::mem::size_of::<Value>()).ok_or("result size overflow")?)?;
        let Some(pattern)=&spec.pattern else{return Ok(vec![Value::Null;self.len()].into());};
        let replace=matches!(&spec.op,TextOp::Replace(_));
        let (re,global)=compile_regex(pattern,&spec.options,false,replace)?;
        let parts=match &spec.op{
            TextOp::Replace(Some(s))=>Some(replacement_parts(s,re.captures_len())?),
            TextOp::Replace(None)=>return Ok(vec![Value::Null;self.len()].into()),
            _=>None,
        };
        if let TextOp::ExtractAll(g)=&spec.op{
            if *g>=re.captures_len(){return Err("extract_all capture group not present".into());}
        }
        let mut result=Vec::with_capacity(self.len());
        // Equal inputs have one stable ID. A transform is evaluated only
        // once per ID, regardless of the number of referring rows.
        for s in &self.0.values{
            let value=match &spec.op{
                TextOp::Extract(g)=>{
                    let m=re.captures(s).and_then(|c|c.get(*g));
                    Value::Text(budget.text(m.map_or("",|m|m.as_str()))?)
                }
                TextOp::ExtractAll(g)=>{
                    let mut values=Vec::new();
                    for c in re.captures_iter(s){
                        budget.charge(32)?;
                        values.push(c.get(*g).map(|m|budget.text(m.as_str())).transpose()?);
                    }
                    Value::TextList(values.into())
                }
                TextOp::Replace(_)=>replace_text(&re,s,parts.as_deref().expect("replacement parts"),global,budget)?,
                TextOp::Split=>{
                    let mut values=Vec::new();let mut end=0;
                    for m in re.find_iter(s){
                        // Reject zero-width delimiters until the RE2
                        // boundary/empty-field semantics are reconciled.
                        if m.is_empty(){return Err("zero-width regex split not yet supported".into());}
                        budget.charge(32)?;
                        values.push(Some(budget.text(&s[end..m.start()])?));end=m.end();
                    }
                    budget.charge(32)?;
                    values.push(Some(budget.text(&s[end..])?));
                    Value::TextList(values.into())
                }
            };
            result.push(value);
        }
        Ok(result.into())
    }
}
pub(crate) fn valid_range(t:LogicalType,range:Option<(i64,i64)>,count:usize)->bool{
    t.accepts(range) && (t!=LogicalType::Varchar||range.map_or(true,|(_,hi)|hi>=0&&(hi as usize)<count))
}
