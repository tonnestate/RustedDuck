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
        if pattern.len()>4096{return Err("regex pattern limit".into());}
        let mut insensitive=false;let mut literal=false;let mut dot_newline=false;
        for flag in spec.options.chars(){match flag{
            'c'=>insensitive=false,'i'=>insensitive=true,'l'=>literal=true,'s'=>dot_newline=true,
            _=>return Err(format!("unsupported regex option {flag}")),
        }}
        let pattern=if literal{regex::escape(pattern)}else{pattern.clone()};
        let pattern=if spec.full{format!(r"\A(?:{pattern})\z")}else{pattern};
        let re=regex::RegexBuilder::new(&pattern).case_insensitive(insensitive)
            .dot_matches_new_line(dot_newline).size_limit(1024*1024)
            .dfa_size_limit(1024*1024).nest_limit(64).build()
            .map_err(|e|format!("invalid regex: {e}"))?;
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
pub(crate) fn valid_range(t:LogicalType,range:Option<(i64,i64)>,count:usize)->bool{
    t.accepts(range) && (t!=LogicalType::Varchar||range.map_or(true,|(_,hi)|hi>=0&&(hi as usize)<count))
}
