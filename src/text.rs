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
pub(crate) struct Dictionary(Arc<Data>,Arc<BinaryData>);
#[derive(Clone,Default)]
struct BinaryData{values:Vec<Arc<[u8]>>,ids:BTreeMap<Arc<[u8]>,i64>,bytes:usize}
impl Dictionary{
    pub(crate) fn len(&self)->usize{self.0.values.len()}
    pub(crate) fn blob_len(&self)->usize{self.1.values.len()}
    pub(crate) fn blob_values(&self)->&[Arc<[u8]>]{&self.1.values}
    pub(crate) fn get_blob(&self,id:i64)->Option<&Arc<[u8]>>{self.1.values.get(usize::try_from(id).ok()?)}
    pub(crate) fn blob_id(&self,bytes:&[u8])->Option<i64>{self.1.ids.get(bytes).copied()}
    pub(crate) fn intern_blob(&mut self,bytes:&[u8])->Result<i64,String>{
        if let Some(id)=self.blob_id(bytes){return Ok(id);}
        let total=self.1.bytes.checked_add(bytes.len()).ok_or("binary size overflow")?;
        if self.blob_len()>=MAX_ENTRIES||total>MAX_BYTES{return Err("table binary dictionary limit".into());}
        let data=Arc::make_mut(&mut self.1);
        let id=data.values.len() as i64;let bytes:Arc<[u8]>=Arc::from(bytes);
        data.values.push(bytes.clone());data.ids.insert(bytes,id);data.bytes=total;
        Ok(id)
    }
    // The catalog must supply the schema; dictionary IDs remain physical
    // coordinates and never stand in for logical type identity.
    pub(crate) fn intern_nested(&mut self,ty:&crate::nested::NestedType,value:&crate::nested::NestedValue)->Result<i64,crate::nested::NestedError>{
        let bytes=ty.encode_value(value)?;
        self.intern_blob(&bytes).map_err(|_|crate::nested::NestedError::Limit)
    }
    pub(crate) fn get_nested(&self,ty:&crate::nested::NestedType,id:i64)->Result<crate::nested::NestedValue,crate::nested::NestedError>{
        let bytes=self.get_blob(id).ok_or(crate::nested::NestedError::InvalidEncoding)?;
        ty.decode_value(bytes)
    }
    pub(crate) fn count_for(&self,ty:LogicalType)->usize{
        if matches!(ty,LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_)){self.blob_len()}else{self.len()}
    }
    pub(crate) fn compare_blob(&self,column:usize,op:Compare,value:&[u8])->Predicate{
        if matches!(op,Compare::Eq|Compare::Ne){
            return Predicate::Atom(Atom::Compare{column,op,value:Some(self.blob_id(value).unwrap_or(-1))});
        }
        let ids=self.1.values.iter().enumerate().filter_map(|(i,s)|{
            let cmp=s.as_ref().cmp(value);
            let yes=match op{Compare::Lt=>cmp.is_lt(),Compare::Le=>cmp.is_le(),Compare::Gt=>cmp.is_gt(),Compare::Ge=>cmp.is_ge(),_=>unreachable!()};
            yes.then_some(i as i64)
        }).collect::<Vec<_>>();
        Predicate::Membership{column,values:ids.into()}
    }
    pub(crate) fn compare_enum_text(&self,column:usize,op:Compare,schema:&crate::nested::NestedType,value:&str)->Result<Predicate,String>{
        let crate::nested::NestedType::Enum(labels)=schema else{return Err("ENUM predicate type mismatch".into());};
        // Resolve logical label comparisons to a set of existing physical
        // IDs. Avoid decoding unrelated entries in the shared dictionary.
        let mut ids=Vec::new();
        for (index,label) in labels.iter().enumerate(){
            let cmp=label.as_str().cmp(value);
            let yes=match op{Compare::Eq=>cmp.is_eq(),Compare::Ne=>!cmp.is_eq(),Compare::Lt=>cmp.is_lt(),Compare::Le=>!cmp.is_gt(),Compare::Gt=>cmp.is_gt(),Compare::Ge=>!cmp.is_lt()};
            if yes{
                let bytes=if labels.len()<=256{vec![1,index as u8]}else{
                    let [hi,lo]=(index as u16).to_be_bytes();vec![1,hi,lo]
                };
                if let Some(id)=self.blob_id(&bytes){ids.push(id);}
            }
        }
        ids.sort_unstable();ids.dedup();
        Ok(Predicate::Membership{column,values:ids.into()})
    }
    pub(crate) fn compare_bitstring(&self,column:usize,op:Compare,value:&[u8])->Predicate{
        if matches!(op,Compare::Eq|Compare::Ne){return self.compare_blob(column,op,value);}
        let ids=self.1.values.iter().enumerate().filter_map(|(i,s)|{
            let cmp=crate::bitstring::compare_encoded(s,value)?;
            let yes=match op{Compare::Lt=>cmp.is_lt(),Compare::Le=>cmp.is_le(),Compare::Gt=>cmp.is_gt(),Compare::Ge=>cmp.is_ge(),_=>unreachable!()};
            yes.then_some(i as i64)
        }).collect::<Vec<_>>();
        Predicate::Membership{column,values:ids.into()}
    }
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
        let v=match v{
            Some(crate::sql::Input::Structured(p))=>{
                if p.logical_type()!=t{return Err("structured parameter target schema mismatch".into());}
                return match p.native(){
                    None=>Ok(vec![None]),
                    Some(b)=>self.intern_blob(b).map(|id|vec![Some(id)]),
                };
            }
            other=>other,
        };
        if t.decimal_element().is_some(){return match v{None=>Ok(vec![None]),Some(crate::sql::Input::Text(s))=>{let bytes=crate::list::decimal_encode_for(t,&s)?;self.intern_blob(&bytes).map(|id|vec![Some(id)])},_=>Err("DECIMAL LIST requires a list literal".into())};}
        if t.float_element().is_some(){return match v{None=>Ok(vec![None]),Some(crate::sql::Input::Text(s))=>{let bytes=crate::list::float_encode_for(t,&s)?;self.intern_blob(&bytes).map(|id|vec![Some(id)])},_=>Err("floating LIST requires a list literal".into())};}
        if t.is_bool_sequence(){return match v{None=>Ok(vec![None]),Some(crate::sql::Input::Text(s))=>{let bytes=crate::list::bool_encode_for(t,&s)?;self.intern_blob(&bytes).map(|id|vec![Some(id)])},_=>Err("BOOLEAN LIST requires a list literal".into())};}
        if t.is_text_sequence(){return match v{None=>Ok(vec![None]),Some(crate::sql::Input::Text(s))=>{let bytes=crate::list::text_encode_for(t,&s)?;self.intern_blob(&bytes).map(|id|vec![Some(id)])},_=>Err("VARCHAR LIST requires a list literal".into())};}
        if t.is_ubigint_sequence(){return match v{None=>Ok(vec![None]),Some(crate::sql::Input::Text(s))=>{let b=crate::list::unsigned_encode_for(t,&s)?;self.intern_blob(&b).map(|id|vec![Some(id)])},_=>Err("UBIGINT LIST requires list literal".into())};}
        if t.is_bigint_sequence(){return match v{None=>Ok(vec![None]),Some(crate::sql::Input::Text(s))=>{let v=crate::list::parse(&s)?;if t.array_length().is_some_and(|n|n as usize!=v.len()){return Err("ARRAY dimension mismatch".into());}let bytes=crate::list::encode(&v);self.intern_blob(&bytes).map(|id|vec![Some(id)])},_=>Err("BIGINT LIST requires a list literal".into())};}
        if t.is_nested(){return match v{
            None=>Ok(vec![None]),
            Some(crate::sql::Input::Text(s))=>{
                if matches!(crate::nested::catalog_schema(t),Ok(crate::nested::NestedType::Json)){
                    let bytes=crate::nested::NestedType::Json.encode_value(&crate::nested::NestedValue::Json(s)).map_err(|_|"invalid JSON")?;
                    return self.intern_blob(&bytes).map(|id|vec![Some(id)]);
                }
                if let Some(bytes)=crate::nested::enum_input(t,&s).map_err(|e|format!("ENUM input: {e:?}"))?{
                    return self.intern_blob(&bytes).map(|id|vec![Some(id)]);
                }
                let bytes=crate::blob::parse(&s)?;
                if !crate::nested::valid_catalog_nested(t,&bytes){return Err("invalid nested payload".into());}
                self.intern_blob(&bytes).map(|id|vec![Some(id)])
            }
            _=>Err("nested value requires typed input".into()),
        };}
        if t.is_map(){return match v{
            None=>Ok(vec![None]),
            Some(crate::sql::Input::Text(s))=>{
                // Internal lossless row transport (CTAS / INSERT SELECT).
                let bytes=crate::blob::parse(&s)?;
                if !crate::nested::valid_catalog_map(t,&bytes){return Err("invalid typed MAP payload".into());}
                self.intern_blob(&bytes).map(|id|vec![Some(id)])
            }
            _=>Err("MAP requires typed input".into()),
        };}
        if t==LogicalType::BitString{return match v{None=>Ok(vec![None]),Some(crate::sql::Input::Text(s))=>{let b=crate::bitstring::BitString::parse(&s)?;self.intern_blob(b.as_bytes()).map(|id|vec![Some(id)])},_=>Err("BITSTRING requires a bit literal".into())};}
        if t==LogicalType::Blob{return match v{None=>Ok(vec![None]),Some(crate::sql::Input::Text(s))=>{let bytes=crate::blob::parse(&s)?;self.intern_blob(&bytes).map(|id|vec![Some(id)])},_=>Err("BLOB requires a byte literal".into())};}
        if t==LogicalType::Uuid{return match v{None=>Ok(vec![None,None]),Some(crate::sql::Input::Text(s))=>crate::uuid::encode(&s),_=>Err("UUID requires a hexadecimal literal".into())};}
        if t==LogicalType::Interval{return match v{
            None=>Ok(vec![None,None]),
            Some(crate::sql::Input::Text(s))=>{let (h,l)=crate::temporal::Interval::parse(&s)?.lanes();Ok(vec![Some(h),Some(l)])},
            _=>Err("INTERVAL requires a unit literal".into()),
        };}
        if t.is_temporal(){return match v{
            None=>Ok(vec![None]),
            Some(crate::sql::Input::Text(s))=>Ok(vec![Some(crate::temporal::parse_coordinate(t,&s)?)]),
            _=>Err("temporal type requires a calendar or time literal".into()),
        };}
        if let LogicalType::Decimal(d)=t{
            let text=match v{
                None=>return Ok(vec![None;d.physical_lanes()]),
                Some(crate::sql::Input::Number(n))=>n.to_string(),
                Some(crate::sql::Input::Real(s)|crate::sql::Input::Text(s))=>s,
                Some(crate::sql::Input::Structured(_))=>return Err("structured parameter requires matching compound domain".into()),
            };
            return crate::numeric::encode_decimal(d,&text);
        }
        if t.is_float(){
            let text=match v{
                None=>return Ok(vec![None]),
                Some(crate::sql::Input::Number(n))=>n.to_string(),
                Some(crate::sql::Input::Real(s)|crate::sql::Input::Text(s))=>s,
                Some(crate::sql::Input::Structured(_))=>return Err("structured parameter requires matching compound domain".into()),
            };
            return Ok(vec![Some(crate::numeric::literal_key(t,&text)?)]);
        }
        match (t,v){
            (LogicalType::Varchar,None)=>Ok(vec![None]),
            (LogicalType::Varchar,Some(crate::sql::Input::Text(s)))=>Ok(vec![Some(self.intern(&s)?)]),
            (LogicalType::Varchar,_)=>Err("VARCHAR requires a string literal".into()),
            (_,Some(crate::sql::Input::Real(_)))=>Err("fractional literal requires FLOAT, DOUBLE or DECIMAL".into()),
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
    /// Evaluate only distinct dictionary entries. For exact and prefix
    /// plans, the ordered dictionary itself is the access path.
    pub(crate) fn pattern_ids(&self,spec:&crate::sql::PatternSpec)->Result<Option<Arc<[i64]>>,String>{
        let Some(pattern)=&spec.pattern else{return Ok(None);};
        let plan=PatternPlan::compile(spec.kind,pattern,spec.escape)?;
        let mut ids=match plan{
            PatternPlan::Equal(s)=>self.0.ids.get(s.as_str()).copied().into_iter().collect::<Vec<_>>(),
            PatternPlan::Prefix(s)=>{
                self.0.ids.range(Arc::<str>::from(s.as_str())..)
                    .take_while(|(value,_)|value.starts_with(s.as_str()))
                    .map(|(_,id)|*id).collect()
            }
            PatternPlan::Any=>(0..self.len()).map(|i|i as i64).collect(),
            other=>self.0.values.iter().enumerate().filter_map(|(i,s)|
                other.matches(s).then_some(i as i64)).collect(),
        };
        // Membership and block synopsis kernels require sorted unique IDs.
        ids.sort_unstable();
        Ok(Some(ids.into()))
    }
    pub(crate) fn pattern_predicate(&self,column:usize,spec:&crate::sql::PatternSpec)->Result<Predicate,String>{
        let predicate=match self.pattern_ids(spec)?{
            Some(values)=>Predicate::Membership{column,values},
            None=>Predicate::Atom(Atom::Compare{column,op:Compare::Eq,value:None}),
        };
        Ok(if spec.negated{Predicate::Not(Box::new(predicate))}else{predicate})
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
// LIKE tokens operate on Unicode scalar values. Escaped wildcard
// characters are ordinary literals, never interpolated regex syntax.
#[derive(Debug,PartialEq,Eq)]
enum LikeToken{Literal(String),Many,One}
fn like_tokens(pattern:&str,escape:Option<char>)->Result<Vec<LikeToken>,String>{
    let mut tokens=Vec::new();let mut literal=String::new();
    let mut chars=pattern.chars();
    while let Some(c)=chars.next(){
        if Some(c)==escape{
            let next=chars.next().ok_or("trailing LIKE escape")?;
            literal.push(next);continue;
        }
        if c=='%' || c=='_'{
            if !literal.is_empty(){tokens.push(LikeToken::Literal(std::mem::take(&mut literal)));}
            if c=='%'{
                if !matches!(tokens.last(),Some(LikeToken::Many)){tokens.push(LikeToken::Many);}
            }else{tokens.push(LikeToken::One);}
        }else{literal.push(c);}
    }
    if !literal.is_empty(){tokens.push(LikeToken::Literal(literal));}
    Ok(tokens)
}
pub(crate) enum PatternPlan{Equal(String),Prefix(String),Suffix(String),Contains(String),Any,Regex(regex::Regex)}
impl PatternPlan{
    pub(crate) fn compile(kind:crate::sql::PatternKind,pattern:&str,escape:Option<char>)->Result<Self,String>{
        use crate::sql::PatternKind::*;
        if pattern.len()>4096{return Err("pattern size limit".into());}
        match kind{
            Prefix=>return Ok(Self::Prefix(pattern.into())),
            Suffix=>return Ok(Self::Suffix(pattern.into())),
            Contains=>return Ok(Self::Contains(pattern.into())),
            Similar=>return compile_regex(pattern,"",true,false).map(|(r,_)|Self::Regex(r)),
            Like|ILike=>{}
        }
        let tokens=like_tokens(pattern,escape)?;
        use LikeToken::*;
        // Only case-sensitive literal patterns use the ordered dictionary.
        // ILIKE uses the regex engine's Unicode simple case folding,
        // not an assumed locale-specific lowercase transformation.
        if kind==Like{
            match tokens.as_slice(){
                []=>return Ok(Self::Equal(String::new())),
                [Literal(s)]=>return Ok(Self::Equal(s.clone())),
                [Many]=>return Ok(Self::Any),
                [Literal(s),Many]=>return Ok(Self::Prefix(s.clone())),
                [Many,Literal(s)]=>return Ok(Self::Suffix(s.clone())),
                [Many,Literal(s),Many]=>return Ok(Self::Contains(s.clone())),
                _=>{}
            }
        }
        let mut regex=String::from(r"\A(?:");
        for token in tokens{
            match token{
                Literal(s)=>regex.push_str(&regex::escape(&s)),
                Many=>regex.push_str(".*"),
                One=>regex.push('.'),
            }
        }
        regex.push_str(r")\z");
        // LIKE wildcards include newline; anchors are absolute.
        // The input limit is applied before escaping literal syntax.
        let compiled=regex::RegexBuilder::new(&regex).case_insensitive(kind==ILike)
            .dot_matches_new_line(true).size_limit(1024*1024)
            .dfa_size_limit(1024*1024).nest_limit(64).build()
            .map_err(|e|format!("invalid LIKE pattern: {e}"))?;
        Ok(Self::Regex(compiled))
    }
    pub(crate) fn matches(&self,value:&str)->bool{
        match self{
            Self::Equal(s)=>value==s.as_str(),Self::Prefix(s)=>value.starts_with(s.as_str()),
            Self::Suffix(s)=>value.ends_with(s.as_str()),Self::Contains(s)=>value.contains(s.as_str()),
            Self::Any=>true,Self::Regex(re)=>re.is_match(value),
        }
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
/// Exact equality normalization for a query. Arc keys share the
/// existing string bytes; only dictionary entries, never rows, are
/// visited here. Each unique source table is normalized once.
pub(crate) struct JoinDictionary{
    keys:BTreeMap<Arc<str>,i64>,entries:usize,
}
impl JoinDictionary{
    pub(crate) fn new()->Self{Self{keys:BTreeMap::new(),entries:0}}
    pub(crate) fn map(&mut self,source:&Dictionary)->Result<Arc<[i64]>,String>{
        self.entries=self.entries.checked_add(source.len()).ok_or("join dictionary overflow")?;
        if self.entries>1_048_576{return Err("join dictionary entry limit".into());}
        let mut map=Vec::with_capacity(source.len());
        for value in source.values(){
            let next=self.keys.len() as i64;
            let id=*self.keys.entry(value.clone()).or_insert(next);
            map.push(id);
        }
        Ok(map.into())
    }
}
pub(crate) fn valid_range(t:LogicalType,range:Option<(i64,i64)>,count:usize)->bool{
    t.accepts(range) && (!matches!(t,LogicalType::Varchar|LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_))||range.map_or(true,|(_,hi)|hi>=0&&(hi as usize)<count))
}

#[cfg(test)]
mod binary_dictionary_tests{
    use super::*;
    #[test]
    fn independent_domains_and_copy_on_write(){
        let mut d=Dictionary::default();
        assert_eq!(d.intern("ff"),Ok(0));
        assert_eq!(d.intern_blob(&[0,255]),Ok(0));
        assert_eq!(d.intern_blob(&[0,255]),Ok(0));
        assert_eq!(d.intern_blob(b"ff"),Ok(1));
        assert_eq!(d.get(0).unwrap().as_ref(),"ff");
        assert_eq!(d.get_blob(0).unwrap().as_ref(),&[0,255]);
        let old=d.clone();
        assert_eq!(d.intern_blob(&[]),Ok(2));
        assert_eq!(old.blob_len(),2);
        assert_eq!(old.get_blob(2),None);
    }
}
