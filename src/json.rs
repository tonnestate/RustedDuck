//! Bounded JSON syntax and document traversal without numeric rounding.
//! Source spans retain original number spellings and object member order.
const MAX_DEPTH:usize=128;
const MAX_NODES:usize=crate::nested::MAX_VALUE_NODES;
#[derive(Debug)]
pub(crate) enum Kind{Null,Bool,Number,String(String),Array(Vec<Node>),Object(Vec<(String,Node)>)}
#[derive(Debug)]
pub(crate) struct Node{start:usize,end:usize,pub(crate) kind:Kind}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum Error{Syntax,Limit,Path}
struct Parser<'a>{s:&'a str,at:usize,nodes:usize}
impl Parser<'_>{
    fn peek(&self)->Option<u8>{self.s.as_bytes().get(self.at).copied()}
    fn eat(&mut self,b:u8)->bool{if self.peek()==Some(b){self.at+=1;true}else{false}}
    fn ws(&mut self){while matches!(self.peek(),Some(b' '|b'\t'|b'\r'|b'\n')){self.at+=1;}}
    fn expect(&mut self,b:u8)->Result<(),Error>{if self.eat(b){Ok(())}else{Err(Error::Syntax)}}
    fn word(&mut self,w:&str)->Result<(),Error>{if self.s[self.at..].starts_with(w){self.at+=w.len();Ok(())}else{Err(Error::Syntax)}}
    fn hex(&mut self)->Result<u16,Error>{
        let mut v=0u16;
        for _ in 0..4{
            let x=match self.peek(){Some(b'0'..=b'9')=>self.peek().unwrap()-b'0',Some(b'a'..=b'f')=>self.peek().unwrap()-b'a'+10,Some(b'A'..=b'F')=>self.peek().unwrap()-b'A'+10,_=>return Err(Error::Syntax)};
            self.at+=1;v=(v<<4)|u16::from(x);
        }Ok(v)
    }
    fn string(&mut self)->Result<String,Error>{
        self.expect(b'"')?;let mut out=String::new();
        loop{
            match self.peek(){
                Some(b'"')=>{self.at+=1;return Ok(out);}
                Some(b'\\')=>{
                    self.at+=1;
                    let c=self.peek().ok_or(Error::Syntax)?;self.at+=1;
                    match c{
                        b'"'=>out.push('"'),b'\\'=>out.push('\\'),b'/'=>out.push('/'),
                        b'b'=>out.push('\u{8}'),b'f'=>out.push('\u{c}'),b'n'=>out.push('\n'),b'r'=>out.push('\r'),b't'=>out.push('\t'),
                        b'u'=>{
                            let a=self.hex()?;
                            let cp=if (0xd800..=0xdbff).contains(&a){
                                self.expect(b'\\')?;self.expect(b'u')?;
                                let b=self.hex()?;
                                if !(0xdc00..=0xdfff).contains(&b){return Err(Error::Syntax);}
                                0x10000+((u32::from(a)-0xd800)<<10)+(u32::from(b)-0xdc00)
                            }else{u32::from(a)};
                            out.push(char::from_u32(cp).ok_or(Error::Syntax)?);
                        }
                        _=>return Err(Error::Syntax),
                    }
                }
                Some(0..=31)|None=>return Err(Error::Syntax),
                Some(_)=>{
                    let c=self.s[self.at..].chars().next().ok_or(Error::Syntax)?;
                    self.at+=c.len_utf8();out.push(c);
                }
            }
        }
    }
    fn digits(&mut self)->Result<(),Error>{
        let start=self.at;
        while matches!(self.peek(),Some(b'0'..=b'9')){self.at+=1;}
        if start==self.at{Err(Error::Syntax)}else{Ok(())}
    }
    fn number(&mut self)->Result<(),Error>{
        self.eat(b'-');
        if !self.eat(b'0'){self.digits()?;}
        if self.eat(b'.'){self.digits()?;}
        if matches!(self.peek(),Some(b'e'|b'E')){
            self.at+=1;if !self.eat(b'+'){self.eat(b'-');}self.digits()?;
        }
        Ok(())
    }
    fn node(&mut self,depth:usize)->Result<Node,Error>{
        if depth>MAX_DEPTH||self.nodes>=MAX_NODES{return Err(Error::Limit);}
        self.nodes+=1;self.ws();let start=self.at;
        let kind=match self.peek(){
            Some(b'n')=>{self.word("null")?;Kind::Null}
            Some(b't')=>{self.word("true")?;Kind::Bool}
            Some(b'f')=>{self.word("false")?;Kind::Bool}
            Some(b'"')=>Kind::String(self.string()?),
            Some(b'-'|b'0'..=b'9')=>{self.number()?;Kind::Number}
            Some(b'[')=>{
                self.at+=1;self.ws();let mut children=Vec::new();
                if !self.eat(b']'){
                    loop{
                        if children.len()>=crate::nested::MAX_ELEMENTS{return Err(Error::Limit);}
                        children.push(self.node(depth+1)?);self.ws();
                        if self.eat(b']'){break;}
                        self.expect(b',')?;self.ws();
                    }
                }
                Kind::Array(children)
            }
            Some(b'{')=>{
                self.at+=1;self.ws();let mut entries=Vec::new();
                if !self.eat(b'}'){
                    loop{
                        if entries.len()>=crate::nested::MAX_ELEMENTS{return Err(Error::Limit);}
                        let key=self.string()?;self.ws();self.expect(b':')?;
                        let v=self.node(depth+1)?;entries.push((key,v));self.ws();
                        if self.eat(b'}'){break;}
                        self.expect(b',')?;self.ws();
                    }
                }
                Kind::Object(entries)
            }
            _=>return Err(Error::Syntax),
        };
        Ok(Node{start,end:self.at,kind})
    }
}
pub(crate) fn parse(s:&str)->Result<Node,Error>{
    if s.len()>crate::text::MAX_BYTES{return Err(Error::Limit);}
    let mut p=Parser{s,at:0,nodes:0};let root=p.node(1)?;p.ws();
    if p.at!=s.len(){return Err(Error::Syntax);}Ok(root)
}
fn minify(s:&str)->String{
    let mut out=String::with_capacity(s.len());let mut quoted=false;let mut escaped=false;
    for c in s.chars(){
        if quoted{
            out.push(c);
            if escaped{escaped=false;}else if c=='\\'{escaped=true;}else if c=='"'{quoted=false;}
        }else if c=='"'{quoted=true;out.push(c);}
        else if !matches!(c,' '|'\t'|'\n'|'\r'){out.push(c);}
    }out
}
impl Node{
    pub(crate) fn raw<'a>(&self,s:&'a str)->&'a str{&s[self.start..self.end]}
    pub(crate) fn compact(&self,s:&str)->String{minify(self.raw(s))}
    pub(crate) fn string_value(&self,s:&str)->Option<String>{
        match &self.kind{Kind::Null=>None,Kind::String(v)=>Some(v.clone()),_=>Some(self.compact(s))}
    }
    pub(crate) fn type_name(&self,s:&str)->&'static str{
        match &self.kind{
            Kind::Null=>"NULL",Kind::Bool=>"BOOLEAN",Kind::String(_)=>"VARCHAR",Kind::Array(_)=>"ARRAY",Kind::Object(_)=>"OBJECT",
            Kind::Number=>{
                let v=self.raw(s);
                if v.bytes().any(|b|matches!(b,b'.'|b'e'|b'E')){"DOUBLE"}
                else if v.starts_with('-')&&v.parse::<i64>().is_ok(){"BIGINT"}
                else if v.parse::<u64>().is_ok(){"UBIGINT"}
                else{"DOUBLE"}
            }
        }
    }
}
#[derive(Debug)]
enum Step{Key(String),Index(usize),Back(usize),Pointer(String)}
fn steps(path:&str)->Result<Vec<Step>,Error>{
    if path.len()>crate::text::MAX_BYTES{return Err(Error::Limit);}
    if path.is_empty(){return Ok(vec![]);}
    if path.starts_with('/'){
        let mut out=Vec::new();
        for part in path[1..].split('/'){
            if out.len()>=MAX_DEPTH{return Err(Error::Limit);}
            let mut s=String::new();let mut chars=part.chars();
            while let Some(c)=chars.next(){if c=='~'{match chars.next(){Some('0')=>s.push('~'),Some('1')=>s.push('/'),_=>return Err(Error::Path)}}else{s.push(c);}}
            out.push(Step::Pointer(s));
        }return Ok(out);
    }
    if !path.starts_with('$'){return Ok(vec![Step::Key(path.to_owned())]);}
    let mut p=Parser{s:path,at:1,nodes:0};let mut out=Vec::new();
    while p.peek().is_some(){
        if out.len()>=MAX_DEPTH{return Err(Error::Limit);}
        if p.eat(b'.'){
            let key=if p.peek()==Some(b'"'){p.string()?}else{
                let start=p.at;
                while let Some(c)=p.s[p.at..].chars().next(){
                    if matches!(c,'.'|'['|']'|'*'|'"'){break;}p.at+=c.len_utf8();
                }
                if start==p.at{return Err(Error::Path);}p.s[start..p.at].to_owned()
            };
            out.push(Step::Key(key));
        }else if p.eat(b'['){
            let back=if p.eat(b'#'){p.expect(b'-')?;true}else{false};
            let start=p.at;p.digits()?;
            let i=p.s[start..p.at].parse::<usize>().map_err(|_|Error::Path)?;
            p.expect(b']')?;
            if back{if i==0{return Err(Error::Path);}out.push(Step::Back(i));}else{out.push(Step::Index(i));}
        }else{return Err(Error::Path);}
    }
    Ok(out)
}
pub(crate) fn locate<'a>(root:&'a Node,path:&str)->Result<Option<&'a Node>,Error>{
    let mut node=Some(root);
    for step in steps(path)?{
        node=node.and_then(|n|match (&n.kind,step){
            (Kind::Object(entries),Step::Key(k)|Step::Pointer(k))=>entries.iter().find(|(key,_)|key==&k).map(|(_,v)|v),
            (Kind::Array(a),Step::Index(i))=>a.get(i),
            (Kind::Array(a),Step::Back(i))=>a.len().checked_sub(i).and_then(|i|a.get(i)),
            (Kind::Array(a),Step::Pointer(i)) if i=="0"||!i.starts_with('0')=>i.parse::<usize>().ok().and_then(|i|a.get(i)),
            _=>None,
        });
    }Ok(node)
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_spans_unicode_paths_and_null(){
        let s=r#" {"a/b":[null, {"x.y":"\uD83D\uDE00"}, 123456789012345678901234567890], "a~b":true} "#;
        let n=parse(s).unwrap();
        assert_eq!(locate(&n,"/a~1b/1/x.y").unwrap().unwrap().string_value(s),Some("😀".into()));
        assert_eq!(locate(&n,r#"$."a/b"[#-1]"#).unwrap().unwrap().raw(s),"123456789012345678901234567890");
        assert!(matches!(&locate(&n,"/a~1b/0").unwrap().unwrap().kind,Kind::Null));
        assert!(locate(&n,"/missing").unwrap().is_none());
        assert_eq!(locate(&n,"/a~0b").unwrap().unwrap().raw(s),"true");
        assert!(locate(&n,"$[*]").is_err());
    }
    #[test]
    fn syntax_limits_and_minification(){
        for s in ["01","1.","-","[1,]","{\"a\":}","true false","\"\\uD800\"","\"\\uDC00\"","\"\\x\""]{assert!(parse(s).is_err(),"{s}");}
        let s=r#" [ 1e+90, " a \" b ", { "x" : null } ] "#;
        assert_eq!(parse(s).unwrap().compact(s),r#"[1e+90," a \" b ",{"x":null}]"#);
        assert!(parse(&format!("{}0{}","[".repeat(129),"]".repeat(129))).is_err());
    }
}


/// Bounded streaming serializer; do not expand complete intermediate
/// documents for every ancestor.
struct Writer{out:String}
impl Writer{
    fn new()->Self{Self{out:String::new()}}
    fn put(&mut self,s:&str)->Result<(),Error>{
        if s.len()>crate::text::MAX_BYTES.saturating_sub(self.out.len()){return Err(Error::Limit);}
        self.out.push_str(s);Ok(())
    }
    fn quoted(&mut self,s:&str)->Result<(),Error>{
        self.put("\"")?;
        for c in s.chars(){
            match c{
                '"'=>self.put("\\\"")?,'\\'=>self.put("\\\\")?,
                '\n'=>self.put("\\n")?,'\r'=>self.put("\\r")?,'\t'=>self.put("\\t")?,
                c if c<'\u{20}'=>self.put(&format!("\\u{:04x}",c as u32))?,
                c=>self.put(c.encode_utf8(&mut [0u8;4]))?,
            }
        }
        self.put("\"")
    }
    fn finish(self)->Result<String,Error>{parse(&self.out)?;Ok(self.out)}
}
#[derive(Clone,Debug,PartialEq,Eq)]
enum Shape{Scalar(&'static str),Array(Box<Shape>),Object(Vec<(String,Shape)>)}
fn merge_shape(a:Shape,b:Shape)->Shape{
    use Shape::*;
    match(a,b){
        (Scalar("NULL"),b)=>b,(a,Scalar("NULL"))=>a,
        (Scalar(a),Scalar(b)) if a==b=>Scalar(a),
        (Scalar("BIGINT"),Scalar("UBIGINT"))|(Scalar("UBIGINT"),Scalar("BIGINT"))=>Scalar("BIGINT"),
        (Scalar("DOUBLE"),Scalar("BIGINT"|"UBIGINT"))|(Scalar("BIGINT"|"UBIGINT"),Scalar("DOUBLE"))=>Scalar("DOUBLE"),
        (Array(a),Array(b))=>Array(Box::new(merge_shape(*a,*b))),
        (Object(mut a),Object(b))=>{
            let mut index:std::collections::BTreeMap<String,usize>=a.iter().enumerate().map(|(i,(k,_))|(k.clone(),i)).collect();
            for (k,v) in b{
                if let Some(&i)=index.get(&k){let old=std::mem::replace(&mut a[i].1,Scalar("NULL"));a[i].1=merge_shape(old,v);}
                else{index.insert(k.clone(),a.len());a.push((k,v));}
            }
            Object(a)
        }
        _=>Scalar("JSON"),
    }
}
fn shape(n:&Node,s:&str,work:&mut usize)->Result<Shape,Error>{
    *work=work.checked_add(1).ok_or(Error::Limit)?;
    if *work>MAX_NODES{return Err(Error::Limit);}
    Ok(match &n.kind{
        Kind::Array(v)=>{
            let mut child=Shape::Scalar("NULL");
            for x in v{child=merge_shape(child,shape(x,s,work)?);}
            Shape::Array(Box::new(child))
        }
        Kind::Object(v)=>{
            let mut seen=std::collections::BTreeSet::new();
            let mut out=Vec::new();
            for (k,x) in v{if !seen.insert(k){return Err(Error::Syntax);}out.push((k.clone(),shape(x,s,work)?));}
            Shape::Object(out)
        }
        _=>Shape::Scalar(n.type_name(s)),
    })
}
fn write_shape(w:&mut Writer,s:&Shape)->Result<(),Error>{
    match s{
        Shape::Scalar(v)=>w.quoted(v),
        Shape::Array(v)=>{w.put("[")?;write_shape(w,v)?;w.put("]")}
        Shape::Object(v)=>{
            w.put("{")?;
            for (i,(k,x)) in v.iter().enumerate(){if i>0{w.put(",")?;}w.quoted(k)?;w.put(":")?;write_shape(w,x)?;}
            w.put("}")
        }
    }
}
pub(crate) fn structure(s:&str)->Result<String,Error>{
    let n=parse(s)?;
    let shape=shape(&n,s,&mut 0)?;
    let mut w=Writer::new();write_shape(&mut w,&shape)?;w.finish()
}
/// RFC 7396: an object patch merges by key, null removes an object
/// member, and any non-object patch replaces its target completely.
fn patch(w:&mut Writer,target:Option<(&Node,&str)>,p:&Node,ps:&str,depth:usize)->Result<(),Error>{
    if depth>MAX_DEPTH{return Err(Error::Limit);}
    let Kind::Object(pairs)=&p.kind else{return w.put(&p.compact(ps));};
    let mut updates=std::collections::BTreeMap::<&str,&Node>::new();
    for (k,v) in pairs{updates.insert(k,v);}
    let mut emitted=std::collections::BTreeSet::<&str>::new();
    let mut first=true;
    w.put("{")?;
    if let Some((Node{kind:Kind::Object(old),..},ts))=target{
        for (k,v) in old{
            if !emitted.insert(k){continue;}
            if let Some(pv)=updates.get(k.as_str()){
                if matches!(&pv.kind,Kind::Null){continue;}
                if !first{w.put(",")?;}first=false;w.quoted(k)?;w.put(":")?;
                patch(w,Some((v,ts)),pv,ps,depth+1)?;
            }else{
                if !first{w.put(",")?;}first=false;w.quoted(k)?;w.put(":")?;w.put(&v.compact(ts))?;
            }
        }
    }
    for (k,_) in pairs{
        if !emitted.insert(k){continue;}
        let v=updates[k.as_str()];
        if matches!(&v.kind,Kind::Null){continue;}
        if !first{w.put(",")?;}first=false;w.quoted(k)?;w.put(":")?;
        patch(w,None,v,ps,depth+1)?;
    }
    w.put("}")
}
pub(crate) fn merge_patch(target:&str,patch_text:&str)->Result<String,Error>{
    let a=parse(target)?;let b=parse(patch_text)?;
    let mut w=Writer::new();patch(&mut w,Some((&a,target)),&b,patch_text,1)?;w.finish()
}
/// Normalize a JSON number into sign, nonzero coefficient digits and
/// a base-10 exponent. No binary floating conversion occurs.
fn number_key(s:&str)->Option<(bool,String,i64)>{
    let (neg,s)=if let Some(v)=s.strip_prefix('-'){(true,v)}else{(false,s)};
    let (mant,exp)=match s.find(|c|c=='e'||c=='E'){Some(i)=>(&s[..i],s[i+1..].parse::<i64>().ok()?),None=>(s,0)};
    let frac=mant.split_once('.').map_or(0,|(_,v)|v.len());
    let digits=mant.replace('.',"");
    let digits=digits.trim_start_matches('0');
    if digits.is_empty(){return Some((false,"0".into(),0));}
    let core=digits.trim_end_matches('0');
    let exponent=exp.checked_sub(i64::try_from(frac).ok()?)?.checked_add(i64::try_from(digits.len()-core.len()).ok()?)?;
    Some((neg,core.to_owned(),exponent))
}
fn spend(work:&mut usize)->Result<(),Error>{
    *work=work.checked_add(1).ok_or(Error::Limit)?;
    if *work>MAX_NODES{Err(Error::Limit)}else{Ok(())}
}
fn covers(a:&Node,at:&str,b:&Node,bt:&str,work:&mut usize)->Result<bool,Error>{
    spend(work)?;
    Ok(match (&a.kind,&b.kind){
        (Kind::Null,Kind::Null)=>true,
        (Kind::Bool,Kind::Bool)=>a.raw(at)==b.raw(bt),
        (Kind::String(a),Kind::String(b))=>a==b,
        (Kind::Number,Kind::Number)=>{
            let a=a.raw(at);let b=b.raw(bt);
            if a==b{true}else{match(number_key(a),number_key(b)){(Some(a),Some(b))=>a==b,_=>false}}
        }
        (Kind::Object(a),Kind::Object(b))=>{
            let mut matched=true;
            for (k,v) in b{
                let mut found=false;
                for (ak,av) in a{spend(work)?;if ak==k&&covers(av,at,v,bt,work)?{found=true;break;}}
                if !found{matched=false;break;}
            }matched
        }
        (Kind::Array(a),Kind::Array(b))=>{
            let mut matched=true;
            for v in b{
                let mut found=false;for av in a{if covers(av,at,v,bt,work)?{found=true;break;}}
                if !found{matched=false;break;}
            }matched
        }
        _=>false,
    })
}
fn contains_node(a:&Node,at:&str,b:&Node,bt:&str,work:&mut usize)->Result<bool,Error>{
    if covers(a,at,b,bt,work)?{return Ok(true);}
    match &a.kind{
        Kind::Array(v)=>for n in v{if contains_node(n,at,b,bt,work)?{return Ok(true);}},
        Kind::Object(v)=>for (_,n) in v{if contains_node(n,at,b,bt,work)?{return Ok(true);}},
        _=>{}
    }
    Ok(false)
}
pub(crate) fn contains(haystack:&str,needle:&str)->Result<bool,Error>{
    let a=parse(haystack)?;let b=parse(needle)?;contains_node(&a,haystack,&b,needle,&mut 0)
}
fn write_typed(w:&mut Writer,t:&crate::nested::NestedType,v:&crate::nested::NestedValue)->Result<(),Error>{
    use crate::nested::{NestedType as T,NestedValue as V};
    use crate::types::LogicalType as L;
    match(t,v){
        (_,V::Null)=>w.put("null"),
        (T::Json,V::Json(s))=>w.put(&parse(s)?.compact(s)),
        (_,V::Integer(n))=>w.put(&n.to_string()),
        (_,V::Boolean(b))=>w.put(if *b{"true"}else{"false"}),
        (_,V::Text(s))=>w.quoted(s),
        (T::Enum(labels),V::Enum(i))=>w.quoted(labels.get(*i as usize).ok_or(Error::Syntax)?),
        (T::Scalar(L::Decimal(d)),V::Decimal(n))=>w.put(&crate::numeric::Decimal::from_scaled(*d,*n).map_err(|_|Error::Syntax)?.to_string()),
        (T::Scalar(t),V::FloatKey(k))=>{
            let v=if *t==L::Float{crate::numeric::float_from_key(*k) as f64}else{crate::numeric::double_from_key(*k)};
            if v.is_finite(){w.put(&v.to_string())}else{w.quoted(&v.to_string())}
        }
        (T::List(c)|T::Array(c,_),V::Sequence(v))=>{
            w.put("[")?;for (i,x) in v.iter().enumerate(){if i>0{w.put(",")?;}write_typed(w,c,x)?;}w.put("]")
        }
        (T::Struct(f),V::Struct(v))=>{
            if f.len()!=v.len(){return Err(Error::Syntax);}
            w.put("{")?;for (i,(f,x)) in f.iter().zip(v).enumerate(){if i>0{w.put(",")?;}w.quoted(&f.name)?;w.put(":")?;write_typed(w,&f.ty,x)?;}w.put("}")
        }
        (T::Tuple(f),V::Struct(v))=>{
            if f.len()!=v.len(){return Err(Error::Syntax);}
            w.put("[")?;for (i,(f,x)) in f.iter().zip(v).enumerate(){if i>0{w.put(",")?;}write_typed(w,f,x)?;}w.put("]")
        }
        (T::Map(k,t),V::Map(v))=>{
            w.put("{")?;for (i,(key,x)) in v.iter().enumerate(){
                if i>0{w.put(",")?;}
                match key{
                    V::Text(s)=>w.quoted(s)?,
                    V::Enum(i)=>w.quoted(crate::nested::enum_label(k,*i).map_err(|_|Error::Syntax)?)?,
                    _=>{let mut key_writer=Writer::new();write_typed(&mut key_writer,k,key)?;w.quoted(&key_writer.out)?;}
                }
                w.put(":")?;write_typed(w,t,x)?;
            }w.put("}")
        }
        (T::Union(f),V::Union(i,x))=>write_typed(w,&f.get(*i as usize).ok_or(Error::Syntax)?.ty,x),
        _=>Err(Error::Syntax),
    }
}
pub(crate) fn to_json(t:&crate::nested::NestedType,v:&crate::nested::NestedValue)->Result<String,Error>{
    let mut w=Writer::new();write_typed(&mut w,t,v)?;w.finish()
}
pub(crate) fn construct(values:&[(crate::nested::NestedType,crate::nested::NestedValue)],object:bool)->Result<String,Error>{
    use crate::nested::NestedValue as V;
    let mut w=Writer::new();
    if object{
        w.put("{")?;let mut first=true;
        for pair in values.chunks_exact(2){
            let V::Text(k)=&pair[0].1 else{if pair[0].1==V::Null{continue;}return Err(Error::Syntax);};
            if !first{w.put(",")?;}first=false;w.quoted(k)?;w.put(":")?;write_typed(&mut w,&pair[1].0,&pair[1].1)?;
        }
        w.put("}")?;
    }else{
        w.put("[")?;for (i,(t,v)) in values.iter().enumerate(){if i>0{w.put(",")?;}write_typed(&mut w,t,v)?;}w.put("]")?;
    }
    w.finish()
}
#[cfg(test)]
mod structure_tests{
    use super::*;
    #[test]
    fn structure_and_merge(){
        assert_eq!(structure(r#"{"a":[1,2],"b":[1,"x"],"c":null}"#).unwrap(),r#"{"a":["UBIGINT"],"b":["JSON"],"c":"NULL"}"#);
        assert_eq!(merge_patch(r#"{"a":{"x":1,"y":2},"b":3}"#,r#"{"a":{"x":null,"z":4},"b":null,"c":[1]}"#).unwrap(),r#"{"a":{"y":2,"z":4},"c":[1]}"#);
        assert_eq!(merge_patch("1",r#"{"a":null,"b":2}"#).unwrap(),r#"{"b":2}"#);
        assert_eq!(merge_patch(r#"{"a":1}"#,"null").unwrap(),"null");
    }
    #[test]
    fn exact_number_containment(){
        assert!(contains(r#"{"a":[1,{"b":100000000000000000000}]}"#,"1e20").unwrap());
        assert!(!contains("100000000000000000001","1e20").unwrap());
        assert!(contains("[1,2,3]","[3,1]").unwrap());
        assert!(contains(r#"{"a":1,"b":2}"#,r#"{"b":2}"#).unwrap());
        assert!(contains("-0.00","0").unwrap());
    }
}
