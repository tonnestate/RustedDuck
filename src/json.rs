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
#[derive(Debug,Clone,PartialEq,Eq,PartialOrd,Ord)]
enum Step{Key(String),Index(usize),Back(usize),Pointer(String),ArrayWildcard,ObjectWildcard}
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
            if p.eat(b'*'){out.push(Step::ObjectWildcard);continue;}
            let key=if p.peek()==Some(b'"'){p.string()?}else{
                let start=p.at;
                while let Some(c)=p.s[p.at..].chars().next(){
                    if matches!(c,'.'|'['|']'|'*'|'"'){break;}p.at+=c.len_utf8();
                }
                if start==p.at{return Err(Error::Path);}p.s[start..p.at].to_owned()
            };
            out.push(Step::Key(key));
        }else if p.eat(b'['){
            if p.eat(b'*'){p.expect(b']')?;out.push(Step::ArrayWildcard);continue;}
            let back=if p.eat(b'#'){p.expect(b'-')?;true}else{false};
            let start=p.at;p.digits()?;
            let i=p.s[start..p.at].parse::<usize>().map_err(|_|Error::Path)?;
            p.expect(b']')?;
            if back{if i==0{return Err(Error::Path);}out.push(Step::Back(i));}else{out.push(Step::Index(i));}
        }else{return Err(Error::Path);}
    }
    Ok(out)
}

fn wildcard(step:&Step)->bool{matches!(step,Step::ArrayWildcard|Step::ObjectWildcard)}
fn advance<'a>(node:&'a Node,step:&Step,work:&mut usize)->Result<Option<&'a Node>,Error>{
    spend(work)?;
    Ok(match (&node.kind,step){
        (Kind::Object(entries),Step::Key(k)|Step::Pointer(k))=>{
            let mut found=None;
            for (key,v) in entries{spend(work)?;if key==k{found=Some(v);break;}}
            found
        }
        (Kind::Array(a),Step::Index(i))=>a.get(*i),
        (Kind::Array(a),Step::Back(i))=>a.len().checked_sub(*i).and_then(|i|a.get(i)),
        (Kind::Array(a),Step::Pointer(i)) if !i.is_empty()&&i.bytes().all(|b|b.is_ascii_digit())&&(i=="0"||!i.starts_with('0'))=>i.parse::<usize>().ok().and_then(|i|a.get(i)),
        _=>None,
    })
}
pub(crate) fn path_has_wildcard(path:&str)->Result<bool,Error>{Ok(steps(path)?.iter().any(wildcard))}
pub(crate) fn locate<'a>(root:&'a Node,path:&str)->Result<Option<&'a Node>,Error>{
    let plan=steps(path)?;
    if plan.iter().any(wildcard){return Err(Error::Path);}
    let mut node=Some(root);let mut work=0;
    for step in &plan{
        if let Some(n)=node{node=advance(n,step,&mut work)?;}else{break;}
    }
    Ok(node)
}
/// Wildcard results retain document order; bound both intermediate
/// frontiers and the sum of all visited nodes.
pub(crate) fn locate_wildcard<'a>(root:&'a Node,path:&str)->Result<Vec<&'a Node>,Error>{
    let plan=steps(path)?;
    if !plan.iter().any(wildcard){return Err(Error::Path);}
    let mut frontier=vec![root];let mut work=0;
    for step in &plan{
        let mut next=Vec::new();
        for n in frontier{
            match (&n.kind,step){
                (Kind::Array(v),Step::ArrayWildcard)=>{
                    for child in v{spend(&mut work)?;if next.len()>=crate::nested::MAX_ELEMENTS{return Err(Error::Limit);}next.push(child);}
                }
                (Kind::Object(v),Step::ObjectWildcard)=>{
                    for (_,child) in v{spend(&mut work)?;if next.len()>=crate::nested::MAX_ELEMENTS{return Err(Error::Limit);}next.push(child);}
                }
                (_,s) if !wildcard(s)=>{
                    if let Some(child)=advance(n,s,&mut work)?{if next.len()>=crate::nested::MAX_ELEMENTS{return Err(Error::Limit);}next.push(child);}
                }
                _=>{}
            }
        }
        frontier=next;
    }
    Ok(frontier)
}
#[derive(Default)]
struct PathTrie{outputs:Vec<usize>,edges:std::collections::BTreeMap<Step,PathTrie>}
impl PathTrie{
    fn add(&mut self,steps:&[Step],index:usize,count:&mut usize)->Result<(),Error>{
        if let Some((head,tail))=steps.split_first(){
            if !self.edges.contains_key(head){spend(count)?;}
            self.edges.entry(head.clone()).or_default().add(tail,index,count)
        }else{self.outputs.push(index);Ok(())}
    }
    fn visit<'a>(&self,node:Option<&'a Node>,out:&mut [Option<&'a Node>],work:&mut usize)->Result<(),Error>{
        spend(work)?;
        for &i in &self.outputs{spend(work)?;out[i]=node;}
        if let Some(n)=node{
            for (step,child) in &self.edges{child.visit(advance(n,step,work)?,out,work)?;}
        }
        // Descendants of a missing prefix are already initialized NULL.
        Ok(())
    }
}
/// Compile paths into a shared-prefix trie. Duplicate paths retain
/// their original result positions without duplicate traversal.
pub(crate) fn locate_paths<'a>(root:&'a Node,paths:&[Option<&str>])->Result<Vec<Option<&'a Node>>,Error>{
    if paths.len()>crate::nested::MAX_ELEMENTS{return Err(Error::Limit);}
    let mut trie=PathTrie::default();let mut count=0usize;let mut total_bytes=0usize;
    for (i,p) in paths.iter().enumerate(){
        let Some(p)=p else{continue;};
        total_bytes=total_bytes.checked_add(p.len()).ok_or(Error::Limit)?;
        if total_bytes>crate::text::MAX_BYTES{return Err(Error::Limit);}
        let plan=steps(p)?;
        if plan.iter().any(wildcard){return Err(Error::Path);}
        trie.add(&plan,i,&mut count)?;
    }
    let mut out=vec![None;paths.len()];trie.visit(Some(root),&mut out,&mut 0)?;
    Ok(out)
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
        (T::Scalar(L::Blob),V::Blob(bytes))=>w.quoted(&crate::blob::format(bytes)),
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


/// Bind JSON structure notation into an exact native SQL type. JSON
/// object order becomes STRUCT field order; array notation has one child.
pub(crate) fn transform_schema(spec:&str)->Result<crate::nested::NestedType,Error>{
    use crate::nested::{NestedType as T,Field};
    fn bind(n:&Node,depth:usize,count:&mut usize)->Result<T,Error>{
        if depth>crate::nested::MAX_DEPTH||*count>=crate::nested::MAX_SCHEMA_NODES{return Err(Error::Limit);}
        *count+=1;
        Ok(match &n.kind{
            Kind::String(name)=>{
                // JSON_STRUCTURE uses "NULL" when no non-null type was observed.
                if name.eq_ignore_ascii_case("NULL"){T::Json}
                else{
                    let t=crate::sql::parse_type_expression(name).map_err(|_|Error::Syntax)?;
                    let schema=crate::nested::catalog_schema(t).map_err(|_|Error::Syntax)?;
                    if !transform_supported(&schema){return Err(Error::Syntax);}
                    schema
                }
            }
            Kind::Array(v) if v.len()==1=>T::List(Box::new(bind(&v[0],depth+1,count)?)),
            Kind::Object(v)=>{
                if v.is_empty()||v.len()>crate::nested::MAX_FIELDS{return Err(Error::Syntax);}
                let mut fields=Vec::new();
                for (name,node) in v{fields.push(Field{name:name.clone(),ty:bind(node,depth+1,count)?});}
                T::Struct(fields)
            }
            _=>return Err(Error::Syntax),
        })
    }
    let schema=bind(&parse(spec)?,1,&mut 0)?;
    schema.validate().map_err(|_|Error::Syntax)?;
    Ok(schema)
}
fn transform_supported(t:&crate::nested::NestedType)->bool{
    use crate::nested::NestedType as T;
    use crate::types::LogicalType as L;
    match t{
        T::Json|T::Enum(_)=>true,
        T::Scalar(t)=>t.signed()||t.unsigned()||t.is_float()||t.is_decimal()||matches!(t,L::Varchar|L::Boolean),
        T::List(c)|T::Array(c,_)=>transform_supported(c),
        T::Struct(f)=>f.iter().all(|f|transform_supported(&f.ty)),
        _=>false,
    }
}
/// Round a base-10 JSON number at an explicit decimal scale without
/// passing through a binary float. Ties are rounded away from zero.
/// Bound digit accumulation before multiplying; do not expand exponents.
fn scaled_number(s:&str,scale:u8)->Option<i128>{
    let (neg,digits,exp)=number_key(s)?;
    if digits=="0"{return Some(0);}
    let shift=exp.checked_add(i64::from(scale))?;
    let len=i64::try_from(digits.len()).ok()?;
    let kept=len.checked_add(shift)?;
    if kept<0{return Some(0);}
    if kept>39{return None;}
    let take=usize::try_from(kept.min(len)).ok()?;
    let mut value=0u128;
    for b in digits.bytes().take(take){value=value.checked_mul(10)?.checked_add(u128::from(b-b'0'))?;}
    if shift>=0{
        value=value.checked_mul(10u128.checked_pow(u32::try_from(shift).ok()?)?)?;
    }else if digits.as_bytes().get(take).is_some_and(|b|*b>=b'5'){
        value=value.checked_add(1)?;
    }
    if neg{
        if value==(1u128<<127){Some(i128::MIN)}
        else{i128::try_from(value).ok()?.checked_neg()}
    }else{i128::try_from(value).ok()}
}
/// A conversion failure is local to its target node in permissive mode.
/// Missing fields and JSON null are ordinary SQL NULL in both modes.
fn convert_node(node:Option<&Node>,src:&str,t:&crate::nested::NestedType,strict:bool,work:&mut usize)->Result<crate::nested::NestedValue,Error>{
    use crate::nested::{NestedType as T,NestedValue as V};
    use crate::types::LogicalType as L;
    spend(work)?;
    let Some(node)=node else{return Ok(V::Null);};
    if matches!(&node.kind,Kind::Null){return Ok(V::Null);}
    let fail=||if strict{Err(Error::Syntax)}else{Ok(V::Null)};
    let scalar_text=||match &node.kind{
        Kind::String(s)=>Some(s.as_str()),
        Kind::Number|Kind::Bool=>Some(node.raw(src)),
        _=>None,
    };
    Ok(match t{
        T::Json=>V::Json(node.compact(src)),
        T::Enum(_)=>{
            let Some(label)=scalar_text()else{return fail();};
            match crate::nested::enum_index(t,label){Ok(i)=>V::Enum(i),Err(_)=>return fail()}
        }
        T::Scalar(L::Varchar)=>V::Text(node.string_value(src).ok_or(Error::Syntax)?),
        T::Scalar(L::Boolean)=>{
            let Some(s)=scalar_text()else{return fail();};
            if s.eq_ignore_ascii_case("true")||s=="1"{V::Boolean(true)}
            else if s.eq_ignore_ascii_case("false")||s=="0"{V::Boolean(false)}
            else{return fail();}
        }
        T::Scalar(ty) if ty.signed()||ty.unsigned()||ty.is_decimal()||ty.is_float()=>{
            let Some(text)=scalar_text()else{return fail();};
            let text=text.trim();
            if ty.is_float(){
                let k=if *ty==L::Float{
                    let Ok(f)=text.parse::<f32>()else{return fail();};
                    if !f.is_finite(){return fail();}
                    crate::numeric::float_key(f)
                }else{
                    let Ok(f)=text.parse::<f64>()else{return fail();};
                    if !f.is_finite(){return fail();}
                    crate::numeric::double_key(f)
                };
                V::FloatKey(k)
            }else{
                // Require a valid JSON numeric token before normalizing.
                // This guards number_key from non-digit string inputs.
                let Ok(parsed)=parse(text)else{return fail();};
                if !matches!(&parsed.kind,Kind::Number){return fail();}
                if let L::Decimal(d)=ty{
                    let Some(v)=scaled_number(text,d.scale())else{return fail();};
                    if crate::numeric::Decimal::from_scaled(*d,v).is_err(){return fail();}
                    V::Decimal(v)
                }else{
                    let Some(v)=scaled_number(text,0)else{return fail();};
                    let Some((lo,hi))=ty.logical_bounds()else{return fail();};
                    if v<lo||v>hi{return fail();}
                    V::Integer(v)
                }
            }
        }
        T::List(child)|T::Array(child,_)=>{
            let Kind::Array(v)=&node.kind else{return fail();};
            if let T::Array(_,n)=t{if v.len()!=*n as usize{return fail();}}
            let mut out=Vec::with_capacity(v.len());
            for n in v{out.push(convert_node(Some(n),src,child,strict,work)?);}
            V::Sequence(out)
        }
        T::Struct(fields)=>{
            let Kind::Object(entries)=&node.kind else{return fail();};
            // First matching key preserves the existing JSON path lookup
            // convention. Unknown input keys do not alter the target schema.
            let mut index=std::collections::BTreeMap::<&str,&Node>::new();
            for (k,v) in entries{spend(work)?;index.entry(k).or_insert(v);}
            let mut values=Vec::with_capacity(fields.len());
            for f in fields{values.push(convert_node(index.get(f.name.as_str()).copied(),src,&f.ty,strict,work)?);}
            V::Struct(values)
        }
        _=>return Err(Error::Syntax),
    })
}
pub(crate) fn transform(src:&str,schema:&crate::nested::NestedType,strict:bool)->Result<crate::nested::NestedValue,Error>{
    let root=parse(src)?;
    let value=convert_node(Some(&root),src,schema,strict,&mut 0)?;
    schema.encode_value(&value).map_err(|e|if e==crate::nested::NestedError::Limit{Error::Limit}else{Error::Syntax})?;
    Ok(value)
}
#[cfg(test)]
mod transform_tests{
    use super::*;
    use crate::nested::NestedValue as V;
    #[test]
    fn exact_decimal_rounding_and_overflow(){
        for (s,scale,want) in [("1.005",2,101),("-1.005",2,-101),("9.995",2,1000),("0.004",2,0),("5e-3",2,1),("1e3",0,1000),("123456789012345678901234567890",0,123456789012345678901234567890)]{
            assert_eq!(scaled_number(s,scale),Some(want),"{s}");
        }
        assert_eq!(scaled_number("1e1000",2),None);
        assert_eq!(scaled_number("1e-1000",2),Some(0));
    }
    #[test]
    fn recursive_transform_and_local_failures(){
        let t=transform_schema(r#"{"id":"BIGINT","items":["INTEGER"],"price":"DECIMAL(18,2)","missing":"BOOLEAN"}"#).unwrap();
        let text=r#"{"id":7,"items":[1,"bad",3],"price":1.005,"extra":true}"#;
        let expected=V::Struct(vec![V::Integer(7),V::Sequence(vec![V::Integer(1),V::Null,V::Integer(3)]),V::Decimal(101),V::Null]);
        assert_eq!(transform(text,&t,false),Ok(expected));
        assert!(transform(text,&t,true).is_err());
        assert_eq!(transform(r#"{"id":null,"items":[],"price":null}"#,&t,true),Ok(V::Struct(vec![V::Null,V::Sequence(vec![]),V::Null,V::Null])));
        assert!(transform_schema(r#"["BIGINT","VARCHAR"]"#).is_err());
        assert!(transform_schema(r#"{"a":"BIGINT","A":"VARCHAR"}"#).is_err());
    }
}

#[cfg(test)]
mod shared_path_tests{
    use super::*;
    #[test]
    fn shared_prefix_duplicate_missing_and_wildcard_order(){
        let text=r#"{"a":[{"x":1},{"x":null},{"x":3}],"b":true}"#;
        let root=parse(text).unwrap();
        let paths=[Some("$.a[0].x"),Some("$.a[1].x"),Some("$.a[0].x"),Some("$.a[3].x"),None,Some("/b")];
        let got=locate_paths(&root,&paths).unwrap().into_iter().map(|n|n.map(|v|v.raw(text))).collect::<Vec<_>>();
        assert_eq!(got,vec![Some("1"),Some("null"),Some("1"),None,None,Some("true")]);
        let got=locate_wildcard(&root,"$.a[*].x").unwrap().into_iter().map(|v|v.raw(text)).collect::<Vec<_>>();
        assert_eq!(got,vec!["1","null","3"]);
        assert!(locate_wildcard(&root,"$.missing[*]").unwrap().is_empty());
        assert_eq!(locate_wildcard(&root,"$.a[*].*").unwrap().len(),3);
        assert!(locate_paths(&root,&[Some("$.a[*]")]).is_err());
        assert!(!path_has_wildcard(r#"$."*""#).unwrap());
    }
}


#[derive(Debug)]
pub(crate) struct TreeRow{
    pub key:Option<String>,pub value:String,pub type_name:&'static str,pub atom:Option<String>,
    pub id:u64,pub parent:Option<u64>,pub fullkey:String,pub path:String,pub rowid:i64,
}
fn object_path(base:&str,key:&str)->Result<String,Error>{
    let mut w=Writer::new();w.put(base)?;w.put(".")?;
    if !key.is_empty()&&key.bytes().all(|b|b.is_ascii_alphanumeric()||b==b'_'){w.put(key)?;}
    else{w.quoted(key)?;}
    Ok(w.out)
}
struct Expansion<'a>{
    source:&'a str,selected:usize,tree:bool,next_id:u64,rows:Vec<TreeRow>,max_rows:usize,bytes:usize,work:usize,
}
impl Expansion<'_>{
    fn charge_bytes(&mut self,n:usize)->Result<(),Error>{
        self.bytes=self.bytes.checked_add(n).ok_or(Error::Limit)?;
        if self.bytes>crate::text::MAX_BYTES{return Err(Error::Limit);}Ok(())
    }
    fn emit(&mut self,n:&Node,id:u64,parent:Option<u64>,key:Option<&str>,fullkey:&str,path:&str)->Result<(),Error>{
        if self.rows.len()>=self.max_rows{return Err(Error::Limit);}
        let scalar=!matches!(&n.kind,Kind::Object(_)|Kind::Array(_));
        self.charge_bytes(n.raw(self.source).len())?;
        if scalar{self.charge_bytes(n.raw(self.source).len())?;}
        self.charge_bytes(fullkey.len())?;self.charge_bytes(path.len())?;
        self.charge_bytes(key.map_or(0,str::len))?;
        let value=n.compact(self.source);
        let atom=if scalar{Some(value.clone())}else{None};
        let rowid=self.rows.len() as i64;
        self.rows.push(TreeRow{key:key.map(str::to_owned),value,type_name:n.type_name(self.source),atom,id,parent,fullkey:fullkey.to_owned(),path:path.to_owned(),rowid});
        Ok(())
    }
    fn visit(&mut self,n:&Node,key:Option<&str>,parent:Option<u64>,fullkey:&str,path:&str,level:Option<usize>)->Result<(),Error>{
        spend(&mut self.work)?;
        let id=self.next_id;self.next_id=self.next_id.checked_add(1).ok_or(Error::Limit)?;
        let level=if n.start==self.selected{Some(0)}else{level};
        let scalar=!matches!(&n.kind,Kind::Object(_)|Kind::Array(_));
        if let Some(depth)=level{
            let emit=self.tree||depth==1||(depth==0&&scalar);
            if emit{
                let parent=if self.tree&&depth>0{parent}else{None};
                self.emit(n,id,parent,key,fullkey,path)?;
            }
        }
        let child_level=level.map(|v|v+1);
        match &n.kind{
            Kind::Object(entries)=>{
                for (k,v) in entries{
                    // Object keys occupy parse positions but do not
                    // produce independent rows in the relational view.
                    self.next_id=self.next_id.checked_add(1).ok_or(Error::Limit)?;
                    let next=object_path(fullkey,k)?;
                    self.visit(v,Some(k),Some(id),&next,fullkey,child_level)?;
                }
            }
            Kind::Array(children)=>{
                for (i,v) in children.iter().enumerate(){
                    let k=i.to_string();
                    let next=format!("{fullkey}[{i}]");
                    if next.len()>crate::text::MAX_BYTES{return Err(Error::Limit);}
                    self.visit(v,Some(&k),Some(id),&next,fullkey,child_level)?;
                }
            }
            _=>{}
        }Ok(())
    }
}
/// Parse-order identifiers count object keys, matching the documented
/// JSON table example. Expansion preserves document order. Only emitted
/// rows materialize JSON fragments; the cumulative byte budget is shared.
pub(crate) fn expand(document:&str,path:&str,tree:bool,max_rows:usize)->Result<Vec<TreeRow>,Error>{
    let root=parse(document)?;
    let Some(selected)=locate(&root,path)? else{return Ok(Vec::new());};
    let mut e=Expansion{source:document,selected:selected.start,tree,next_id:0,rows:Vec::new(),max_rows,bytes:0,work:0};
    e.visit(&root,None,None,"$","$",None)?;
    Ok(e.rows)
}
#[cfg(test)]
mod relational_tests{
    use super::*;
    #[test]
    fn parse_order_and_parent_links(){
        let text=r#"{"family":"anatidae","species":["duck","goose"],"coolness":42.42}"#;
        let each=expand(text,"$",false,16).unwrap();
        assert_eq!(each.iter().map(|r|r.id).collect::<Vec<_>>(),vec![2,4,8]);
        assert!(each.iter().all(|r|r.parent.is_none()));
        let tree=expand(text,"$",true,16).unwrap();
        assert_eq!(tree.iter().map(|r|(r.id,r.parent)).collect::<Vec<_>>(),vec![(0,None),(2,Some(0)),(4,Some(0)),(5,Some(4)),(6,Some(4)),(8,Some(0))]);
        assert_eq!(tree[4].fullkey,"$.species[1]");
        assert_eq!(tree[2].atom,None);
        assert!(expand(text,"$",true,2).is_err());
        assert!(expand(text,"$.absent",false,16).unwrap().is_empty());
    }
    #[test]
    fn selected_subtree_escaped_key_and_json_null(){
        let text=r#"{"a.b":[null,{"x":true}]}"#;
        let rows=expand(text,r#"$."a.b""#,true,16).unwrap();
        assert_eq!(rows[0].id,2);
        assert_eq!(rows[0].parent,None);
        assert_eq!(rows[1].value,"null");
        assert_eq!(rows[1].atom,Some("null".into()));
        assert_eq!(rows[2].fullkey,r#"$."a.b"[1]"#);
        assert_eq!(rows[3].parent,Some(rows[2].id));
    }
}
