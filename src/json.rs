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
