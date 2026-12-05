//! SQL binary literal parsing and lossless raw-byte dictionary encoding.
fn nibble(b:u8)->Option<u8>{
    match b{b'0'..=b'9'=>Some(b-b'0'),b'a'..=b'f'=>Some(b-b'a'+10),b'A'..=b'F'=>Some(b-b'A'+10),_=>None}
}
pub fn parse(text:&str)->Result<Vec<u8>,String>{
    let b=text.as_bytes();let mut out=Vec::with_capacity(b.len());let mut i=0;
    while i<b.len(){
        if b[i]==b'\\'{
            if i+3>=b.len()||b[i+1]!=b'x'{return Err("invalid BLOB escape".into());}
            let hi=nibble(b[i+2]).ok_or("invalid BLOB hex digit")?;
            let lo=nibble(b[i+3]).ok_or("invalid BLOB hex digit")?;
            out.push((hi<<4)|lo);i+=4;
        }else{
            if !b[i].is_ascii(){return Err("non-ASCII BLOB literal requires hex escapes".into());}
            out.push(b[i]);i+=1;
        }
    }
    Ok(out)
}
pub fn format(bytes:&[u8])->String{
    use std::fmt::Write;
    let mut out=String::new();
    for &b in bytes{
        if (32..=126).contains(&b)&&!matches!(b,b'\\'|b'\''|b'"'){out.push(char::from(b));}
        else{write!(&mut out,"\\x{b:02X}").expect("String writer");}
    }
    out
}
pub(crate) fn key(bytes:&[u8])->String{
    const HEX:&[u8;16]=b"0123456789abcdef";
    let mut out=String::with_capacity(bytes.len().saturating_mul(2));
    for &b in bytes{out.push(char::from(HEX[usize::from(b>>4)]));out.push(char::from(HEX[usize::from(b&15)]));}
    out
}
pub(crate) fn valid_key(s:&str)->bool{
    s.len()%2==0&&s.bytes().all(|b|matches!(b,b'0'..=b'9'|b'a'..=b'f'))
}
pub(crate) fn decode(s:&str)->Option<Vec<u8>>{
    if !valid_key(s){return None;}
    s.as_bytes().chunks_exact(2).map(|p|Some((nibble(p[0])?<<4)|nibble(p[1])?)).collect()
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn all_bytes_and_order(){
        let bytes=(0..=255).collect::<Vec<u8>>();
        assert_eq!(parse(&format(&bytes)),Ok(bytes.clone()));
        assert_eq!(decode(&key(&bytes)),Some(bytes));
        assert_eq!(parse(r"A\x00\xff"),Ok(vec![65,0,255]));
        assert!(parse(r"\xG0").is_err());
        assert!(parse("é").is_err());
        assert_eq!(parse(""),Ok(vec![]));
        assert!(key(&[0,255])<key(&[1]));
        assert!(key(&[1])<key(&[1,0]));
    }
}

use crate::types::LogicalType;
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub(crate) enum Function{Hex,Unhex,ToBase64,FromBase64,OctetLength,Encode,Decode,Concat,Md5,Sha1,Sha256,Strlen,CharLength,TextBitLength,Unicode,Ascii,Bin,Unbin,Trim,LTrim,RTrim,TextConcat,Upper,Lower,Replace,Translate,Substring,Left,Right,Lpad,Rpad,Repeat,Reverse,ConcatMany,ConcatWs,Instr,Prefix,Suffix,Contains,ParseDirname,ParseDirpath,ParseFilename,ParsePath,Split,SplitPart,Chr,Levenshtein,Damerau,Hamming,Jaccard,Jaro,JaroWinkler,UrlEncode,UrlDecode,NfcNormalize,StripAccents,LengthGrapheme,SubstringGrapheme,LeftGrapheme,RightGrapheme,RegexpEscape,Math(crate::numeric::MathFunction),CaseWhen,CaseValue,If,Coalesce,IfNull,NullIf,TypeOf,Random,Setseed,RandomUuid,Try,SqlError,DistinctFrom(bool),Between(bool),TupleIn(bool),LikeMatch(bool,bool),SubqueryScalar,SubqueryExists,SubqueryQuantified(crate::predicate::Compare,bool),Quantified(crate::predicate::Compare,bool,bool),PreparedScalar(LogicalType),External(&'static str),Window(crate::sql::WindowSpec)}
pub(crate) enum Output{Bytes(Vec<u8>),Text(String),Length(i64)}
impl Function{
    pub(crate) fn parse(s:&str)->Option<Self>{
        Some(match s{
            "hex"|"to_hex"=>Self::Hex,"unhex"|"from_hex"=>Self::Unhex,
            "base64"|"to_base64"=>Self::ToBase64,"from_base64"=>Self::FromBase64,
            "octet_length"=>Self::OctetLength,"encode"=>Self::Encode,"decode"=>Self::Decode,
            "md5"=>Self::Md5,"sha1"=>Self::Sha1,"sha256"=>Self::Sha256,
            "strlen"=>Self::Strlen,"char_length"|"character_length"=>Self::CharLength,"unicode"|"ord"=>Self::Unicode,"ascii"=>Self::Ascii,
            "bin"|"to_binary"=>Self::Bin,"unbin"|"from_binary"=>Self::Unbin,
            "trim"=>Self::Trim,"ltrim"=>Self::LTrim,"rtrim"=>Self::RTrim,
            "upper"|"ucase"=>Self::Upper,"lower"|"lcase"=>Self::Lower,
            "replace"=>Self::Replace,"translate"=>Self::Translate,
            "substring"|"substr"=>Self::Substring,"left"=>Self::Left,"right"=>Self::Right,
            "lpad"=>Self::Lpad,"rpad"=>Self::Rpad,"repeat"=>Self::Repeat,"reverse"=>Self::Reverse,
            "concat"=>Self::ConcatMany,"concat_ws"=>Self::ConcatWs,
            "instr"|"strpos"=>Self::Instr,
            "prefix"|"starts_with"=>Self::Prefix,"suffix"|"ends_with"=>Self::Suffix,"contains"=>Self::Contains,
            "parse_dirname"=>Self::ParseDirname,"parse_dirpath"=>Self::ParseDirpath,"parse_filename"=>Self::ParseFilename,"parse_path"=>Self::ParsePath,
            "like_escape"=>Self::LikeMatch(false,false),"ilike_escape"=>Self::LikeMatch(true,false),
            "not_like_escape"=>Self::LikeMatch(false,true),"not_ilike_escape"=>Self::LikeMatch(true,true),
            "string_split"|"str_split"|"split"|"string_to_array"=>Self::Split,
            "split_part"=>Self::SplitPart,"chr"=>Self::Chr,
            "levenshtein"|"editdist3"=>Self::Levenshtein,"damerau_levenshtein"=>Self::Damerau,
            "hamming"|"mismatches"=>Self::Hamming,"jaccard"=>Self::Jaccard,
            "jaro_similarity"=>Self::Jaro,"jaro_winkler_similarity"=>Self::JaroWinkler,
            "url_encode"=>Self::UrlEncode,"url_decode"=>Self::UrlDecode,
            "nfc_normalize"=>Self::NfcNormalize,"strip_accents"=>Self::StripAccents,
            "length_grapheme"|"char_length_grapheme"|"character_length_grapheme"=>Self::LengthGrapheme,
            "substring_grapheme"=>Self::SubstringGrapheme,
            "left_grapheme"=>Self::LeftGrapheme,"right_grapheme"=>Self::RightGrapheme,
            "regexp_escape"=>Self::RegexpEscape,
            "if"=>Self::If,"coalesce"=>Self::Coalesce,"ifnull"=>Self::IfNull,"nullif"=>Self::NullIf,"typeof"=>Self::TypeOf,
            "random"=>Self::Random,"setseed"=>Self::Setseed,"uuid"|"gen_random_uuid"|"uuidv4"=>Self::RandomUuid,"try"=>Self::Try,"error"=>Self::SqlError,
            _=>return crate::numeric::MathFunction::parse(s).map(Self::Math).or_else(||crate::bindings::foreign_scalar::parse_name(s).map(Self::External)),
        })
    }
    pub(crate) fn name(self)->&'static str{match self{
        Self::Hex=>"hex",Self::Unhex=>"unhex",Self::ToBase64=>"to_base64",Self::FromBase64=>"from_base64",
        Self::OctetLength=>"octet_length",Self::Encode=>"encode",Self::Decode=>"decode",Self::Concat=>"concat",
        Self::Md5=>"md5",Self::Sha1=>"sha1",Self::Sha256=>"sha256",Self::Strlen=>"strlen",Self::CharLength=>"length",Self::TextBitLength=>"bit_length",
        Self::Unicode=>"unicode",Self::Ascii=>"ascii",Self::Bin=>"bin",Self::Unbin=>"unbin",
        Self::Trim=>"trim",Self::LTrim=>"ltrim",Self::RTrim=>"rtrim",Self::TextConcat=>"concat",
        Self::Upper=>"upper",Self::Lower=>"lower",Self::Replace=>"replace",Self::Translate=>"translate",
        Self::Substring=>"substring",Self::Left=>"left",Self::Right=>"right",Self::Lpad=>"lpad",
        Self::Rpad=>"rpad",Self::Repeat=>"repeat",Self::Reverse=>"reverse",Self::ConcatMany=>"concat",
        Self::ConcatWs=>"concat_ws",Self::Instr=>"instr",Self::Prefix=>"prefix",Self::Suffix=>"suffix",Self::Contains=>"contains",Self::ParseDirname=>"parse_dirname",Self::ParseDirpath=>"parse_dirpath",Self::ParseFilename=>"parse_filename",Self::ParsePath=>"parse_path",Self::Split=>"string_split",
        Self::SplitPart=>"split_part",Self::Chr=>"chr",
        Self::Levenshtein=>"levenshtein",Self::Damerau=>"damerau_levenshtein",Self::Hamming=>"hamming",
        Self::Jaccard=>"jaccard",Self::Jaro=>"jaro_similarity",Self::JaroWinkler=>"jaro_winkler_similarity",
        Self::UrlEncode=>"url_encode",Self::UrlDecode=>"url_decode",
        Self::NfcNormalize=>"nfc_normalize",Self::StripAccents=>"strip_accents",
        Self::LengthGrapheme=>"length_grapheme",Self::SubstringGrapheme=>"substring_grapheme",
        Self::LeftGrapheme=>"left_grapheme",Self::RightGrapheme=>"right_grapheme",
        Self::RegexpEscape=>"regexp_escape",Self::Math(f)=>f.name(),
        Self::CaseWhen|Self::CaseValue=>"case",Self::If=>"if",Self::Coalesce=>"coalesce",Self::IfNull=>"ifnull",Self::NullIf=>"nullif",Self::TypeOf=>"typeof",
        Self::Random=>"random",Self::Setseed=>"setseed",Self::RandomUuid=>"uuid",Self::Try=>"try",Self::SqlError=>"error",
        Self::DistinctFrom(false)=>"is distinct from",Self::DistinctFrom(true)=>"is not distinct from",
        Self::Between(false)=>"between",Self::Between(true)=>"not between",
        Self::TupleIn(false)=>"in",Self::TupleIn(true)=>"not in",
        Self::LikeMatch(false,false)=>"like",Self::LikeMatch(true,false)=>"ilike",
        Self::LikeMatch(false,true)=>"not like",Self::LikeMatch(true,true)=>"not ilike",
        Self::SubqueryScalar=>"scalar subquery",Self::SubqueryExists=>"exists",
        Self::SubqueryQuantified(_,false)|Self::Quantified(_,false,_)=>"any",Self::SubqueryQuantified(_,true)|Self::Quantified(_,true,_)=>"all",Self::PreparedScalar(_)=>"subquery value",Self::External(name)=>name,Self::Window(spec)=>spec.kind.name(),
    }}
    pub(crate) fn arity(self)->usize{if matches!(self,Self::Concat|Self::TextConcat){2}else{1}}
    pub(crate) fn accepts_arity(self,n:usize)->bool{
        match self{
            Self::External(name)=>!crate::bindings::foreign_scalar::candidates(name,n).is_empty(),
            Self::Math(f)=>f.accepts_arity(n),
            Self::SubqueryScalar|Self::SubqueryExists=>n==1,Self::SubqueryQuantified(..)=>n==2,Self::Quantified(..)=>(2..=258).contains(&n),Self::PreparedScalar(_)=>n==1,
            Self::DistinctFrom(_)=>n==2,Self::Between(_)=>n==3,Self::TupleIn(_)=>(2..=65).contains(&n),Self::LikeMatch(..)=>(2..=3).contains(&n),
            Self::Random|Self::RandomUuid=>n==0,Self::Setseed|Self::Try|Self::SqlError=>n==1,
            Self::CaseWhen=>(3..=63).contains(&n)&&n%2==1,
            Self::CaseValue=>(4..=64).contains(&n)&&n%2==0,
            Self::If=>n==3,Self::Coalesce=>(1..=32).contains(&n),Self::IfNull|Self::NullIf=>n==2,Self::TypeOf=>n==1,
            Self::Trim|Self::LTrim|Self::RTrim|Self::ParseDirname|Self::ParseDirpath|Self::ParsePath=>(1..=2).contains(&n),
            Self::ParseFilename=>(1..=3).contains(&n),
            Self::Substring|Self::SubstringGrapheme=>(2..=3).contains(&n),
            Self::Replace|Self::Translate|Self::Lpad|Self::Rpad|Self::SplitPart=>n==3,
            Self::Left|Self::Right|Self::LeftGrapheme|Self::RightGrapheme|Self::Repeat|Self::Instr|Self::Prefix|Self::Suffix|Self::Contains|Self::Split|Self::Levenshtein|Self::Damerau|Self::Hamming|Self::Jaccard=>n==2,
            Self::Jaro|Self::JaroWinkler=>(2..=3).contains(&n),
            Self::ConcatMany=>(1..=32).contains(&n),Self::ConcatWs=>(2..=32).contains(&n),
            _=>n==self.arity(),
        }
    }
    pub(crate) fn null_input(self)->LogicalType{
        match self{Self::ToBase64|Self::OctetLength|Self::Decode|Self::Concat=>LogicalType::Blob,_=>LogicalType::Varchar}
    }
    pub(crate) fn string_kernel(self)->bool{
        matches!(self,Self::Upper|Self::Lower|Self::Replace|Self::Translate|Self::Substring|
            Self::Left|Self::Right|Self::Lpad|Self::Rpad|Self::Repeat|Self::Reverse|
            Self::ConcatMany|Self::ConcatWs|Self::Instr|Self::Prefix|Self::Suffix|Self::Contains|Self::ParseDirname|Self::ParseDirpath|Self::ParseFilename|Self::ParsePath|Self::Split|Self::SplitPart|Self::Chr|
            Self::Levenshtein|Self::Damerau|Self::Hamming|Self::Jaccard|Self::Jaro|Self::JaroWinkler|Self::UrlEncode|Self::UrlDecode|
            Self::NfcNormalize|Self::StripAccents|Self::LengthGrapheme|Self::SubstringGrapheme|
            Self::LeftGrapheme|Self::RightGrapheme|Self::RegexpEscape)
    }
    pub(crate) fn numeric_arg(self,i:usize)->bool{
        match self{
            Self::ParseFilename=>i==1,
            Self::Chr=>i==0,Self::Substring|Self::SubstringGrapheme=>i>=1,
            Self::Left|Self::Right|Self::LeftGrapheme|Self::RightGrapheme|Self::Lpad|Self::Rpad|Self::Repeat=>i==1,
            Self::SplitPart=>i==2,_=>false,
        }
    }
    pub(crate) fn score_arg(self,i:usize)->bool{matches!(self,Self::Jaro|Self::JaroWinkler)&&i==2}
    // Conservative logical work estimate for a previously unseen
    // argument tuple. Byte lengths upper-bound Unicode scalar counts.
    // The rolling edit kernel may actually do much less work.
    pub(crate) fn similarity_work(self,args:&[StringArg<'_>])->Option<usize>{
        if matches!(self,Self::NfcNormalize|Self::StripAccents|Self::LengthGrapheme|Self::SubstringGrapheme|Self::LeftGrapheme|Self::RightGrapheme|Self::RegexpEscape){
            if args.iter().any(|a|matches!(a,StringArg::Null)){return Some(0);}
            let Some(StringArg::Text(s))=args.first()else{return None;};
            return s.len().checked_mul(4)?.checked_add(1);
        }
        if !matches!(self,Self::Levenshtein|Self::Damerau|Self::Hamming|Self::Jaccard|Self::Jaro|Self::JaroWinkler){
            return Some(0);
        }
        if args.iter().any(|a|matches!(a,StringArg::Null)){return Some(0);}
        let [StringArg::Text(a),StringArg::Text(b),..]=args else{return None;};
        let linear=a.len().checked_add(b.len())?.checked_add(1)?;
        match self{
            Self::Hamming=>Some(linear),
            Self::Jaccard=>linear.checked_mul(usize::BITS as usize-linear.leading_zeros() as usize),
            _ if a==b||a.is_empty()||b.is_empty()=>Some(linear),
            _=>linear.checked_add(a.len().checked_mul(b.len())?),
        }
    }
    pub(crate) fn result_type(self,types:&[LogicalType])->Option<LogicalType>{
        use LogicalType::*;
        if self.string_kernel(){
            if !self.accepts_arity(types.len())||types.iter().enumerate().any(|(i,&t)|{
                if self==Self::ParseFilename&&i==1{t!=Boolean}
                else if self.score_arg(i){!matches!(t,Double)}
                else if self.numeric_arg(i){!matches!(t,TinyInt|SmallInt|Integer|BigInt|UTinyInt|USmallInt|UInteger)}
                else{t!=Varchar}
            }){return None;}
            return Some(match self{Self::Prefix|Self::Suffix|Self::Contains=>Boolean,Self::Instr|Self::Levenshtein|Self::Damerau|Self::Hamming|Self::LengthGrapheme=>BigInt,Self::Jaccard|Self::Jaro|Self::JaroWinkler=>Double,Self::Split|Self::ParsePath=>TextList,_=>Varchar});
        }
        match (self,types){
            (Self::Hex,[Blob|Varchar])|(Self::ToBase64,[Blob])|(Self::Decode,[Blob])=>Some(Varchar),
            (Self::Unhex|Self::FromBase64|Self::Encode|Self::Unbin,[Varchar])=>Some(Blob),
            (Self::Md5|Self::Sha1|Self::Sha256|Self::Bin,[Blob|Varchar])=>Some(Varchar),
            (Self::Strlen|Self::CharLength|Self::TextBitLength,[Varchar])=>Some(BigInt),
            (Self::Unicode|Self::Ascii,[Varchar])=>Some(Integer),
            (Self::OctetLength,[Blob])=>Some(BigInt),
            (Self::Concat,[Blob,Blob])=>Some(Blob),
            (Self::TextConcat,[Varchar,Varchar])=>Some(Varchar),
            (Self::Trim|Self::LTrim|Self::RTrim,[Varchar]|[Varchar,Varchar])=>Some(Varchar),
            _=>None,
        }
    }
    pub(crate) fn apply(self,left:&[u8],right:Option<&[u8]>)->Result<Output,String>{
        let max=crate::text::MAX_BYTES;
        match self{
            Self::Md5=>Ok(Output::Text(key(&md5(left)))),
            Self::Sha1=>Ok(Output::Text(key(&sha1(left)))),
            Self::Sha256=>Ok(Output::Text(key(&sha256(left)))),
            Self::Strlen=>Ok(Output::Length(i64::try_from(left.len()).map_err(|_|"text length overflow")?)),
            Self::CharLength=>{
                let text=std::str::from_utf8(left).map_err(|_|"invalid UTF-8")?;
                Ok(Output::Length(i64::try_from(text.chars().count()).map_err(|_|"text length overflow")?))
            }
            Self::TextBitLength=>{
                let bits=left.len().checked_mul(8).ok_or("text bit length overflow")?;
                Ok(Output::Length(i64::try_from(bits).map_err(|_|"text bit length overflow")?))
            }
            Self::Unicode|Self::Ascii=>{
                let text=std::str::from_utf8(left).map_err(|_|"invalid UTF-8 input")?;
                Ok(Output::Length(text.chars().next().map_or(-1,|c|i64::from(u32::from(c)))))
            }
            Self::Bin=>{
                if left.len()>max/8{return Err("binary text output limit".into());}
                let mut out=String::with_capacity(left.len()*8);
                for &v in left{for i in (0..8).rev(){out.push(if v&(1<<i)==0{'0'}else{'1'});}}
                Ok(Output::Text(out))
            }
            Self::Unbin=>Ok(Output::Bytes(unbin(left)?)),
            Self::Hex=>{
                if left.len()>max/2{return Err("hex output limit".into());}
                Ok(Output::Text(key(left).to_ascii_uppercase()))
            }
            Self::Unhex=>Ok(Output::Bytes(unhex(left)?)),
            Self::ToBase64=>{
                if left.len()>max/4*3{return Err("base64 output limit".into());}
                Ok(Output::Text(to_base64(left)))
            }
            Self::FromBase64=>Ok(Output::Bytes(from_base64(left)?)),
            Self::OctetLength=>Ok(Output::Length(i64::try_from(left.len()).map_err(|_|"binary length overflow")?)),
            Self::Encode=>Ok(Output::Bytes(left.to_vec())),
            Self::Decode=>Ok(Output::Text(String::from_utf8(left.to_vec()).map_err(|_|"invalid UTF-8 binary input")?)),
            Self::Trim|Self::LTrim|Self::RTrim=>{
                let text=std::str::from_utf8(left).map_err(|_|"invalid UTF-8 input")?;
                let chars=right.map(std::str::from_utf8).transpose().map_err(|_|"invalid UTF-8 trim set")?;
                // DuckDB default trims Unicode category Zs, not ASCII
                // control whitespace. An explicit set uses code points.
                let matches=|c:char|chars.map_or_else(||matches!(c,' '|'\u{00a0}'|'\u{1680}'|'\u{2000}'..='\u{200a}'|'\u{202f}'|'\u{205f}'|'\u{3000}'),|s|s.contains(c));
                let out=match self{
                    Self::Trim=>text.trim_matches(matches),
                    Self::LTrim=>text.trim_start_matches(matches),
                    _=>text.trim_end_matches(matches),
                };
                Ok(Output::Text(out.to_owned()))
            }
            Self::TextConcat=>{
                let right=right.ok_or("missing concatenation operand")?;
                let len=left.len().checked_add(right.len()).ok_or("text concatenation overflow")?;
                if len>max{return Err("text output limit".into());}
                let a=std::str::from_utf8(left).map_err(|_|"invalid UTF-8 input")?;
                let b=std::str::from_utf8(right).map_err(|_|"invalid UTF-8 input")?;
                let mut out=String::with_capacity(len);out.push_str(a);out.push_str(b);
                Ok(Output::Text(out))
            }
            Self::Concat=>{
                let right=right.ok_or("missing concatenation operand")?;
                let len=left.len().checked_add(right.len()).ok_or("binary concatenation overflow")?;
                if len>max{return Err("binary output limit".into());}
                let mut out=Vec::with_capacity(len);out.extend_from_slice(left);out.extend_from_slice(right);
                Ok(Output::Bytes(out))
            }
            _=>Err("typed string arguments required".into()),
        }
    }
}
fn unhex(mut bytes:&[u8])->Result<Vec<u8>,String>{
    let mut out=Vec::with_capacity((bytes.len()+1)/2);
    if bytes.len()%2!=0{out.push(nibble(bytes[0]).ok_or("invalid hex digit")?);bytes=&bytes[1..];}
    for p in bytes.chunks_exact(2){out.push((nibble(p[0]).ok_or("invalid hex digit")?<<4)|nibble(p[1]).ok_or("invalid hex digit")?);}
    Ok(out)
}
const BASE64:&[u8;64]=b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
fn to_base64(bytes:&[u8])->String{
    let mut out=String::with_capacity((bytes.len()+2)/3*4);
    for chunk in bytes.chunks(3){
        let a=chunk[0];let b=chunk.get(1).copied().unwrap_or(0);let c=chunk.get(2).copied().unwrap_or(0);
        out.push(char::from(BASE64[(a>>2) as usize]));
        out.push(char::from(BASE64[(((a&3)<<4)|(b>>4)) as usize]));
        out.push(if chunk.len()>1{char::from(BASE64[(((b&15)<<2)|(c>>6)) as usize])}else{'='});
        out.push(if chunk.len()>2{char::from(BASE64[(c&63) as usize])}else{'='});
    }
    out
}
fn from_base64(bytes:&[u8])->Result<Vec<u8>,String>{
    if bytes.len()%4!=0{return Err("invalid base64 length".into());}
    let value=|b:u8|->Result<u8,String>{BASE64.iter().position(|&x|x==b).map(|i|i as u8).ok_or("invalid base64 digit".into())};
    let mut out=Vec::with_capacity(bytes.len()/4*3);
    for (i,p) in bytes.chunks_exact(4).enumerate(){
        let last=i+1==bytes.len()/4;
        let a=value(p[0])?;let b=value(p[1])?;
        out.push((a<<2)|(b>>4));
        if p[2]==b'='{
            if !last||p[3]!=b'='||b&15!=0{return Err("invalid base64 padding".into());}
            continue;
        }
        let c=value(p[2])?;out.push((b<<4)|(c>>2));
        if p[3]==b'='{
            if !last||c&3!=0{return Err("invalid base64 padding".into());}
            continue;
        }
        out.push((c<<6)|value(p[3])?);
    }
    Ok(out)
}
#[cfg(test)]
mod binary_function_tests{
    use super::*;
    #[test]
    fn encodings_roundtrip(){
        for n in 0..=256{
            let bytes=(0..n).map(|i|i as u8).collect::<Vec<_>>();
            assert_eq!(unhex(key(&bytes).as_bytes()),Ok(bytes.clone()));
            assert_eq!(from_base64(to_base64(&bytes).as_bytes()),Ok(bytes));
        }
        assert_eq!(unhex(b"ABC"),Ok(vec![10,188]));
        assert_eq!(to_base64(b"foobar"),"Zm9vYmFy");
        assert!(from_base64(b"AA=A").is_err());
        assert!(unhex(b"GG").is_err());
        assert!(Function::Decode.apply(&[255],None).is_err());
    }
}


// Standard hash padding: process complete blocks in place and at most
// two stack-resident final blocks. No input-sized padded copy.
fn hash_blocks(bytes:&[u8],little:bool,mut process:impl FnMut(&[u8])){
    let mut blocks=bytes.chunks_exact(64);
    for block in &mut blocks{process(block);}
    let rem=blocks.remainder();
    let mut tail=[0u8;128];
    tail[..rem.len()].copy_from_slice(rem);tail[rem.len()]=0x80;
    let end=if rem.len()<56{64}else{128};
    let bits=(bytes.len() as u64).wrapping_mul(8);
    let len=if little{bits.to_le_bytes()}else{bits.to_be_bytes()};
    tail[end-8..end].copy_from_slice(&len);
    for block in tail[..end].chunks_exact(64){process(block);}
}
fn md5(bytes:&[u8])->[u8;16]{
    const K:[u32;64]=[
        0xd76aa478,0xe8c7b756,0x242070db,0xc1bdceee,0xf57c0faf,0x4787c62a,0xa8304613,0xfd469501,
        0x698098d8,0x8b44f7af,0xffff5bb1,0x895cd7be,0x6b901122,0xfd987193,0xa679438e,0x49b40821,
        0xf61e2562,0xc040b340,0x265e5a51,0xe9b6c7aa,0xd62f105d,0x02441453,0xd8a1e681,0xe7d3fbc8,
        0x21e1cde6,0xc33707d6,0xf4d50d87,0x455a14ed,0xa9e3e905,0xfcefa3f8,0x676f02d9,0x8d2a4c8a,
        0xfffa3942,0x8771f681,0x6d9d6122,0xfde5380c,0xa4beea44,0x4bdecfa9,0xf6bb4b60,0xbebfbc70,
        0x289b7ec6,0xeaa127fa,0xd4ef3085,0x04881d05,0xd9d4d039,0xe6db99e5,0x1fa27cf8,0xc4ac5665,
        0xf4292244,0x432aff97,0xab9423a7,0xfc93a039,0x655b59c3,0x8f0ccc92,0xffeff47d,0x85845dd1,
        0x6fa87e4f,0xfe2ce6e0,0xa3014314,0x4e0811a1,0xf7537e82,0xbd3af235,0x2ad7d2bb,0xeb86d391];
    const S:[[u32;4];4]=[[7,12,17,22],[5,9,14,20],[4,11,16,23],[6,10,15,21]];
    let mut h=[0x67452301u32,0xefcdab89,0x98badcfe,0x10325476];
    hash_blocks(bytes,true,|block|{
        let mut m=[0u32;16];
        for (v,p) in m.iter_mut().zip(block.chunks_exact(4)){*v=u32::from_le_bytes(p.try_into().expect("word"));}
        let [mut a,mut b,mut c,mut d]=h;
        for i in 0..64{
            let (f,g)=match i/16{
                0=>((b&c)|(!b&d),i),
                1=>((d&b)|(!d&c),(5*i+1)%16),
                2=>(b^c^d,(3*i+5)%16),
                _=>(c^(b|!d),(7*i)%16),
            };
            let next=b.wrapping_add(a.wrapping_add(f).wrapping_add(K[i]).wrapping_add(m[g]).rotate_left(S[i/16][i%4]));
            a=d;d=c;c=b;b=next;
        }
        for (v,x) in h.iter_mut().zip([a,b,c,d]){*v=v.wrapping_add(x);}
    });
    let mut out=[0u8;16];
    for (p,v) in out.chunks_exact_mut(4).zip(h){p.copy_from_slice(&v.to_le_bytes());}
    out
}
/// Incremental SHA-1 for legacy Git object identities and SQL SHA1.
pub(crate) struct Sha1State{
    h:[u32;5],tail:[u8;64],used:usize,len:u64,
}
impl Sha1State{
    pub(crate) fn new()->Self{
        Self{h:[0x67452301u32,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],tail:[0;64],used:0,len:0}
    }
    fn compress(h:&mut [u32;5],block:&[u8]){
        let mut w=[0u32;80];
        for (v,p) in w.iter_mut().take(16).zip(block.chunks_exact(4)){*v=u32::from_be_bytes(p.try_into().expect("word"));}
        for i in 16..80{w[i]=(w[i-3]^w[i-8]^w[i-14]^w[i-16]).rotate_left(1);}
        let [mut a,mut b,mut c,mut d,mut e]=*h;
        for (i,&word) in w.iter().enumerate(){
            let (f,k)=match i/20{
                0=>((b&c)|(!b&d),0x5a827999),
                1=>(b^c^d,0x6ed9eba1),
                2=>((b&c)|(b&d)|(c&d),0x8f1bbcdc),
                _=>(b^c^d,0xca62c1d6),
            };
            let t=a.rotate_left(5).wrapping_add(f).wrapping_add(e).wrapping_add(k).wrapping_add(word);
            e=d;d=c;c=b.rotate_left(30);b=a;a=t;
        }
        for (v,x) in h.iter_mut().zip([a,b,c,d,e]){*v=v.wrapping_add(x);}
    }
    pub(crate) fn update(&mut self,mut bytes:&[u8]){
        self.len=self.len.wrapping_add(bytes.len() as u64);
        if self.used!=0{
            let n=(64-self.used).min(bytes.len());
            self.tail[self.used..self.used+n].copy_from_slice(&bytes[..n]);
            self.used+=n;bytes=&bytes[n..];
            if self.used!=64{return;}
            Self::compress(&mut self.h,&self.tail);self.used=0;
        }
        let mut blocks=bytes.chunks_exact(64);
        for b in &mut blocks{Self::compress(&mut self.h,b);}
        let rem=blocks.remainder();self.tail[..rem.len()].copy_from_slice(rem);self.used=rem.len();
    }
    pub(crate) fn finish(mut self)->[u8;20]{
        let mut tail=[0u8;128];
        tail[..self.used].copy_from_slice(&self.tail[..self.used]);tail[self.used]=0x80;
        let end=if self.used<56{64}else{128};
        tail[end-8..end].copy_from_slice(&self.len.wrapping_mul(8).to_be_bytes());
        for b in tail[..end].chunks_exact(64){Self::compress(&mut self.h,b);}
        let mut out=[0u8;20];
        for (p,v) in out.chunks_exact_mut(4).zip(self.h){p.copy_from_slice(&v.to_be_bytes());}
        out
    }
}
fn sha1(bytes:&[u8])->[u8;20]{
    let mut h=Sha1State::new();h.update(bytes);h.finish()
}
fn sha256(bytes:&[u8])->[u8;32]{
    const K:[u32;64]=[
        0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
        0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
        0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
        0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
        0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
        0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
        0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
        0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
    let mut h=[0x6a09e667u32,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
    hash_blocks(bytes,false,|block|{
        let mut w=[0u32;64];
        for (v,p) in w.iter_mut().take(16).zip(block.chunks_exact(4)){*v=u32::from_be_bytes(p.try_into().expect("word"));}
        for i in 16..64{
            let x=w[i-15];let y=w[i-2];
            let s0=x.rotate_right(7)^x.rotate_right(18)^(x>>3);
            let s1=y.rotate_right(17)^y.rotate_right(19)^(y>>10);
            w[i]=w[i-16].wrapping_add(s0).wrapping_add(w[i-7]).wrapping_add(s1);
        }
        let [mut a,mut b,mut c,mut d,mut e,mut f,mut g,mut z]=h;
        for i in 0..64{
            let s1=e.rotate_right(6)^e.rotate_right(11)^e.rotate_right(25);
            let ch=(e&f)^(!e&g);
            let t1=z.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0=a.rotate_right(2)^a.rotate_right(13)^a.rotate_right(22);
            let maj=(a&b)^(a&c)^(b&c);
            let t2=s0.wrapping_add(maj);
            z=g;g=f;f=e;e=d.wrapping_add(t1);d=c;c=b;b=a;a=t1.wrapping_add(t2);
        }
        for (v,x) in h.iter_mut().zip([a,b,c,d,e,f,g,z]){*v=v.wrapping_add(x);}
    });
    let mut out=[0u8;32];
    for (p,v) in out.chunks_exact_mut(4).zip(h){p.copy_from_slice(&v.to_be_bytes());}
    out
}
fn unbin(bytes:&[u8])->Result<Vec<u8>,String>{
    let mut out=Vec::with_capacity((bytes.len()+7)/8);
    let first=bytes.len()%8;
    let mut v=0u8;
    let mut count=if first==0{0}else{8-first};
    for &b in bytes{
        v=(v<<1)|match b{b'0'=>0,b'1'=>1,_=>return Err("invalid binary digit".into())};
        count+=1;
        if count==8{out.push(v);count=0;v=0;}
    }
    Ok(out)
}

#[cfg(test)]
mod hash_binary_port_tests{
    use super::*;
    #[test]
    fn published_hash_vectors_and_padding(){
        assert_eq!(key(&md5(b"")),"d41d8cd98f00b204e9800998ecf8427e");
        assert_eq!(key(&md5(b"abc")),"900150983cd24fb0d6963f7d28e17f72");
        assert_eq!(key(&sha1(b"abc")),"a9993e364706816aba3e25717850c26c9cd0d89d");
        assert_eq!(key(&sha256(b"abc")),"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        let text=b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
        assert_eq!(key(&sha1(text)),"84983e441c3bd26ebaae4aa1f95129e5e54670f1");
        assert_eq!(key(&sha256(text)),"248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
        let million=vec![b'a';1_000_000];
        assert_eq!(key(&md5(&million)),"7707d6ae4e027c70eea2a935c2296f21");
        assert_eq!(key(&sha1(&million)),"34aa973cd4c4daa4f61eeb2bdbad27316534016f");
        assert_eq!(key(&sha256(&million)),"cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
    }
    #[test]
    fn byte_encoding_and_unicode_codepoints(){
        let bytes=(0..=255).collect::<Vec<u8>>();
        let Output::Text(encoded)=Function::Bin.apply(&bytes,None).unwrap()else{panic!("bin")};
        assert_eq!(unbin(encoded.as_bytes()),Ok(bytes));
        assert_eq!(unbin(b"101"),Ok(vec![5]));
        assert_eq!(unbin(b""),Ok(vec![]));
        assert!(unbin(b"102").is_err());
        assert!(matches!(Function::Strlen.apply("🦆".as_bytes(),None),Ok(Output::Length(4))));
        assert!(matches!(Function::Unicode.apply("â".as_bytes(),None),Ok(Output::Length(226))));
        assert!(matches!(Function::Unicode.apply(b"",None),Ok(Output::Length(-1))));
        assert!(matches!(Function::Ascii.apply("Ω".as_bytes(),None),Ok(Output::Length(937))));
    }
}


#[cfg(test)]
mod trim_concat_tests{
    use super::*;
    fn text(f:Function,a:&str,b:Option<&str>)->String{
        let Output::Text(s)=f.apply(a.as_bytes(),b.map(str::as_bytes)).unwrap()else{panic!("text")};s
    }
    #[test]
    fn unicode_space_sets_and_strict_concat(){
        assert_eq!(text(Function::Trim," \u{00a0}abc\u{3000} ",None),"abc");
        assert_eq!(text(Function::Trim,"\tabc\n",None),"\tabc\n");
        assert_eq!(text(Function::Trim,"ääabcöö",Some("äö")),"abc");
        assert_eq!(text(Function::LTrim,"ääabcöö",Some("äö")),"abcöö");
        assert_eq!(text(Function::RTrim,"ääabcöö",Some("äö")),"ääabc");
        assert_eq!(text(Function::TextConcat,"Rusted","Duck".into()),"RustedDuck");
    }
}


// Typed VARCHAR scalar functions reuse the binary dispatcher and
// dictionary storage. Numeric arguments are signed lane values, never
// dictionary identifiers. NULL policy belongs to each function.
#[derive(Clone,Copy,Debug)]
pub(crate) enum StringArg<'a>{Null,Text(&'a str),Int(i64),Score(f64)}
fn push_text(out:&mut String,s:&str)->Result<(),String>{
    if s.len()>crate::text::MAX_BYTES.saturating_sub(out.len()){return Err("string output limit".into());}
    out.push_str(s);Ok(())
}
fn push_char(out:&mut String,c:char)->Result<(),String>{
    if c.len_utf8()>crate::text::MAX_BYTES.saturating_sub(out.len()){return Err("string output limit".into());}
    out.push(c);Ok(())
}
fn char_slice(s:&str,start:usize,end:usize)->&str{
    let a=s.char_indices().nth(start).map_or(s.len(),|(i,_)|i);
    let b=s.char_indices().nth(end).map_or(s.len(),|(i,_)|i);
    &s[a..b.max(a)]
}
fn split_values<'a>(s:&'a str,sep:&str)->Box<dyn Iterator<Item=&'a str>+'a>{
    // Empty separators split into Unicode code points without
    // introducing artificial empty fields at the boundaries.
    if sep.is_empty(){
        if s.is_empty(){Box::new(std::iter::once(s))}
        else{Box::new(s.char_indices().map(move |(i,c)|&s[i..i+c.len_utf8()]))}
    }else{
        // Own the separator to avoid coupling its lifetime to s.
        let sep=sep.to_owned();
        let mut rest=Some(s);
        Box::new(std::iter::from_fn(move ||{
            let value=rest.take()?;
            if let Some(i)=value.find(sep.as_str()){
                rest=Some(&value[i+sep.len()..]);Some(&value[..i])
            }else{Some(value)}
        }))
    }
}
impl Function{
    pub(crate) fn apply_string(self,args:&[StringArg<'_>])->Result<Option<Output>,String>{
        use StringArg::*;
        if !self.string_kernel()||!self.accepts_arity(args.len()){return Err("invalid string function".into());}
        let text=|i:usize|match args.get(i){Some(Text(s))=>Ok(*s),_=>Err("VARCHAR argument required".to_owned())};
        let int=|i:usize|match args.get(i){Some(Int(n))=>Ok(*n),_=>Err("integer argument required".to_owned())};
        if matches!(self,Self::ConcatMany|Self::ConcatWs){
            let start=usize::from(self==Self::ConcatWs);
            if start==1&&matches!(args[0],Null){return Ok(None);}
            let separator=if start==1{text(0)?}else{""};
            let mut out=String::new();let mut first=true;
            for a in &args[start..]{
                match a{
                    Null=>{},
                    Text(s)=>{
                        if !first{push_text(&mut out,separator)?;}
                        push_text(&mut out,s)?;first=false;
                    }
                    _=>return Err("VARCHAR argument required".into()),
                }
            }
            return Ok(Some(Output::Text(out)));
        }
        if args.iter().any(|a|matches!(a,Null)){return Ok(None);}
        let mut out=String::new();
        if self==Self::Chr{
            let cp=u32::try_from(int(0)?).map_err(|_|"invalid Unicode code point")?;
            push_char(&mut out,char::from_u32(cp).ok_or("invalid Unicode code point")?)?;
            return Ok(Some(Output::Text(out)));
        }
        let s=text(0)?;
        if matches!(self,Self::Levenshtein|Self::Damerau|Self::Hamming|Self::Jaccard|Self::Jaro|Self::JaroWinkler){
            let t=text(1)?;
            let cutoff=if args.len()==3{match args[2]{Score(x) if x.is_finite()=>x,_=>return Err("invalid score cutoff".into())}}else{0.0};
            return Ok(Some(similarity(self,s,t,cutoff)?));
        }
        match self{
            Self::UrlEncode=>out=url_encode(s)?,
            Self::UrlDecode=>out=url_decode(s)?,
            Self::NfcNormalize|Self::StripAccents=>{
                use unicode_normalization::{UnicodeNormalization,char::is_combining_mark};
                if s.is_ascii(){push_text(&mut out,s)?;}
                else if self==Self::NfcNormalize{
                    for ch in s.nfc(){push_char(&mut out,ch)?;}
                }else{
                    // Canonical decomposition, mark removal, then
                    // recomposition preserves unrelated letters and Hangul.
                    for ch in s.nfd().filter(|&ch|!is_combining_mark(ch)).nfc(){push_char(&mut out,ch)?;}
                }
            }
            Self::LengthGrapheme=>{
                use unicode_segmentation::UnicodeSegmentation;
                return Ok(Some(Output::Length(i64::try_from(s.graphemes(true).count()).map_err(|_|"grapheme length overflow")?)));
            }
            Self::SubstringGrapheme|Self::LeftGrapheme|Self::RightGrapheme=>{
                use unicode_segmentation::UnicodeSegmentation;
                let n=s.graphemes(true).count() as i128;
                let index=i128::from(int(1)?);
                let (lo,hi)=match self{
                    Self::SubstringGrapheme=>{
                        let pos=if index<0{n+index}else{index-1};
                        let len=if args.len()==3{i128::from(int(2)?)}else{n-pos};
                        if len<0{(pos+len,pos)}else{(pos,pos+len)}
                    }
                    Self::LeftGrapheme|Self::RightGrapheme=>{
                        let count=(if index<0{n+index}else{index}).clamp(0,n);
                        if self==Self::LeftGrapheme{(0,count)}else{(n-count,n)}
                    }
                    _=>unreachable!(),
                };
                push_text(&mut out,grapheme_slice(s,lo.clamp(0,n) as usize,hi.clamp(0,n) as usize))?;
            }
            Self::RegexpEscape=>out=regexp_escape(s)?,
            Self::Upper=>for c in s.chars(){for v in c.to_uppercase(){push_char(&mut out,v)?;}},
            Self::Lower=>for c in s.chars(){for v in c.to_lowercase(){push_char(&mut out,v)?;}},
            Self::Reverse=>for c in s.chars().rev(){push_char(&mut out,c)?;},
            Self::Replace=>{
                let from=text(1)?;let to=text(2)?;
                if from.is_empty(){push_text(&mut out,s)?;}
                else{
                    let mut rest=s;
                    for (i,m) in s.match_indices(from){
                        let start=s.len()-rest.len();
                        push_text(&mut out,&s[start..i])?;push_text(&mut out,to)?;
                        rest=&s[i+m.len()..];
                    }
                    push_text(&mut out,rest)?;
                }
            }
            Self::Translate=>{
                let from=text(1)?;let to=text(2)?;
                let mut replacements=std::collections::BTreeMap::new();
                let mut values=to.chars();
                for c in from.chars(){let v=values.next();replacements.entry(c).or_insert(v);}
                for c in s.chars(){
                    if let Some(v)=replacements.get(&c){if let Some(v)=v{push_char(&mut out,*v)?;}}
                    else{push_char(&mut out,c)?;}
                }
            }
            Self::Substring=>{
                let n=s.chars().count() as i128;
                let start=i128::from(int(1)?);
                let pos=if start<0{n+start}else{start-1};
                let length=if args.len()==3{i128::from(int(2)?)}else{n-pos};
                // Compute boundaries in signed wide coordinates before
                // clipping to valid UTF-8 character indices.
                let (lo,hi)=if length<0{(pos+length,pos)}else{(pos,pos+length)};
                push_text(&mut out,char_slice(s,lo.clamp(0,n) as usize,hi.clamp(0,n) as usize))?;
            }
            Self::Left|Self::Right=>{
                let n=s.chars().count() as i128;let count=i128::from(int(1)?);
                let take=(if count<0{n+count}else{count}).clamp(0,n) as usize;
                let n=n as usize;
                let (lo,hi)=if self==Self::Left{(0,take)}else{(n-take,n)};
                push_text(&mut out,char_slice(s,lo,hi))?;
            }
            Self::Lpad|Self::Rpad=>{
                let width=int(1)?.max(0) as u64;
                let n=s.chars().count() as u64;
                if width<=n{push_text(&mut out,char_slice(s,0,width as usize))?;}
                else{
                    let padding=text(2)?;
                    if padding.is_empty(){return Err("empty pad string".into());}
                    let missing=usize::try_from(width-n).map_err(|_|"string output limit")?;
                    if missing>crate::text::MAX_BYTES{return Err("string output limit".into());}
                    if self==Self::Rpad{push_text(&mut out,s)?;}
                    for c in padding.chars().cycle().take(missing){push_char(&mut out,c)?;}
                    if self==Self::Lpad{push_text(&mut out,s)?;}
                }
            }
            Self::Repeat=>{
                let count=int(1)?.max(0);
                if s.is_empty(){return Ok(Some(Output::Text(out)));}
                let count=usize::try_from(count).map_err(|_|"string output limit")?;
                if count>crate::text::MAX_BYTES/s.len(){return Err("string output limit".into());}
                out=s.repeat(count);
            }
            Self::ParseDirname|Self::ParseDirpath|Self::ParseFilename|Self::ParsePath=>{
                let mode_index=if self==Self::ParseFilename{2}else{1};
                let mode=if args.len()>mode_index{text(mode_index)?}else{"both_slash"};
                let trim=self==Self::ParseFilename&&args.len()>=2&&int(1)?!=0;
                let is_sep=path_separator(mode)?;
                let sep=|c:char|is_sep(c);
                match self{
                    Self::ParseDirname=>{
                        let dir=s.trim_start_matches(sep).split(sep).next().unwrap_or("");
                        push_text(&mut out,dir)?;
                    }
                    Self::ParseDirpath=>{
                        if let Some(i)=s.rfind(sep){
                            let head=&s[..i+1];
                            let trimmed=head.trim_end_matches(sep);
                            push_text(&mut out,if trimmed.is_empty(){head}else{trimmed})?;
                        }
                    }
                    Self::ParseFilename=>{
                        let name=s.rsplit(sep).next().unwrap_or("");
                        let name=if trim{
                            match name.rfind('.') {
                                Some(i) if name[..i].chars().any(|c|c!='.')=>&name[..i],
                                _=>name,
                            }
                        }else{name};
                        push_text(&mut out,name)?;
                    }
                    Self::ParsePath=>{
                        let mut parts=Vec::new();
                        let mut total=0usize;
                        let mut append=|part:&str|->Result<(),String>{
                            if parts.len()>=crate::list::MAX_ELEMENTS{return Err("LIST element limit".into());}
                            total=total.checked_add(part.len()+3+part.bytes().filter(|&b|b==0).count()).ok_or("LIST byte limit")?;
                            if total>crate::text::MAX_BYTES{return Err("LIST byte limit".into());}
                            parts.push(Some(std::sync::Arc::<str>::from(part)));Ok(())
                        };
                        if let Some(c)=s.chars().next().filter(|&c|sep(c)){
                            append(&s[..c.len_utf8()])?;
                        }
                        for part in s.split(sep).filter(|p|!p.is_empty()&&*p!="."){append(part)?;}
                        return Ok(Some(Output::Bytes(crate::list::text_encode(&parts)?)));
                    }
                    _=>unreachable!(),
                }
            }
            Self::Prefix|Self::Suffix|Self::Contains=>{
                let needle=text(1)?;
                let matches=match self{
                    Self::Prefix=>s.starts_with(needle),
                    Self::Suffix=>s.ends_with(needle),
                    _=>s.contains(needle),
                };
                return Ok(Some(Output::Length(i64::from(matches))));
            }
            Self::Instr=>{
                let needle=text(1)?;
                let pos=s.find(needle).map_or(0,|i|s[..i].chars().count()+1);
                return Ok(Some(Output::Length(i64::try_from(pos).map_err(|_|"string position overflow")?)));
            }
            Self::SplitPart=>{
                let sep=text(1)?;let index=int(2)?;
                let mut iter=split_values(s,sep);
                let pos=if index>0{usize::try_from(index-1).ok()}
                    else if index<0{
                        let n=split_values(s,sep).count() as i128;
                        usize::try_from(n+i128::from(index)).ok()
                    }else{None};
                if let Some(v)=pos.and_then(|i|iter.nth(i)){push_text(&mut out,v)?;}
            }
            Self::Split=>{
                let mut values=Vec::new();
                let mut bytes=0usize;
                for v in split_values(s,text(1)?){
                    if values.len()>=crate::list::MAX_ELEMENTS{return Err("LIST element limit".into());}
                    bytes=bytes.checked_add(v.len()+3+v.bytes().filter(|&b|b==0).count()).ok_or("LIST byte limit")?;
                    if bytes>crate::text::MAX_BYTES{return Err("LIST byte limit".into());}
                    values.push(Some(std::sync::Arc::<str>::from(v)));
                }
                return Ok(Some(Output::Bytes(crate::list::text_encode(&values)?)));
            }
            _=>return Err("unsupported string function".into()),
        }
        Ok(Some(Output::Text(out)))
    }
}
#[cfg(test)]
mod string_processing_tests{
    use super::*;
    use StringArg::*;
    fn s(f:Function,args:&[StringArg<'_>])->String{
        let Some(Output::Text(s))=f.apply_string(args).unwrap()else{panic!("text")};s
    }
    #[test]
    fn codepoint_operations_and_limits(){
        assert_eq!(s(Function::Upper,&[Text("äbc")]),"ÄBC");
        assert_eq!(s(Function::Lower,&[Text("ÄBC")]),"äbc");
        assert_eq!(s(Function::Reverse,&[Text("a🦆b")]),"b🦆a");
        assert_eq!(s(Function::Substring,&[Text("a🦆bc"),Int(2),Int(2)]),"🦆b");
        assert_eq!(s(Function::Substring,&[Text("a🦆bc"),Int(-2)]),"bc");
        assert_eq!(s(Function::Left,&[Text("a🦆bc"),Int(2)]),"a🦆");
        assert_eq!(s(Function::Right,&[Text("a🦆bc"),Int(-1)]),"🦆bc");
        assert_eq!(s(Function::Lpad,&[Text("x"),Int(4),Text("äb")]),"äbäx");
        assert_eq!(s(Function::Rpad,&[Text("abc"),Int(2),Text("x")]),"ab");
        assert_eq!(s(Function::Repeat,&[Text("ä"),Int(3)]),"äää");
        assert!(Function::Repeat.apply_string(&[Text("a"),Int(i64::MAX)]).is_err());
        assert_eq!(s(Function::Chr,&[Int(129414)]),"🦆");
        assert!(Function::Chr.apply_string(&[Int(0xd800)]).is_err());
    }
    #[test]
    fn replacement_split_and_null_contract(){
        assert_eq!(s(Function::Replace,&[Text("aba"),Text("a"),Text("xy")]),"xybxy");
        assert_eq!(s(Function::Translate,&[Text("abcd"),Text("abc"),Text("XY")]),"XYd");
        assert_eq!(s(Function::ConcatMany,&[Text("a"),Null,Text("b")]),"ab");
        assert_eq!(s(Function::ConcatWs,&[Text(","),Text("a"),Null,Text(""),Text("b")]),"a,,b");
        assert!(Function::ConcatWs.apply_string(&[Null,Text("a")]).unwrap().is_none());
        assert!(matches!(Function::Instr.apply_string(&[Text("ä🦆x"),Text("x")]),Ok(Some(Output::Length(3)))));
        assert_eq!(s(Function::SplitPart,&[Text("a;b;c"),Text(";"),Int(-1)]),"c");
        assert_eq!(s(Function::SplitPart,&[Text("a;b"),Text(";"),Int(3)]),"");
        let Some(Output::Bytes(v))=Function::Split.apply_string(&[Text("a;;b;"),Text(";")]).unwrap()else{panic!("list")};
        let decoded=crate::list::text_decode(&v).unwrap();
        assert_eq!(decoded.iter().map(|x|x.as_deref()).collect::<Vec<_>>(),vec![Some("a"),Some(""),Some("b"),Some("")]);
        assert!(Function::Upper.apply_string(&[Null]).unwrap().is_none());
    }
}


// Bounded scalar kernels. The edit distance algorithms are independent
// of the SQL dictionary. Unicode units are scalar values; no
// normalization or case folding is implicit. Reference comparison
// against the target DuckDB release is required before claiming parity.
const MAX_EDIT_CELLS:usize=4_194_304;
const MAX_SIMILARITY_UNITS:usize=65_536;
fn similarity(f:Function,s:&str,t:&str,cutoff:f64)->Result<Output,String>{
    let a=s.chars().count();let b=t.chars().count();
    if a>MAX_SIMILARITY_UNITS||b>MAX_SIMILARITY_UNITS{return Err("similarity input limit".into());}
    let a=s.chars().collect::<Vec<_>>();let b=t.chars().collect::<Vec<_>>();
    let length=|v:usize|Output::Length(v as i64);
    // DOUBLE uses the existing ordered native lane representation.
    let score=|v:f64|Output::Length(crate::numeric::double_key(v));
    Ok(match f{
        Function::Hamming=>{
            if a.len()!=b.len(){return Err("hamming requires equal length".into());}
            length(a.iter().zip(&b).filter(|(x,y)|x!=y).count())
        }
        Function::Levenshtein=>length(levenshtein(&a,&b)?),
        Function::Damerau=>length(damerau(&a,&b)?),
        Function::Jaccard=>{
            use std::collections::BTreeSet;
            let x=a.iter().collect::<BTreeSet<_>>();let y=b.iter().collect::<BTreeSet<_>>();
            let intersection=x.intersection(&y).count();
            let union=x.len()+y.len()-intersection;
            if union==0{return Err("jaccard requires nonempty union".into());}
            score(intersection as f64/union as f64)
        }
        Function::Jaro|Function::JaroWinkler=>{
            let mut j=jaro(&a,&b)?;
            if f==Function::JaroWinkler&&j>0.7{
                let prefix=a.iter().zip(&b).take(4).take_while(|(a,b)|a==b).count();
                j+=(prefix as f64)*0.1*(1.0-j);
            }
            score(if j<cutoff{0.0}else{j.min(1.0)})
        }
        _=>return Err("unsupported similarity function".into()),
    })
}
fn levenshtein(mut a:&[char],mut b:&[char])->Result<usize,String>{
    // Trim identical ends; the remaining exact edit distance is
    // unchanged. Keep only the shorter dimension as a rolling row.
    while !a.is_empty()&&!b.is_empty()&&a[0]==b[0]{a=&a[1..];b=&b[1..];}
    while !a.is_empty()&&!b.is_empty()&&a.last()==b.last(){a=&a[..a.len()-1];b=&b[..b.len()-1];}
    if a.len()<b.len(){return levenshtein(b,a);}
    if b.is_empty(){return Ok(a.len());}
    if a.len().saturating_mul(b.len())>MAX_EDIT_CELLS{return Err("edit distance work limit".into());}
    let mut row=(0..=b.len()).collect::<Vec<_>>();
    for (i,&x) in a.iter().enumerate(){
        let mut diagonal=row[0];row[0]=i+1;
        for (j,&y) in b.iter().enumerate(){
            let above=row[j+1];
            row[j+1]=(above+1).min(row[j]+1).min(diagonal+usize::from(x!=y));
            diagonal=above;
        }
    }
    Ok(row[b.len()])
}
// Unrestricted Damerau-Levenshtein, not the more restrictive
// optimal-string-alignment recurrence. Last-occurrence bookkeeping
// permits transpositions across intervening insertions/deletions.
fn damerau(a:&[char],b:&[char])->Result<usize,String>{
    if a==b{return Ok(0);}
    if a.is_empty(){return Ok(b.len());}
    if b.is_empty(){return Ok(a.len());}
    let width=b.len()+2;
    let cells=(a.len()+2).checked_mul(width).ok_or("edit distance size overflow")?;
    if cells>MAX_EDIT_CELLS{return Err("edit distance work limit".into());}
    let inf=a.len()+b.len();
    let mut d=vec![0u32;cells];
    d[0]=inf as u32;
    for i in 0..=a.len(){d[(i+1)*width]=inf as u32;d[(i+1)*width+1]=i as u32;}
    for j in 0..=b.len(){d[j+1]=inf as u32;d[width+j+1]=j as u32;}
    let mut last=std::collections::BTreeMap::<char,usize>::new();
    for i in 1..=a.len(){
        let mut matched=0;
        for j in 1..=b.len(){
            let k=last.get(&b[j-1]).copied().unwrap_or(0);
            let l=matched;
            let cost=if a[i-1]==b[j-1]{matched=j;0}else{1};
            let trans=d[k*width+l]+(i-k-1) as u32+1+(j-l-1) as u32;
            d[(i+1)*width+j+1]=(d[i*width+j]+cost)
                .min(d[(i+1)*width+j]+1).min(d[i*width+j+1]+1).min(trans);
        }
        last.insert(a[i-1],i);
    }
    Ok(d[(a.len()+1)*width+b.len()+1] as usize)
}
fn jaro(a:&[char],b:&[char])->Result<f64,String>{
    if a==b{return Ok(1.0);}
    if a.is_empty()||b.is_empty(){return Ok(0.0);}
    if a.len().saturating_mul(b.len())>MAX_EDIT_CELLS{return Err("similarity work limit".into());}
    let radius=(a.len().max(b.len())/2).saturating_sub(1);
    let mut am=vec![false;a.len()];let mut bm=vec![false;b.len()];
    let mut matches=0usize;
    for (i,&x) in a.iter().enumerate(){
        let start=i.saturating_sub(radius);
        let end=i.saturating_add(radius).saturating_add(1).min(b.len());
        for j in start..end{
            if !bm[j]&&x==b[j]{am[i]=true;bm[j]=true;matches+=1;break;}
        }
    }
    if matches==0{return Ok(0.0);}
    let trans=a.iter().zip(am).filter_map(|(c,m)|m.then_some(c))
        .zip(b.iter().zip(bm).filter_map(|(c,m)|m.then_some(c)))
        .filter(|(x,y)|x!=y).count()/2;
    let m=matches as f64;
    Ok((m/a.len() as f64+m/b.len() as f64+(m-trans as f64)/m)/3.0)
}
fn url_encode(s:&str)->Result<String,String>{
    const HEX:&[u8;16]=b"0123456789ABCDEF";
    let mut out=String::new();
    for b in s.bytes(){
        if b.is_ascii_alphanumeric()||matches!(b,b'-'|b'.'|b'_'|b'~'){
            push_char(&mut out,char::from(b))?;
        }else{
            for c in [b'%',HEX[(b>>4) as usize],HEX[(b&15) as usize]]{push_char(&mut out,char::from(c))?;}
        }
    }
    Ok(out)
}
fn url_decode(s:&str)->Result<String,String>{
    let bytes=s.as_bytes();let mut out=Vec::with_capacity(bytes.len());let mut i=0;
    while i<bytes.len(){
        if bytes[i]==b'%'{
            let hi=bytes.get(i+1).and_then(|&v|nibble(v)).ok_or("invalid percent escape")?;
            let lo=bytes.get(i+2).and_then(|&v|nibble(v)).ok_or("invalid percent escape")?;
            out.push(hi*16+lo);i+=3;
        }else{out.push(bytes[i]);i+=1;}
    }
    String::from_utf8(out).map_err(|_|"invalid UTF-8 percent encoding".into())
}
#[cfg(test)]
mod similarity_url_tests{
    use super::*;
    fn chars(s:&str)->Vec<char>{s.chars().collect()}
    #[test]
    fn exact_edit_distances(){
        assert_eq!(levenshtein(&chars("kitten"),&chars("sitting")),Ok(3));
        assert_eq!(damerau(&chars("duckdb"),&chars("udckbd")),Ok(2));
        // Distinguishes unrestricted Damerau from OSA.
        assert_eq!(damerau(&chars("CA"),&chars("ABC")),Ok(2));
        assert_eq!(levenshtein(&chars("ä🦆"),&chars("äx")),Ok(1));
        assert!(levenshtein(&vec!['a';3000],&vec!['b';3000]).is_err());
    }
    #[test]
    fn scores_and_percent_encoding(){
        let score=|f,a,b,c|match similarity(f,a,b,c).unwrap(){Output::Length(v)=>crate::numeric::double_from_key(v),_=>panic!("score")};
        assert!((score(Function::Jaccard,"duck","luck",0.0)-0.6).abs()<1e-12);
        assert!((score(Function::Jaro,"duck","duckdb",0.0)-8.0/9.0).abs()<1e-12);
        assert!((score(Function::JaroWinkler,"duck","duckdb",0.0)-14.0/15.0).abs()<1e-12);
        assert_eq!(score(Function::Jaro,"duck","duckdb",0.9),0.0);
        let s="https://duckdb.org/ä?q=🦆+x#test";
        let e=url_encode(s).unwrap();
        assert_eq!(e,"https%3A%2F%2Fduckdb.org%2F%C3%A4%3Fq%3D%F0%9F%A6%86%2Bx%23test");
        assert_eq!(url_decode(&e),Ok(s.into()));
        assert_eq!(url_decode("a+b"),Ok("a+b".into()));
        assert!(url_decode("%ZZ").is_err());assert!(url_decode("%FF").is_err());
    }
}


// Resolve both grapheme boundaries with one forward iterator. The
// slices retain original UTF-8 bytes; no normalization is implicit.
fn grapheme_slice(s:&str,start:usize,end:usize)->&str{
    use unicode_segmentation::UnicodeSegmentation;
    if end<=start{return "";}
    let mut boundaries=s.grapheme_indices(true);
    let Some((a,_))=boundaries.nth(start)else{return "";};
    let b=boundaries.nth(end-start-1).map_or(s.len(),|(i,_)|i);
    &s[a..b]
}
fn regexp_escape(s:&str)->Result<String,String>{
    // DuckDB documents RE2-style quoting, including ASCII punctuation
    // such as ':' and '/'. Preserve all non-ASCII UTF-8 characters.
    let mut out=String::new();
    for ch in s.chars(){
        if ch=='\0'{push_text(&mut out,"\\x00")?;}
        else{
            if ch.is_ascii()&&!ch.is_ascii_alphanumeric()&&ch!='_'{push_char(&mut out,'\\')?;}
            push_char(&mut out,ch)?;
        }
    }
    Ok(out)
}

#[cfg(test)]
mod unicode_port_tests{
    use super::*;
    use StringArg::{Text,Int,Null};
    fn text(f:Function,args:&[StringArg<'_>])->String{
        match f.apply_string(args).unwrap(){Some(Output::Text(s))=>s,_=>panic!("expected text")}
    }
    #[test]
    fn canonical_normalization_and_accent_removal(){
        assert_eq!(text(Function::NfcNormalize,&[Text("a\u{308}")]),"ä");
        assert_eq!(text(Function::NfcNormalize,&[Text("\u{1100}\u{1161}")]),"가");
        assert_eq!(text(Function::StripAccents,&[Text("mühleisen")]),"muhleisen");
        assert_eq!(text(Function::StripAccents,&[Text("großmøller ł")]),"großmøller ł");
        assert_eq!(text(Function::StripAccents,&[Text("e\u{301}")]),"e");
        assert_eq!(text(Function::StripAccents,&[Text("가")]),"가");
        assert!(Function::NfcNormalize.apply_string(&[Null]).unwrap().is_none());
    }
    #[test]
    fn extended_graphemes_and_preserved_bytes(){
        let s="🦆🤦🏼‍♂️🤦🏽‍♀️🦆";
        assert!(matches!(Function::LengthGrapheme.apply_string(&[Text(s)]),Ok(Some(Output::Length(4)))));
        assert_eq!(text(Function::SubstringGrapheme,&[Text(s),Int(3),Int(2)]),"🤦🏽‍♀️🦆");
        assert_eq!(text(Function::LeftGrapheme,&[Text(s),Int(2)]),"🦆🤦🏼‍♂️");
        assert_eq!(text(Function::RightGrapheme,&[Text(s),Int(2)]),"🤦🏽‍♀️🦆");
        assert_eq!(text(Function::SubstringGrapheme,&[Text("a\u{308}b"),Int(1),Int(1)]),"a\u{308}");
        assert_eq!(text(Function::SubstringGrapheme,&[Text("🇩🇪🇫🇷"),Int(-1)]),"🇫🇷");
        assert_eq!(text(Function::LeftGrapheme,&[Text("a\r\nb"),Int(-1)]),"a\r\n");
        assert_eq!(text(Function::RightGrapheme,&[Text(""),Int(i64::MAX)]),"");
    }
    #[test]
    fn escape_and_resource_bounds(){
        assert_eq!(regexp_escape("https://duckdb.org"),Ok(r"https\:\/\/duckdb\.org".into()));
        assert_eq!(regexp_escape("a\0b"),Ok(r"a\x00b".into()));
        assert_eq!(regexp_escape("ä🦆_"),Ok("ä🦆_".into()));
        assert_eq!(Function::NfcNormalize.similarity_work(&[Text("abc")]),Some(13));
        assert_eq!(Function::LengthGrapheme.similarity_work(&[Null]),Some(0));
    }
}

#[cfg(test)]
mod text_length_compatibility_tests{
    use super::*;
    #[test]
    fn bytes_characters_and_bits_are_distinct(){
        let text="aé🦆e\u{301}";
        assert!(matches!(Function::Strlen.apply(text.as_bytes(),None),Ok(Output::Length(10))));
        assert!(matches!(Function::CharLength.apply(text.as_bytes(),None),Ok(Output::Length(5))));
        assert!(matches!(Function::TextBitLength.apply(text.as_bytes(),None),Ok(Output::Length(80))));
        assert!(matches!(Function::CharLength.apply(b"",None),Ok(Output::Length(0))));
        assert!(Function::CharLength.apply(&[0xff],None).is_err());
    }
}

#[cfg(test)]
mod scalar_text_predicate_tests{
    use super::*;
    use StringArg::*;
    #[test]
    fn exact_text_predicates_and_null_propagation(){
        for (f,needle,want) in [(Function::Prefix,"ä",1),(Function::Suffix,"x",1),(Function::Contains,"🦆",1),(Function::Contains,"z",0),(Function::Prefix,"",1),(Function::Suffix,"",1)]{
            assert!(matches!(f.apply_string(&[Text("ä🦆x"),Text(needle)]),Ok(Some(Output::Length(n))) if n==want));
            assert!(matches!(f.apply_string(&[Text("ä🦆x"),Null]),Ok(None)));
            assert_eq!(f.result_type(&[LogicalType::Varchar,LogicalType::Varchar]),Some(LogicalType::Boolean));
        }
    }
}

fn path_separator(mode:&str)->Result<fn(char)->bool,String>{
    Ok(match mode{
        "both_slash"=>|c|c=='/'||c=='\\',
        "forward_slash"=>|c|c=='/',
        "backslash"=>|c|c=='\\',
        "system"=>|c|c==std::path::MAIN_SEPARATOR,
        _=>return Err("invalid path separator mode".into()),
    })
}

#[cfg(test)]
mod path_scalar_tests{
    use super::*;
    use StringArg::*;
    fn text(f:Function,args:&[StringArg<'_>])->String{
        let Some(Output::Text(s))=f.apply_string(args).unwrap()else{panic!("text");};s
    }
    #[test]
    fn path_components_and_separator_modes(){
        assert_eq!(text(Function::ParseDirname,&[Text("path/to/file.csv")]),"path");
        assert_eq!(text(Function::ParseDirpath,&[Text("path/to/file.csv"),Text("forward_slash")]),"path/to");
        assert_eq!(text(Function::ParseFilename,&[Text("path/to/file.csv"),Int(1),Text("forward_slash")]),"file");
        assert_eq!(text(Function::ParseFilename,&[Text("dir\\ä.txt"),Int(0)]),"ä.txt");
        assert_eq!(text(Function::ParseFilename,&[Text("dir\\ä.txt"),Int(0),Text("forward_slash")]),"dir\\ä.txt");
        assert!(Function::ParseDirname.apply_string(&[Text("a/b"),Text("bad")]).is_err());
        assert!(matches!(Function::ParsePath.apply_string(&[Null]),Ok(None)));
    }
}
