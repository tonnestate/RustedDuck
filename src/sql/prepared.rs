//! Lexical prepared templates. Bound values become literal tokens, never
//! text concatenated into executable SQL. Schema binding is per execution.
use super::{lex_mode,parse_tokens,Token,Statement,StatementKind,LogicalType};
use std::collections::{BTreeMap,BTreeSet};

pub const MAX_PREPARED_PARAMETERS:usize=1024;
const MAX_BOUND_BYTES:usize=1_048_576;
#[derive(Clone,Debug)]
pub enum ParameterValue{
    Null,Boolean(bool),Signed(i128),Unsigned(u128),Double(f64),
    Decimal(crate::numeric::Decimal),Text(String),
    /// Validated domain plus its canonical logical literal. Use
    /// typed_text or blob to construct; execution validates again.
    TypedText(LogicalType,String),
    Structured(super::StructuredParameter),
}
impl ParameterValue{
    pub fn admission_bytes(&self)->usize{
        match self{
            Self::Text(s)=>s.len().saturating_mul(2).saturating_add(2),
            Self::TypedText(_,s)=>s.len().saturating_mul(2).saturating_add(128),
            Self::Structured(p)=>p.admission_bytes(),
            _=>128,
        }
    }
    pub fn typed_text(ty:LogicalType,text:&str)->Result<Self,String>{
        let (_,canonical)=canonical_typed(ty,text)?;
        Ok(Self::TypedText(ty,canonical))
    }
    pub fn structured(schema:&crate::nested::NestedType,value:&crate::nested::NestedValue)->Result<Self,String>{
        super::StructuredParameter::new(schema,value).map(Self::Structured)
    }
    pub fn structured_packet(bytes:&[u8])->Result<Self,String>{
        super::StructuredParameter::from_packet(bytes).map(Self::Structured)
    }
    pub fn structured_json(ty:&str,json:&str)->Result<Self,String>{
        super::StructuredParameter::from_json(ty,json).map(Self::Structured)
    }
    pub fn blob(bytes:&[u8])->Result<Self,String>{
        if bytes.len()>MAX_BOUND_BYTES/2{return Err("BLOB parameter byte limit".into());}
        Self::typed_text(LogicalType::Blob,&crate::blob::format(bytes))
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
            Self::Structured(p)=>p.tokens(),
            Self::TypedText(ty,s)=>{
                let (name,text)=canonical_typed(*ty,s)?;
                vec![Token::Word(name.into()),Token::Text(text)]
            },
        })
    }
}
// Canonicalization uses the native domain codecs. No executable SQL
// is accepted here. Reject excess fractional precision rather than
// silently truncating client-provided timestamp values.
pub(super) fn canonical_typed(ty:LogicalType,text:&str)->Result<(&'static str,String),String>{
    use LogicalType::*;
    use crate::temporal as t;
    if text.len()>MAX_BOUND_BYTES{return Err("typed parameter byte limit".into());}
    let digits=match ty{Time|Timestamp|TimestampTz|TimeTz=>Some(6),TimestampS=>Some(0),TimestampMs=>Some(3),TimestampNs=>Some(9),_=>None};
    if let Some(max)=digits{
        if let Some((_,tail))=text.split_once('.'){
            if tail.bytes().take_while(|c|c.is_ascii_digit()).skip(max).any(|c|c!=b'0'){
                return Err("temporal parameter would lose fractional precision".into());
            }
        }
    }
    let (name,value)=match ty{
        Date=>("date",t::format_date(t::parse_date(text)?)),
        Time=>("time",t::format_time(t::parse_time(text)?)),
        Timestamp=>("timestamp",t::format_timestamp(t::parse_timestamp(text)?)),
        TimestampS|TimestampMs|TimestampNs=>{
            let coordinate=t::parse_coordinate(ty,text)?;
            let name=match ty{TimestampS=>"timestamp_s",TimestampMs=>"timestamp_ms",_=>"timestamp_ns"};
            let s=t::format_precise_timestamp(ty,coordinate);
            if t::parse_coordinate(ty,&s)?!=coordinate{return Err("timestamp cannot roundtrip".into());}
            (name,s)
        }
        TimestampTz=>("timestamptz",t::format_timestamp_tz(t::parse_timestamp_tz(text)?)),
        TimeTz=>("timetz",t::format_time_tz(t::parse_time_tz(text)?)),
        Interval=>("interval",t::Interval::parse(text)?.format()),
        Uuid=>("uuid",crate::uuid::format(crate::uuid::parse(text)?)),
        Blob=>("blob",crate::blob::format(&crate::blob::parse(text)?)),
        BitString=>{crate::bitstring::BitString::parse(text)?;("bitstring",text.to_owned())},
        _=>return Err("unsupported typed text parameter domain".into()),
    };
    if value.len().saturating_mul(2).saturating_add(128)>MAX_BOUND_BYTES{
        return Err("typed parameter expanded byte limit".into());
    }
    Ok((name,value))
}
#[derive(Clone)]
enum Part{Literal(Token),Parameter(usize)}
#[derive(Clone)]
pub struct PreparedSql{parts:Vec<Part>,names:Vec<String>,source_bytes:usize,kind:StatementKind}
impl PreparedSql{
    pub fn new(source:&str)->Result<Self,String>{
        let mut tokens=lex_mode(source,true)?;
        if tokens.last()==Some(&Token::Semi){tokens.pop();}
        if tokens.is_empty()||tokens.iter().any(|t|*t==Token::Semi){
            return Err("prepare requires exactly one statement".into());
        }
        let statement_kind=StatementKind::from_head(tokens.first()).ok_or("unsupported prepared statement kind")?;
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
        if statement_kind.requires_no_parameters()&&!names.is_empty(){
            return Err("parameters are not admitted in prepared DDL or transaction control".into());
        }
        Ok(Self{parts,names,source_bytes:source.len(),kind:statement_kind})
    }
    pub(crate) fn statement_kind(&self)->StatementKind{self.kind}
    pub fn parameter_count(&self)->usize{self.names.len()}
    pub fn parameter_name(&self,index:usize)->Option<&str>{self.names.get(index).map(String::as_str)}
    /// Infer only domains witnessed by every occurrence of a parameter.
    /// No execution, callback, or value-dependent coercion takes place.
    pub(crate) fn infer_parameter_types(&self,aliases:&BTreeMap<String,LogicalType>,
        table:impl Fn(&str)->Option<Vec<(String,LogicalType)>>)->Vec<Option<LogicalType>>{
        use super::{Parser,Input,InsertCell,Condition,Name,Scalar,Item,Select,MergeSource,MergeAction,MergeMatch};
        const MARKER:&str="\0rd_parameter_occurrence:";
        let mut evidence=vec![None;self.parts.len()];
        let word=|i:usize,w:&str|matches!(self.parts.get(i),Some(Part::Literal(Token::Word(s))) if s==w);
        // Parse the complete type with the ordinary type grammar. The
        // narrow CAST(parameter AS type) shape excludes expression operands.
        for (i,p) in self.parts.iter().enumerate(){
            if !matches!(p,Part::Parameter(_))||i<2||!(word(i-2,"cast")||word(i-2,"try_cast"))||
                !matches!(self.parts.get(i-1),Some(Part::Literal(Token::L)))||!word(i+1,"as"){continue;}
            let mut depth=0usize;let mut tokens=Vec::new();let mut closed=false;
            for part in self.parts.iter().skip(i+2).take(4096){
                let Part::Literal(t)=part else{break;};
                match t{
                    Token::L=>depth+=1,
                    Token::R if depth==0=>{closed=true;break;},
                    Token::R=>depth-=1,
                    _=>{},
                }
                tokens.push(t.clone());
            }
            if !closed{continue;}
            let mut parser=Parser{tokens,at:0,boolean_nodes:0,scalar_nodes:0,values_nodes:0,with_depth:0,aliases,having_aggregates:None};
            if let Ok(ty)=parser.logical_type(){if parser.peek().is_none(){evidence[i]=Some(ty);}}
        }
        // Substitute a unique, non-executable literal per occurrence to
        // recover target positions through the existing AST. Original SQL
        // text can contain NULs inside quotes, so disallow marker collisions.
        let collision=self.parts.iter().any(|p|matches!(p,Part::Literal(Token::Text(s)) if s.contains(MARKER)));
        if !collision{
            let tokens=self.parts.iter().enumerate().map(|(i,p)|match p{
                Part::Literal(t)=>t.clone(),Part::Parameter(_)=>Token::Text(format!("{MARKER}{i}")),
            }).collect();
            let marker=|s:&str|s.strip_prefix(MARKER).and_then(|s|s.parse::<usize>().ok())
                .filter(|&i|matches!(self.parts.get(i),Some(Part::Parameter(_))));
            fn col(columns:&[(String,LogicalType)],name:&str)->Option<LogicalType>{
                let mut matches=columns.iter().filter(|(n,_)|n==name);
                let (_,ty)=matches.next()?;
                if matches.next().is_some(){None}else{Some(*ty)}
            }
            type Columns=Vec<(String,LogicalType)>;
            type Scope=Vec<(String,Columns)>;
            fn resolve(scope:&[(String,Columns)],name:&Name)->Option<LogicalType>{
                let mut found=None;
                for (alias,columns) in scope{
                    if name.qualifier.as_ref().is_some_and(|q|q!=alias){continue;}
                    for (column,ty) in columns{
                        if column==&name.column{
                            if found.is_some(){return None;}
                            found=Some(*ty);
                        }
                    }
                }
                found
            }
            fn condition(c:&Condition,resolve:&impl Fn(&Name)->Option<LogicalType>,
                marker:&impl Fn(&str)->Option<usize>,evidence:&mut[Option<LogicalType>]){
                match c{
                    Condition::TextCompare(name,_,text)=>{
                        if let Some(i)=marker(text){evidence[i]=resolve(name);}
                    }
                    Condition::And(a,b)|Condition::Or(a,b)=>{
                        condition(a,resolve,marker,evidence);condition(b,resolve,marker,evidence);
                    }
                    Condition::Not(a)=>condition(a,resolve,marker,evidence),
                    _=>{},
                }
            }
            fn direct(e:&Scalar,ty:Option<LogicalType>,marker:&impl Fn(&str)->Option<usize>,
                evidence:&mut[Option<LogicalType>]){
                if let Scalar::TextLiteral(s)=e{
                    if let (Some(i),Some(ty))=(marker(s),ty){evidence[i]=Some(ty);}
                }
            }
            fn operand_type(e:&Scalar,resolve:&impl Fn(&Name)->Option<LogicalType>)->Option<LogicalType>{
                match e{Scalar::Column(n)=>resolve(n),Scalar::Cast(_,ty,_)=>Some(*ty),_=>None}
            }
            fn comparison(a:&Scalar,b:&Scalar,resolve:&impl Fn(&Name)->Option<LogicalType>,
                marker:&impl Fn(&str)->Option<usize>,evidence:&mut[Option<LogicalType>]){
                direct(a,operand_type(b,resolve),marker,evidence);
                direct(b,operand_type(a,resolve),marker,evidence);
            }
            fn predicate(e:&Scalar,resolve:&impl Fn(&Name)->Option<LogicalType>,
                marker:&impl Fn(&str)->Option<usize>,evidence:&mut[Option<LogicalType>]){
                match e{
                    Scalar::ListCall(crate::list::Function::Comparison(_),args) if args.len()==2=>{
                        comparison(&args[0],&args[1],resolve,marker,evidence);
                    }
                    Scalar::Logic(_,a,b)=>{predicate(a,resolve,marker,evidence);predicate(b,resolve,marker,evidence);}
                    Scalar::Not(a)=>predicate(a,resolve,marker,evidence),
                    _=>{},
                }
            }
            // The registration snapshot is entered by the connection.
            // Inspect signatures only: no overload ranking, implicit
            // conversion, bind callback, or constant folding is executed.
            fn external(e:&Scalar,marker:&impl Fn(&str)->Option<usize>,evidence:&mut[Option<LogicalType>]){
                match e{
                    Scalar::BinaryCall(f,args)=>{
                        if let crate::blob::Function::External(name)=f{
                            let candidates=crate::bindings::foreign_scalar::candidates(name,args.len());
                            for (i,arg) in args.iter().enumerate(){
                                let ty=candidates.first().and_then(|spec|spec.parameter(i));
                                if ty.is_some()&&candidates.iter().all(|spec|spec.parameter(i)==ty){
                                    direct(arg,ty,marker,evidence);
                                }
                            }
                        }
                        for arg in args{external(arg,marker,evidence);}
                    }
                    Scalar::ListCall(_,args)|Scalar::TemporalCall(_,args)=>{
                        for arg in args{external(arg,marker,evidence);}
                    }
                    Scalar::Cast(a,..)|Scalar::Not(a)|Scalar::TemporalPart(_,a,_)=>external(a,marker,evidence),
                    Scalar::Binary(_,a,b)|Scalar::Logic(_,a,b)|Scalar::TemporalDiff(_,a,b,_)=>{
                        external(a,marker,evidence);external(b,marker,evidence);
                    }
                    _=>{},
                }
            }
            // Metadata scopes contain no rows. A failed or unsupported
            // CTE still shadows a persistent table with the same name.
            type LocalSchemas=BTreeMap<String,Option<Columns>>;
            fn relation_schema(name:&str,locals:&LocalSchemas,table:&dyn Fn(&str)->Option<Columns>)->Option<Columns>{
                if let Some(base)=name.strip_prefix("\0main."){return table(base);}
                match locals.get(name){Some(schema)=>schema.clone(),None=>table(name)}
            }
            fn named_schema(mut columns:Columns,names:Option<&[String]>)->Option<Columns>{
                if let Some(names)=names{
                    if names.len()!=columns.len(){return None;}
                    for ((name,_),alias) in columns.iter_mut().zip(names){*name=alias.clone();}
                }
                if columns.is_empty()||columns.len()>256||
                    columns.iter().any(|(n,_)|!super::catalog_identifier(n))||
                    columns.iter().map(|(n,_)|n).collect::<BTreeSet<_>>().len()!=columns.len(){return None;}
                Some(columns)
            }
            fn output_schema(q:&Select,scope:&Scope)->Option<Columns>{
                let mut out=Vec::new();
                for (i,item) in q.items.iter().enumerate(){
                    let alias=q.aliases.get(i).and_then(|a|a.as_ref());
                    let (name,ty)=match item{
                        Item::Star=>{
                            for (_,columns) in scope{
                                if out.len().saturating_add(columns.len())>256{return None;}
                                out.extend(columns.iter().cloned());
                            }
                            continue;
                        }
                        Item::Column(n)=>(n.column.clone(),resolve(scope,n)?),
                        Item::Expression(Scalar::Cast(e,ty,try_cast))=>
                            (Scalar::Cast(e.clone(),*ty,*try_cast).label(),*ty),
                        Item::Aggregate(super::Agg::Count,n)=>{
                            if let Some(n)=n{resolve(scope,n)?;}
                            (format!("count({})",n.as_ref().map_or("*",|n|n.column.as_str())),LogicalType::BigInt)
                        }
                        Item::Aggregate(a,Some(n)) if alias.is_some()=>
                            (alias?.clone(),crate::database::metadata_aggregate_type(*a,resolve(scope,n)?)?),
                        Item::AggregateExpression(a,e) if alias.is_some()=>
                            (alias?.clone(),crate::database::metadata_aggregate_type(*a,
                                crate::database::metadata_expression_type(e,scope)?)?),
                        Item::Expression(e) if alias.is_some()=>
                            (alias?.clone(),crate::database::metadata_expression_type(e,scope)?),
                        _=>return None,
                    };
                    out.push((alias.cloned().unwrap_or(name),ty));
                    if out.len()>256{return None;}
                }
                Some(out)
            }
            // Traverse only bounded native SELECT scopes, never run a
            // query to discover its schema. Unsupported schemas remain
            // opaque, while their independently known predicates may
            // still contribute evidence.
            fn select(q:&Select,table:&dyn Fn(&str)->Option<Columns>,
                aliases:&BTreeMap<String,LogicalType>,outer:&LocalSchemas,depth:usize,budget:&mut usize,
                marker:&impl Fn(&str)->Option<usize>,evidence:&mut[Option<LogicalType>])->Option<Columns>{
                if depth>=16||*budget==0{return None;}
                *budget-=1;
                let mut locals=outer.clone();
                for cte in &q.ctes{
                    let schema=if cte.recursive{
                        // The native anchor determines candidate types.
                        // UNION ALL exposes raw candidates to the next
                        // round; UNION and recurring.name expose finalized
                        // payload types. Infer one schema pass, not rounds.
                        let charge=1+cte.source.items.len()+cte.source.set_ops.len();
                        if *budget<charge{None}else{
                            *budget-=charge;
                            let saved=evidence.to_vec();
                            let inferred=(||{
                                match crate::database::metadata_recursive_parts(cte,aliases)?{
                                    None=>select(&cte.source,table,aliases,&locals,depth+1,budget,marker,evidence)
                                        .and_then(|c|named_schema(c,cte.columns.as_deref())),
                                    Some((anchor,op,term))=>{
                                        let anchor=named_schema(select(&anchor,table,aliases,&locals,depth+1,budget,marker,evidence)?,
                                            cte.columns.as_deref())?;
                                        let result=crate::database::metadata_recursive_schema(cte,&anchor)?;
                                        let mut round=locals.clone();
                                        round.insert(cte.name.clone(),Some(if op.all{anchor.clone()}else{result.clone()}));
                                        round.insert(super::recurring_name(&cte.name),Some(result.clone()));
                                        let candidate=select(&term,table,aliases,&round,depth+1,budget,marker,evidence)?;
                                        if !crate::database::metadata_recursive_compatible(&anchor,&candidate){return None;}
                                        Some(result)
                                    }
                                }
                            })();
                            if inferred.is_none(){evidence.copy_from_slice(&saved);}
                            inferred
                        }
                    }else{
                        select(&cte.source,table,aliases,&locals,depth+1,budget,marker,evidence)
                            .and_then(|c|named_schema(c,cte.columns.as_deref()))
                    };
                    locals.insert(cte.name.clone(),schema);
                }
                let mut seen=BTreeSet::new();let mut scope=Some(Vec::new());
                if q.using_join.is_some()||q.asof||q.positional||q.joins.iter().any(|j|j.existence()){scope=None;}
                for r in &q.relations{
                    let schema=if let Some(d)=&r.derived{
                        if d.lateral{None}else{
                            // The parser already validated the captured
                            // token roundtrip, including literal markers.
                            let charge=1+d.query.len()/4096;
                            if *budget<charge{None}else{
                                *budget-=charge;
                                match super::parse_with_types(&d.query,aliases){
                                    Ok(Statement::Select(inner))=>select(&inner,table,aliases,&locals,depth+1,budget,marker,evidence)
                                        .and_then(|c|if r.alias=="\0.set_operand"{Some(c)}else{named_schema(c,d.columns.as_deref())}),
                                    _=>None,
                                }
                            }
                        }
                    }else if r.alias=="\0.scalar_unit"{
                        Some(Vec::new())
                    }else if r.json_source.is_some()||r.series_source.is_some()||r.unnest_source.is_some()||r.ppr_source.is_some(){None}
                    else{relation_schema(&r.table,&locals,table)};
                    if !seen.insert(r.alias.clone()){scope=None;}
                    if let Some(columns)=schema{
                        if let Some(s)=&mut scope{s.push((r.alias.clone(),columns));}
                    }else{scope=None;}
                }
                if let Some(scope)=&scope{
                    let all=|n:&Name|resolve(scope,n);
                    if let Some(c)=&q.filter{condition(c,&all,marker,evidence);}
                    for (stage,a,_,b) in &q.join_expressions{
                        if let Some(prefix)=scope.get(..=*stage){
                            comparison(a,b,&|n|resolve(prefix,n),marker,evidence);
                        }
                    }
                    for (stage,e) in &q.join_predicates{
                        if let Some(prefix)=scope.get(..=*stage){
                            predicate(e,&|n|resolve(prefix,n),marker,evidence);
                        }
                    }
                    for item in &q.items{
                        if let Item::Expression(e)=item{predicate(e,&all,marker,evidence);}
                    }
                }
                for item in &q.items{
                    if let Item::Expression(e)|Item::AggregateExpression(_,e)=item{external(e,marker,evidence);}
                }
                let mut output=scope.as_ref().and_then(|s|output_schema(q,s));
                for (op,branch) in &q.set_ops{
                    let right=select(branch,table,aliases,&locals,depth+1,budget,marker,evidence);
                    // Share the execution engine's lossless domain and
                    // name alignment; never guess a common type.
                    output=output.as_ref().zip(right.as_ref()).and_then(|(l,r)|
                        crate::database::metadata_set_schema(*op,l,r));
                }
                output
            }
            fn target_domains(columns:&Columns,target:Option<&[String]>)->Option<Vec<LogicalType>>{
                if let Some(target)=target{
                    if target.iter().collect::<BTreeSet<_>>().len()!=target.len(){return None;}
                    target.iter().map(|n|col(columns,n)).collect()
                }else{Some(columns.iter().map(|(_,ty)|*ty).collect())}
            }
            if let Ok(stmt)=parse_tokens(tokens,aliases){
                let stmt=match stmt{Statement::Returning(inner,_)=>*inner,other=>other};
                match stmt{
                    Statement::Insert(name,target,rows,_)=>{
                        if let Some(columns)=table(&name){
                            let target=target.unwrap_or_else(||columns.iter().map(|(n,_)|n.clone()).collect());
                            let domains=target.iter().map(|n|col(&columns,n)).collect::<Option<Vec<_>>>();
                            if let Some(domains)=domains{
                                if target.iter().collect::<BTreeSet<_>>().len()==target.len()&&rows.iter().all(|r|r.len()==domains.len()){
                                    for row in rows{
                                        for (cell,ty) in row.into_iter().zip(domains.iter().copied()){
                                            if let InsertCell::Value(Some(Input::Text(s)))=cell{
                                                if let Some(i)=marker(&s){evidence[i]=Some(ty);}
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    Statement::Update(name,assignments,filter)=>{
                        if let Some(columns)=table(&name){
                            for (column,value) in assignments{
                                if let Some(Input::Text(s))=value{if let Some(i)=marker(&s){evidence[i]=col(&columns,&column);}}
                            }
                            if let Some(c)=filter{
                                let alias=super::object_leaf(&name);
                                condition(&c,&|n|if n.qualifier.as_deref().map_or(true,|q|q==alias){col(&columns,&n.column)}else{None},&marker,&mut evidence);
                            }
                        }
                    }
                    Statement::Delete(name,filter)=>{
                        if let (Some(columns),Some(c))=(table(&name),filter){
                            let alias=super::object_leaf(&name);
                            condition(&c,&|n|if n.qualifier.as_deref().map_or(true,|q|q==alias){col(&columns,&n.column)}else{None},&marker,&mut evidence);
                        }
                    }
                    Statement::Select(q)=>{select(&q,&table,aliases,&LocalSchemas::new(),0,&mut 4096,&marker,&mut evidence);},
                    Statement::InsertSelect(name,target,by_name,q,_)=>{
                        select(&q,&table,aliases,&LocalSchemas::new(),0,&mut 4096,&marker,&mut evidence);
                        // A single, explicit projection has stable target
                        // positions. Star expansion and set-output coercion
                        // are intentionally not inferred here.
                        if q.set_ops.is_empty()&&!q.items.iter().any(|i|matches!(i,Item::Star)){
                            if let Some(columns)=table(&name){
                                let domains=if by_name{
                                    let names=q.aliases.iter().cloned().collect::<Option<Vec<_>>>();
                                    names.as_deref().and_then(|n|target_domains(&columns,Some(n)))
                                }else{target_domains(&columns,target.as_deref())};
                                if let Some(domains)=domains{
                                    if domains.len()==q.items.len(){
                                        for (item,ty) in q.items.iter().zip(domains){
                                            if let Item::Expression(e)=item{direct(e,Some(ty),&marker,&mut evidence);}
                                        }
                                    }
                                }
                            }
                        }
                    }
                    Statement::Merge(name,spec)=>{
                        if let Some(target)=table(&name){
                            let source=match &spec.source{
                                MergeSource::Table(n)=>table(n),
                                MergeSource::Query(sql)=>match super::parse_with_types(sql,aliases){
                                    Ok(Statement::Select(q))=>select(&q,&table,aliases,&LocalSchemas::new(),0,&mut 4096,&marker,&mut evidence)
                                        .and_then(|c|named_schema(c,None)),
                                    _=>None,
                                },
                            };
                            if spec.target_alias!=spec.source_alias{
                                if let Some(source)=source{
                                    let both=vec![(spec.target_alias.clone(),target.clone()),(spec.source_alias.clone(),source)];
                                    predicate(&spec.on,&|n|resolve(&both,n),&marker,&mut evidence);
                                    for clause in &spec.clauses{
                                        let visible=match clause.kind{
                                            MergeMatch::Matched=>both.as_slice(),
                                            MergeMatch::MissingTarget=>&both[1..],
                                            MergeMatch::MissingSource=>&both[..1],
                                        };
                                        if let Some(guard)=&clause.guard{predicate(guard,&|n|resolve(visible,n),&marker,&mut evidence);}
                                    }
                                }
                                for clause in &spec.clauses{
                                    match &clause.action{
                                        MergeAction::Update(Some(assignments))=>{
                                            for (name,e) in assignments{if let Some(e)=e{direct(e,col(&target,name),&marker,&mut evidence);}}
                                        }
                                        MergeAction::Insert{columns,values:Some(values),by_name:false}=>{
                                            if let Some(domains)=target_domains(&target,columns.as_deref()){
                                                if domains.len()==values.len(){
                                                    for (e,ty) in values.iter().zip(domains){if let Some(e)=e{direct(e,Some(ty),&marker,&mut evidence);}}
                                                }
                                            }
                                        }
                                        _=>{},
                                    }
                                }
                            }
                        }
                    }
                    _=>{},
                }
            }
        }
        let mut inferred=vec![None;self.names.len()];
        let mut unresolved=vec![false;self.names.len()];
        for (p,ty) in self.parts.iter().zip(evidence){
            if let Part::Parameter(index)=p{
                match ty{
                    None=>unresolved[*index]=true,
                    Some(ty)=>{if inferred[*index].is_some_and(|old|old!=ty){unresolved[*index]=true;}else{inferred[*index]=Some(ty);}}
                }
            }
        }
        for (ty,unknown) in inferred.iter_mut().zip(unresolved){if unknown{*ty=None;}}
        inferred
    }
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
        // All statement categories in the admitted native grammar now
        // share the existing snapshot-bound execution path. Parameter
        // tokens are still allowed only for queries and data mutations.
        if !values.is_empty()&&!matches!(&stmt,Statement::Select(_)|Statement::Insert(..)|Statement::InsertSelect(..)|
            Statement::Update(..)|Statement::Delete(..)|Statement::Merge(..)|Statement::Returning(..)){
            return Err("parameters require a query or data mutation".into());
        }
        Ok(stmt)
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use crate::database::{MvccDatabase,ResultSet,Value};
    #[test]
    fn inference_uses_exact_casts_and_native_target_positions_without_execution(){
        use LogicalType as T;
        let aliases=BTreeMap::new();
        let table=|name:&str|(name=="t").then(||vec![("id".into(),T::BigInt),("s".into(),T::Varchar)]);
        let infer=|sql|PreparedSql::new(sql).unwrap().infer_parameter_types(&aliases,table);
        assert_eq!(infer("INSERT INTO t(s,id) VALUES (?,?),(?,?)"),vec![Some(T::Varchar),Some(T::BigInt),Some(T::Varchar),Some(T::BigInt)]);
        assert_eq!(infer("UPDATE t SET s=? WHERE id=?"),vec![Some(T::Varchar),Some(T::BigInt)]);
        assert_eq!(infer("SELECT id FROM t AS x WHERE x.id BETWEEN ? AND ?"),vec![Some(T::BigInt);2]);
        assert_eq!(infer("DELETE FROM t WHERE id IN ($x,$x)"),vec![Some(T::BigInt)]);
        assert_eq!(infer("INSERT INTO t VALUES ($x,$x)"),vec![None]);
        assert_eq!(infer("SELECT CAST($x AS BIGINT),TRY_CAST($x AS VARCHAR)"),vec![None]);
        assert_eq!(infer("SELECT CAST($x AS BIGINT),$x"),vec![None]);
        assert_eq!(infer("SELECT CAST(? AS BIGINT),TRY_CAST(? AS DECIMAL(18,3)),?"),vec![Some(T::BigInt),Some(T::Decimal(crate::numeric::DecimalType::new(18,3).unwrap())),None]);
        assert_eq!(infer("SELECT id FROM t WHERE id=? UNION ALL SELECT id FROM t"),vec![Some(T::BigInt)]);
        assert_eq!(infer("SELECT CAST(?+1 AS BIGINT)"),vec![None]);
    }
    #[test]
    fn inference_preserves_cte_shadowing_derived_aliases_and_branch_scopes(){
        use LogicalType as T;
        let table=|name:&str|match name{
            "t"=>Some(vec![("id".into(),T::BigInt),("s".into(),T::Varchar)]),
            "u"=>Some(vec![("id".into(),T::Integer),("v".into(),T::Date)]),
            _=>None,
        };
        let infer=|sql|PreparedSql::new(sql).unwrap().infer_parameter_types(&BTreeMap::new(),table);
        assert_eq!(infer("WITH a AS (SELECT id FROM t WHERE s=?), b(k) AS (SELECT * FROM a) SELECT k FROM b WHERE k=?"),
            vec![Some(T::Varchar),Some(T::BigInt)]);
        assert_eq!(infer("WITH t AS (SELECT id FROM u) SELECT a.id FROM t a JOIN main.t b ON a.id=b.id WHERE a.id=? AND b.id=?"),
            vec![Some(T::Integer),Some(T::BigInt)]);
        assert_eq!(infer("WITH t AS (SELECT missing AS id FROM u) SELECT id FROM t WHERE id=?"),vec![None]);
        assert_eq!(infer("WITH t AS (SELECT id FROM t) SELECT id FROM t WHERE id=?"),vec![Some(T::BigInt)]);
        assert_eq!(infer("SELECT d.k FROM (SELECT id FROM u WHERE v=?) AS d(k) WHERE d.k=?"),vec![Some(T::Date),Some(T::Integer)]);
        assert_eq!(infer("WITH q AS (SELECT CAST(1 AS SMALLINT) AS k) SELECT k FROM q WHERE k=?"),vec![Some(T::SmallInt)]);
        assert_eq!(infer("WITH q AS (SELECT COUNT(*) AS n FROM t) SELECT n FROM q WHERE n=?"),vec![Some(T::BigInt)]);
        assert_eq!(infer("WITH q AS (SELECT COUNT(*) FROM t) SELECT \"count(*)\" FROM q WHERE \"count(*)\"=?"),vec![Some(T::BigInt)]);
        assert_eq!(infer("WITH q AS (SELECT id FROM t UNION ALL SELECT id FROM t) SELECT id FROM q WHERE id=?"),vec![Some(T::BigInt)]);
        assert_eq!(infer("WITH q AS (SELECT id FROM t UNION ALL SELECT id FROM u) SELECT id FROM q WHERE id=?"),vec![Some(T::BigInt)]);
        assert_eq!(infer("WITH q AS (SELECT id,s FROM t UNION ALL BY NAME SELECT id,v FROM u) SELECT id FROM q WHERE id=? AND v=? AND s=?"),
            vec![Some(T::BigInt),Some(T::Date),Some(T::Varchar)]);
        assert_eq!(infer("WITH q AS (SELECT id AS x FROM t UNION ALL SELECT v FROM u) SELECT x FROM q WHERE x=?"),vec![None]);
        assert_eq!(infer("WITH q AS (SELECT id+1 AS x FROM t) SELECT x FROM q WHERE x=?"),vec![Some(T::BigInt)]);
        assert_eq!(infer("WITH q AS (SELECT SUM(id) AS x FROM t) SELECT x FROM q WHERE x=?"),vec![Some(T::HugeInt)]);
        assert_eq!(infer("WITH q AS (SELECT MIN(v) AS x FROM u) SELECT x FROM q WHERE x=?"),vec![Some(T::Date)]);
        assert_eq!(infer("WITH q AS (SELECT COUNT(missing) AS x FROM t) SELECT x FROM q WHERE x=?"),vec![None]);
        assert_eq!(infer("SELECT d.id FROM (SELECT id,id FROM t) AS d WHERE d.id=?"),vec![None]);
        assert_eq!(infer("WITH RECURSIVE t(id) AS (SELECT id FROM u UNION ALL SELECT id FROM t) SELECT id FROM t WHERE id=?"),vec![Some(T::Integer)]);
        assert_eq!(infer("SELECT d.k FROM (SELECT id FROM t) AS d(k,k) WHERE d.k=?"),vec![None]);
        assert_eq!(infer("INSERT INTO t(s,id) WITH q AS (SELECT id FROM u WHERE v=?) SELECT ?,id FROM q"),
            vec![Some(T::Date),Some(T::Varchar)]);
        assert_eq!(infer("MERGE INTO t USING (SELECT id,v FROM u WHERE v=?) AS src ON t.id=src.id AND src.v=? WHEN MATCHED THEN UPDATE SET s=?"),
            vec![Some(T::Date),Some(T::Date),Some(T::Varchar)]);
    }
    #[test]
    fn recursive_parameter_domains_use_anchor_and_finalized_payload_types(){
        use LogicalType as T;
        let table=|name:&str|match name{
            "seed"=>Some(vec![("k".into(),T::BigInt),("v".into(),T::Integer)]),
            "r"=>Some(vec![("k".into(),T::Varchar),("v".into(),T::Date)]),
            _=>None,
        };
        let infer=|sql|PreparedSql::new(sql).unwrap().infer_parameter_types(&BTreeMap::new(),table);
        assert_eq!(infer("WITH RECURSIVE r(k,v) AS (SELECT k,v FROM seed WHERE k=? UNION ALL SELECT k,v FROM r WHERE v<?) SELECT k FROM r WHERE k=?"),
            vec![Some(T::BigInt),Some(T::Integer),Some(T::BigInt)]);
        assert_eq!(infer("WITH RECURSIVE r(k,v) USING KEY(k,SUM(v)) AS (SELECT * FROM seed UNION ALL SELECT k,v FROM r WHERE v<?) SELECT v FROM r WHERE v=?"),
            vec![Some(T::Integer),Some(T::HugeInt)]);
        assert_eq!(infer("WITH RECURSIVE r(k,v) USING KEY(k,SUM(v)) AS (SELECT * FROM seed UNION ALL SELECT f.k,f.v FROM r f JOIN recurring.r a ON f.k=a.k WHERE a.v<?) SELECT v FROM r WHERE v=?"),
            vec![Some(T::HugeInt),Some(T::HugeInt)]);
        assert_eq!(infer("WITH RECURSIVE r(k,v) AS (SELECT * FROM seed UNION ALL SELECT k,CAST(v AS BIGINT) FROM r WHERE v=?) SELECT v FROM r WHERE v=?"),
            vec![None,None]);
        assert_eq!(infer("WITH RECURSIVE r(k,v) USING KEY(missing) AS (SELECT * FROM seed UNION SELECT * FROM r) SELECT k FROM r WHERE k=?"),vec![None]);
        assert_eq!(infer("WITH RECURSIVE r AS (SELECT * FROM seed) SELECT v FROM r WHERE v=?"),vec![Some(T::Integer)]);
    }
    #[test]
    fn inferred_cte_domains_match_materialized_native_schema(){
        use crate::database::Database;
        use LogicalType as T;
        let mut db=Database::default();
        db.execute("CREATE TABLE a(id BIGINT,s VARCHAR)").unwrap();
        db.execute("CREATE TABLE b(id INTEGER,v DATE)").unwrap();
        let table=|name:&str|match name{
            "a"=>Some(vec![("id".into(),T::BigInt),("s".into(),T::Varchar)]),
            "b"=>Some(vec![("id".into(),T::Integer),("v".into(),T::Date)]),
            _=>None,
        };
        for (i,(query,columns)) in [
            ("SELECT id FROM a UNION ALL SELECT id FROM b",vec!["id"]),
            ("SELECT id,s FROM a UNION ALL BY NAME SELECT id,v FROM b",vec!["id","s","v"]),
            ("SELECT id+1 AS k FROM a",vec!["k"]),
            ("SELECT SUM(id) AS k FROM a",vec!["k"]),
            ("SELECT AVG(id) AS k FROM b",vec!["k"]),
            ("SELECT MIN(v) AS k FROM b",vec!["k"]),
            ("SELECT CAST(id AS DECIMAL(20,2)) AS k FROM a",vec!["k"]),
        ].into_iter().enumerate(){
            let name=format!("materialized_{i}");
            db.execute(&format!("CREATE TABLE {name} AS {query}")).unwrap();
            let expected=db.column_types(&name).unwrap().iter().copied().map(Some).collect::<Vec<_>>();
            let filter=columns.iter().map(|n|format!("{n}=?")).collect::<Vec<_>>().join(" AND ");
            let sql=format!("WITH q AS ({query}) SELECT * FROM q WHERE {filter}");
            let inferred=PreparedSql::new(&sql).unwrap().infer_parameter_types(&BTreeMap::new(),table);
            assert_eq!(inferred,expected,"{query}");
        }
    }
    #[test]
    fn foreign_signature_inference_never_executes_bind_callbacks(){
        use LogicalType as T;
        use crate::bindings::foreign_scalar::{ScalarRegistry,ScalarSpec};
        let registry=ScalarRegistry::default();
        let spec=|name:&str,parameters:Vec<T>,varargs:Option<T>|ScalarSpec{
            name:name.into(),parameters,varargs,result:T::BigInt,
            prepare:std::sync::Arc::new(|_,_|panic!("metadata must never invoke foreign bind callbacks")),
        };
        registry.register(vec![
            spec("rd_metadata_unique",vec![T::BigInt,T::Date],None),
            spec("rd_metadata_overloaded",vec![T::BigInt,T::Date],None),
            spec("rd_metadata_overloaded",vec![T::BigInt,T::Varchar],None),
            spec("rd_metadata_variadic",vec![T::Boolean],Some(T::Integer)),
        ]).unwrap();
        let _scope=registry.enter(1).unwrap();
        let infer=|sql|PreparedSql::new(sql).unwrap().infer_parameter_types(&BTreeMap::new(),|_|None);
        assert_eq!(infer("SELECT rd_metadata_unique(?,?)"),vec![Some(T::BigInt),Some(T::Date)]);
        assert_eq!(infer("SELECT rd_metadata_overloaded(?,?)"),vec![Some(T::BigInt),None]);
        assert_eq!(infer("SELECT rd_metadata_variadic(?,?,?)"),vec![Some(T::Boolean),Some(T::Integer),Some(T::Integer)]);
        assert_eq!(infer("SELECT rd_metadata_unique($x,$x)"),vec![None]);
        assert_eq!(infer("SELECT rd_metadata_unique(CAST(? AS BIGINT),?)"),vec![Some(T::BigInt),Some(T::Date)]);
    }
    #[test]
    fn inference_respects_join_branch_and_merge_visibility(){
        use LogicalType as T;
        let aliases=BTreeMap::new();
        let table=|name:&str|match name{
            "t"=>Some(vec![("id".into(),T::BigInt),("s".into(),T::Varchar)]),
            "u"=>Some(vec![("id".into(),T::Integer),("v".into(),T::Date)]),
            _=>None,
        };
        let infer=|sql|PreparedSql::new(sql).unwrap().infer_parameter_types(&aliases,table);
        assert_eq!(infer("SELECT t.id FROM t JOIN u ON t.id=u.id WHERE t.id=? AND u.v=?"),vec![Some(T::BigInt),Some(T::Date)]);
        assert_eq!(infer("SELECT t.id FROM t JOIN u ON t.id=u.id WHERE id=?"),vec![None]);
        assert_eq!(infer("SELECT t.id FROM t JOIN u ON t.id=u.id AND u.v=? WHERE t.s=?"),vec![Some(T::Date),Some(T::Varchar)]);
        assert_eq!(infer("SELECT t.id FROM t JOIN u USING(id) WHERE id=?"),vec![None]);
        assert_eq!(infer("SELECT id FROM t WHERE id=$x UNION ALL SELECT id FROM u WHERE id=$x"),vec![None]);
        assert_eq!(infer("SELECT id FROM t WHERE id=? UNION ALL SELECT id FROM u WHERE id=?"),vec![Some(T::BigInt),Some(T::Integer)]);
        assert_eq!(infer("WITH t AS (SELECT id FROM u) SELECT id FROM t WHERE id=?"),vec![Some(T::Integer)]);
        assert_eq!(infer("INSERT INTO t(s,id) SELECT ?,?"),vec![Some(T::Varchar),Some(T::BigInt)]);
        assert_eq!(infer("INSERT INTO t BY NAME SELECT ? AS s,? AS id"),vec![Some(T::Varchar),Some(T::BigInt)]);
        assert_eq!(infer("MERGE INTO t USING u ON t.id=u.id AND u.v=? WHEN MATCHED THEN UPDATE SET s=? WHEN NOT MATCHED THEN INSERT VALUES(?,?)"),
            vec![Some(T::Date),Some(T::Varchar),Some(T::BigInt),Some(T::Varchar)]);
        assert_eq!(infer("MERGE INTO t USING u ON t.id=u.id WHEN NOT MATCHED AND t.id=? THEN INSERT VALUES(?,?)"),
            vec![None,Some(T::BigInt),Some(T::Varchar)]);
        assert_eq!(infer("MERGE INTO t USING u ON t.id=u.id WHEN MATCHED THEN UPDATE SET id=$x,s=$x"),vec![None]);
    }
    #[test]
    fn prepared_ddl_and_transaction_control_use_native_snapshot_execution(){
        let db=MvccDatabase::default();let mut c=db.connect();
        for (sql,kind) in [
            ("BEGIN",StatementKind::Transaction),
            ("CREATE TABLE t(id BIGINT)",StatementKind::Create),
            ("ALTER TABLE t ADD COLUMN v BIGINT",StatementKind::Alter),
            ("INSERT INTO t VALUES (1,2)",StatementKind::Insert),
            ("COMMIT",StatementKind::Transaction),
        ]{
            let p=PreparedSql::new(sql).unwrap();
            assert_eq!(p.statement_kind(),kind);
            c.execute_prepared_typed(&p,&[]).unwrap();
        }
        let p=PreparedSql::new("SELECT v FROM t").unwrap();
        let ResultSet::Rows{rows,..}=c.execute_prepared(&p,&[]).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2)]]);
        for sql in ["BEGIN","DROP TABLE t","ROLLBACK"]{
            c.execute_prepared(&PreparedSql::new(sql).unwrap(),&[]).unwrap();
        }
        assert!(c.execute("SELECT v FROM t").is_ok());
        assert!(PreparedSql::new("CREATE TABLE t(x BIGINT DEFAULT ?)").is_err());
        assert!(PreparedSql::new("DROP TABLE t; DELETE FROM t").is_err());
        assert!(PreparedSql::new("CHECKPOINT").is_err());
    }
    #[test]
    fn prepared_merge_admission_preserves_parameter_and_statement_boundaries(){
        let template=PreparedSql::new("MERGE INTO t USING s ON t.id=s.id WHEN MATCHED THEN UPDATE SET v=$value WHEN NOT MATCHED THEN INSERT VALUES(s.id,$value)").unwrap();
        assert_eq!(template.parameter_count(),1);
        assert_eq!(template.parameter_name(0),Some("value"));
        assert!(PreparedSql::new("MERGE INTO t USING s ON t.id=s.id WHEN MATCHED THEN DELETE; DROP TABLE t").is_err());
    }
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

#[cfg(test)]
mod typed_parameter_tests{
    use super::*;
    use crate::database::{MvccDatabase,ResultSet,Value};
    #[test]fn typed_parameters_roundtrip_insert_select_and_predicate(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(b BLOB,d DATE,tm TIME,ts TIMESTAMP_NS,u UUID)").unwrap();
        let data=[0u8,39,92,255,1];
        let values=vec![ParameterValue::blob(&data).unwrap(),
            ParameterValue::typed_text(LogicalType::Date,"2000-02-29").unwrap(),
            ParameterValue::typed_text(LogicalType::Time,"12:34:56.123456").unwrap(),
            ParameterValue::typed_text(LogicalType::TimestampNs,"1969-12-31 23:59:59.999999999").unwrap(),
            ParameterValue::typed_text(LogicalType::Uuid,"00112233-4455-6677-8899-aabbccddeeff").unwrap()];
        let p=PreparedSql::new("INSERT INTO t VALUES (?,?,?,?,?)").unwrap();
        c.execute_prepared(&p,&values).unwrap();
        let q=PreparedSql::new("SELECT b,d,tm,ts,u FROM t WHERE b=? AND d=?").unwrap();
        let (types,r)=c.execute_prepared_typed(&q,&values[..2]).unwrap();
        assert_eq!(types,vec![LogicalType::Blob,LogicalType::Date,LogicalType::Time,LogicalType::TimestampNs,LogicalType::Uuid]);
        let ResultSet::Rows{rows,..}=r else{panic!("rows");};
        assert_eq!(rows.len(),1);assert_eq!(rows[0][0],Value::Blob(std::sync::Arc::from(data.as_slice())));
        assert_eq!(rows[0][2],Value::Time(45_296_123_456));assert_eq!(rows[0][3],Value::TimestampNs(-1));
        let q=PreparedSql::new("SELECT ? AS b,? AS d FROM t").unwrap();
        let (types,r)=c.execute_prepared_typed(&q,&values[..2]).unwrap();
        assert_eq!(types,vec![LogicalType::Blob,LogicalType::Date]);
        let ResultSet::Rows{rows,..}=r else{panic!("rows");};
        assert_eq!(rows[0][0],Value::Blob(std::sync::Arc::from(data.as_slice())));
    }
    #[test]fn typed_values_reject_invalid_or_inexact_domains(){
        assert!(ParameterValue::typed_text(LogicalType::Date,"2023-02-29").is_err());
        assert!(ParameterValue::typed_text(LogicalType::Time,"12:00:00.0000001").is_err());
        assert!(ParameterValue::typed_text(LogicalType::TimestampMs,"2000-01-01 00:00:00.1234").is_err());
        assert!(ParameterValue::typed_text(LogicalType::Uuid,"not a uuid").is_err());
        assert!(ParameterValue::typed_text(LogicalType::Blob,r"\xGG").is_err());
        assert!(ParameterValue::typed_text(LogicalType::BigInt,"1").is_err());
        assert!(ParameterValue::blob(&vec![255;MAX_BOUND_BYTES]).is_err());
    }
}
