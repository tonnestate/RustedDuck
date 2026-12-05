//! Restricted native SQL syntax. Every statement is fully parsed before
//! execution. Identifiers use ASCII case folding; quoted identifiers admit UTF-8.
//! Internal scope identities use a NUL prefix inaccessible to SQL identifiers.
use crate::predicate::Compare;
use crate::expression::Arithmetic;
use crate::types::LogicalType;
use crate::wide::Integer;

#[derive(Clone,Debug,PartialEq,Eq)]
enum Token { Word(String), QuotedIdent(String), Text(String), Int(u128), Real(String), Plus, Minus, Concat, JsonArrow(bool), BitOp(crate::list::Function), L, R, LB, RB, Comma, Dot, Star, Slash, IntSlash, Percent, Power, Semi, Colon, Op(Compare) }
#[derive(Clone,Debug,PartialEq,Eq)]
pub(crate) struct Name {pub qualifier:Option<String>,pub column:String}
#[derive(Clone)]
pub(crate) struct Relation {pub table:String,pub alias:String,pub json_source:Option<JsonSource>,pub series_source:Option<SeriesSource>,pub unnest_source:Option<UnnestSource>,pub ppr_source:Option<PprSource>,pub derived:Option<DerivedSource>}
#[derive(Clone)]
pub(crate) struct DerivedSource{pub query:String,pub columns:Option<Vec<String>>,pub lateral:bool}
#[derive(Clone)]
pub(crate) struct PprSource{
    pub nodes:String,pub node_id:String,pub edges:String,pub source:String,pub target:String,pub edge_weight:Option<String>,
    pub seeds:String,pub seed_id:String,pub seed_weight:Option<String>,pub top_k:usize,pub options:crate::graph::PprOptions,
}
#[derive(Clone)]
pub(crate) struct UnnestSource{pub input:Scalar,pub ordinality:bool,pub columns:Option<Vec<String>>}
#[derive(Clone)]
pub(crate) struct SeriesSource{pub args:Vec<Option<i64>>,pub input_columns:Vec<Option<Name>>,pub temporal:Option<TemporalSeries>,pub inclusive:bool,pub ordinality:bool,pub columns:Option<Vec<String>>}
#[derive(Clone,Copy)]
pub(crate) struct TemporalSeries{pub start:Option<i64>,pub stop:Option<i64>,pub step:Option<crate::temporal::Interval>}
#[derive(Clone)]
pub(crate) struct JsonSource{pub document:JsonArgument,pub path:JsonArgument,pub tree:bool}
#[derive(Clone)]
pub(crate) enum JsonArgument{Literal(Option<String>),Column(Name)}
#[derive(Clone)]
pub(crate) enum Scalar {
    Column(Name),Literal(Option<i64>),WideLiteral(Integer),RealLiteral(String),TextLiteral(String),TemporalPart(String,Box<Scalar>,bool),TemporalDiff(String,Box<Scalar>,Box<Scalar>,bool),TemporalCall(crate::temporal::CalendarCall,Vec<Scalar>),BinaryCall(crate::blob::Function,Vec<Scalar>),ListCall(crate::list::Function,Vec<Scalar>),Boolean(bool),Cast(Box<Scalar>,LogicalType,bool),
    Binary(Arithmetic,Box<Scalar>,Box<Scalar>),
    Not(Box<Scalar>),Logic(bool,Box<Scalar>,Box<Scalar>),
}
impl Scalar {
    pub(crate) fn label(&self)->String{
        match self{
            Self::Column(n)=>n.qualifier.as_ref().map_or_else(||n.column.clone(),|q|format!("{q}.{}",n.column)),
            Self::Literal(Some(v))=>v.to_string(),
            Self::Literal(None)=>"NULL".into(),
            Self::WideLiteral(v)=>v.to_string(),
            Self::RealLiteral(v)=>v.clone(),
            Self::TextLiteral(v)=>format!("'{}'",v.replace('\'',"''")),
            Self::TemporalPart(p,e,truncate)=>format!("{}('{p}',{})",if *truncate{"date_trunc"}else{"date_part"},e.label()),
            Self::TemporalDiff(p,a,b,complete)=>format!("{}('{p}',{},{})",if *complete{"date_sub"}else{"date_diff"},a.label(),b.label()),
            Self::BinaryCall(crate::blob::Function::Window(spec),args)=>spec.label(args),
            Self::BinaryCall(f @ (crate::blob::Function::CaseWhen|crate::blob::Function::CaseValue),args)=>{
                let mut out=String::from("CASE");
                let start=if *f==crate::blob::Function::CaseValue{
                    out.push(' ');out.push_str(&args[0].label());1
                }else{0};
                for pair in args[start..args.len()-1].chunks_exact(2){
                    out.push_str(&format!(" WHEN {} THEN {}",pair[0].label(),pair[1].label()));
                }
                out.push_str(&format!(" ELSE {} END",args.last().expect("CASE default").label()));
                out
            }
            Self::ListCall(crate::list::Function::Reduce,args) if (5..=6).contains(&args.len())=>{
                let params=match (&args[1],&args[2],&args[3]){
                    (Self::TextLiteral(a),Self::TextLiteral(x),Self::TextLiteral(i)) if i.is_empty()=>format!("{a}, {x}"),
                    (Self::TextLiteral(a),Self::TextLiteral(x),Self::TextLiteral(i))=>format!("{a}, {x}, {i}"),
                    _=>String::new(),
                };
                let initial=args.get(5).map(|v|format!(", {}",v.label())).unwrap_or_default();
                format!("list_reduce({}, lambda {}: {}{})",args[0].label(),params,args[4].label(),initial)
            }
            Self::ListCall(f @ (crate::list::Function::Transform|crate::list::Function::Filter),args) if args.len()==4=>{
                let params=match (&args[1],&args[2]){
                    (Self::TextLiteral(p),Self::TextLiteral(i)) if i.is_empty()=>p.clone(),
                    (Self::TextLiteral(p),Self::TextLiteral(i))=>format!("{p}, {i}"),
                    _=>String::new(),
                };
                format!("{}({}, lambda {}: {})",f.name(),args[0].label(),params,args[3].label())
            }
            Self::ListCall(f @ crate::list::Function::Comparison(_),args) if args.len()==2=>format!("({} {} {})",args[0].label(),f.name(),args[1].label()),
            Self::ListCall(f @ crate::list::Function::IsNull(_),args) if args.len()==1=>format!("({} {})",args[0].label(),f.name()),
            Self::ListCall(f @ (crate::list::Function::StructInsert|crate::list::Function::StructUpdate),args) if args.len()>=3=>{
                let tail=args[1..].chunks_exact(2).map(|p|if let Scalar::TextLiteral(name)=&p[0]{format!("{name}:={}",p[1].label())}else{String::new()}).collect::<Vec<_>>().join(",");
                format!("{}({},{tail})",f.name(),args[0].label())
            }
            Self::ListCall(crate::list::Function::StructPack,args)=>format!("struct_pack({})",args.chunks_exact(2).map(|p|if let Scalar::TextLiteral(name)=&p[0]{format!("{name}:={}",p[1].label())}else{String::new()}).collect::<Vec<_>>().join(",")),
            Self::ListCall(crate::list::Function::Subscript,args) if args.len()==2=>format!("{}[{}]",args[0].label(),args[1].label()),
            Self::ListCall(f,args)=>format!("{}({})",f.name(),args.iter().map(Scalar::label).collect::<Vec<_>>().join(",")),
            Self::BinaryCall(f,args)=>format!("{}({})",f.name(),args.iter().map(Scalar::label).collect::<Vec<_>>().join(",")),
            Self::TemporalCall(f,args)=>format!("{}({})",f.name(),args.iter().map(Scalar::label).collect::<Vec<_>>().join(",")),
            Self::Boolean(v)=>v.to_string(),
            Self::Cast(e,t,try_cast)=>format!("{}({} AS {t:?})",if *try_cast{"TRY_CAST"}else{"CAST"},e.label()),
            Self::Not(a)=>format!("(NOT {})",a.label()),
            Self::Logic(and,a,b)=>format!("({} {} {})",a.label(),if *and{"AND"}else{"OR"},b.label()),
            Self::Binary(op,a,b)=>{
                let op=match op{Arithmetic::Add=>"+",Arithmetic::Subtract=>"-",Arithmetic::Multiply=>"*"};
                format!("({} {op} {})",a.label(),b.label())
            }
        }
    }
}
#[derive(Clone)]
pub(crate) enum Input{Number(Integer),Text(String),Real(String)}
pub(crate) enum InsertCell{Default,Value(Option<Input>)}
#[derive(Clone)]
pub(crate) struct RegexSpec{pub column:Name,pub pattern:Option<String>,pub options:String,pub full:bool}
#[derive(Clone,Debug,PartialEq,Eq,PartialOrd,Ord)]
pub(crate) enum TextOp{Extract(usize),ExtractAll(usize),Replace(Option<String>),Split}
#[derive(Clone)]
pub(crate) struct TextSpec{pub column:Name,pub pattern:Option<String>,pub options:String,pub op:TextOp}
impl TextSpec{
    pub(crate) fn label(&self)->&'static str{match &self.op{
        TextOp::Extract(_)=>"regexp_extract",TextOp::ExtractAll(_)=>"regexp_extract_all",
        TextOp::Replace(_)=>"regexp_replace",TextOp::Split=>"regexp_split_to_array",
    }}
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum PatternKind{Like,ILike,Similar,Prefix,Suffix,Contains}
#[derive(Clone)]
pub(crate) struct PatternSpec{
    pub column:Name,pub kind:PatternKind,pub pattern:Option<String>,
    pub escape:Option<char>,pub negated:bool,
}
impl PatternSpec{
    pub(crate) fn label(&self)->&'static str{match self.kind{
        PatternKind::Like=>"like",PatternKind::ILike=>"ilike",PatternKind::Similar=>"similar to",
        PatternKind::Prefix=>"starts_with",PatternKind::Suffix=>"ends_with",PatternKind::Contains=>"contains",
    }}
}
#[derive(Clone)]
pub(crate) enum Item { Star, Column(Name), Regex(RegexSpec),TextTransform(TextSpec),Pattern(PatternSpec), Aggregate(Agg,Option<Name>),
    Expression(Scalar),AggregateExpression(Agg,Scalar) }
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum WindowKind{
    RowNumber,Rank,DenseRank,PercentRank,CumeDist,Ntile(usize),
    Lag(usize),Lead(usize),FirstValue,LastValue,NthValue(usize),
    CountStar,Count,Sum,Avg,Min,Max,Stat(crate::statistics::Statistic),
    Median,Mode,QuantileCont(i64,u64),QuantileDisc(i64,u64),
}
impl WindowKind{
    pub(crate) fn name(self)->&'static str{
        match self{
            Self::RowNumber=>"row_number",Self::Rank=>"rank",Self::DenseRank=>"dense_rank",
            Self::PercentRank=>"percent_rank",Self::CumeDist=>"cume_dist",Self::Ntile(_)=>"ntile",
            Self::Lag(_)=>"lag",Self::Lead(_)=>"lead",Self::FirstValue=>"first_value",Self::LastValue=>"last_value",
            Self::NthValue(_)=>"nth_value",Self::Count|Self::CountStar=>"count",Self::Sum=>"sum",Self::Avg=>"avg",Self::Min=>"min",Self::Max=>"max",Self::Stat(s)=>s.name(),Self::Median=>"median",Self::Mode=>"mode",Self::QuantileCont(..)=>"quantile_cont",Self::QuantileDisc(..)=>"quantile_disc",
        }
    }
    pub(crate) fn has_value(self)->bool{matches!(self,Self::Lag(_)|Self::Lead(_)|Self::FirstValue|Self::LastValue|Self::NthValue(_)|Self::Count|Self::Sum|Self::Avg|Self::Min|Self::Max|Self::Stat(_)|Self::Median|Self::Mode|Self::QuantileCont(..)|Self::QuantileDisc(..))}
    pub(crate) fn payload_count(self)->usize{if let Self::Stat(s)=self{s.arity()}else{usize::from(self.has_value())}}
    pub(crate) fn aggregate(self)->bool{matches!(self,Self::CountStar|Self::Count|Self::Sum|Self::Avg|Self::Min|Self::Max|Self::Stat(_)|Self::Median|Self::Mode|Self::QuantileCont(..)|Self::QuantileDisc(..))}
    pub(crate) fn framed(self)->bool{self.aggregate()||matches!(self,Self::FirstValue|Self::LastValue|Self::NthValue(_))}
}
#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
pub(crate) enum FrameUnit{Rows,Groups,Range}
#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
pub(crate) enum FrameBound{UnboundedPreceding,Preceding(usize),Current,Following(usize),UnboundedFollowing,DecimalPreceding(u128,u8),DecimalFollowing(u128,u8),IntervalPreceding(i32,i32,i64),IntervalFollowing(i32,i32,i64)}
impl FrameBound{
    pub(crate) fn offset(self)->Option<(bool,u128,u8)>{
        match self{
            Self::Preceding(n)=>Some((true,n as u128,0)),Self::Following(n)=>Some((false,n as u128,0)),
            Self::DecimalPreceding(n,s)=>Some((true,n,s)),Self::DecimalFollowing(n,s)=>Some((false,n,s)),
            _=>None,
        }
    }
    pub(crate) fn interval_offset(self)->Option<(bool,crate::temporal::Interval)>{
        match self{
            Self::IntervalPreceding(months,days,micros)=>Some((true,crate::temporal::Interval{months,days,micros})),
            Self::IntervalFollowing(months,days,micros)=>Some((false,crate::temporal::Interval{months,days,micros})),
            _=>None,
        }
    }
    pub(crate) fn is_offset(self)->bool{self.offset().is_some()||self.interval_offset().is_some()}
    fn coordinate(self)->(i8,i128,i128){
        match self{
            Self::UnboundedPreceding=>(-2,0,0),Self::UnboundedFollowing=>(2,0,0),Self::Current=>(0,0,0),
            b=>{
                if let Some((negative,i))=b.interval_offset(){
                    // Month and day lengths are calendar-dependent. Only
                    // direction is statically comparable; the actual frame
                    // endpoints are compared at execution for each row.
                    if i.months==0&&i.days==0&&i.micros==0{return (0,0,0);}
                    return (if negative{-1}else{1},0,0);
                }
                let (negative,n,s)=b.offset().expect("offset bound");
                if n==0{return (0,0,0);}
                let base=10u128.pow(u32::from(s));
                let whole=(n/base) as i128;
                let frac=((n%base)*10u128.pow(u32::from(38-s))) as i128;
                if negative{(-1,-whole,-frac)}else{(1,whole,frac)}
            }
        }
    }
    fn label(self)->String{match self{
        Self::UnboundedPreceding=>"UNBOUNDED PRECEDING".into(),
        Self::UnboundedFollowing=>"UNBOUNDED FOLLOWING".into(),
        Self::Current=>"CURRENT ROW".into(),
        Self::Preceding(n)=>format!("{n} PRECEDING"),Self::Following(n)=>format!("{n} FOLLOWING"),
        Self::IntervalPreceding(m,d,u)|Self::IntervalFollowing(m,d,u)=>format!("INTERVAL '{m} months {d} days {u} microseconds' {}",if matches!(self,Self::IntervalPreceding(..)){"PRECEDING"}else{"FOLLOWING"}),
        Self::DecimalPreceding(n,s)|Self::DecimalFollowing(n,s)=>{
            let base=10u128.pow(u32::from(s));
            format!("{}.{:0width$} {}",n/base,n%base,if matches!(self,Self::DecimalPreceding(..)){"PRECEDING"}else{"FOLLOWING"},width=usize::from(s))
        }
    }}
}
#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
pub(crate) struct WindowFrame{pub unit:FrameUnit,pub start:FrameBound,pub end:FrameBound}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum FrameExclude{None,Current,Group,Ties}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) struct WindowSpec{
    pub kind:WindowKind,pub partitions:u8,pub descending:u32,pub nulls_first:u32,
    pub frame:Option<WindowFrame>,pub ignore_nulls:bool,pub exclude:FrameExclude,pub named:bool,pub distinct:bool,pub filtered:bool,pub offset_arg:bool,pub default_arg:bool,
}
impl WindowSpec{
    pub(crate) fn label(self,args:&[Scalar])->String{
        let payload=self.kind.payload_count();
        let start=payload+usize::from(self.offset_arg)+usize::from(self.default_arg)+usize::from(self.filtered);
        let split=start+usize::from(self.partitions);
        let mut call=match self.kind{
            WindowKind::Ntile(n)=>format!("ntile({n})"),
            WindowKind::Lag(n)|WindowKind::Lead(n)=>{
                let offset=if self.offset_arg{args[1].label()}else{n.to_string()};
                let default=if self.default_arg{format!(", {}",args[2].label())}else{String::new()};
                format!("{}({}, {offset}{default})",self.kind.name(),args[0].label())
            },
            WindowKind::NthValue(n)=>format!("nth_value({}, {n})",args[0].label()),
            WindowKind::CountStar=>"count(*)".into(),
            WindowKind::QuantileCont(n,d)|WindowKind::QuantileDisc(n,d)=>format!("{}({}, {})",self.kind.name(),args[0].label(),n as f64/d as f64),
            WindowKind::Stat(s)=>format!("{}({})",s.name(),args[..payload].iter().map(Scalar::label).collect::<Vec<_>>().join(", ")),
            k if k.has_value()=>format!("{}({})",k.name(),args[0].label()),
            _=>format!("{}()",self.kind.name()),
        };
        if self.ignore_nulls{call.pop();call.push_str(" IGNORE NULLS)");}
        if self.distinct{if let Some(i)=call.find('('){call.insert_str(i+1,"DISTINCT ");}}
        if self.filtered{call.push_str(&format!(" FILTER (WHERE {})",args[payload+usize::from(self.offset_arg)+usize::from(self.default_arg)].label()));}
        call.push_str(" OVER (");
        if split>start{
            call.push_str("PARTITION BY ");
            call.push_str(&args[start..split].iter().map(Scalar::label).collect::<Vec<_>>().join(", "));
        }
        if split<args.len(){
            if split>start{call.push(' ');}
            call.push_str("ORDER BY ");
            for (i,e) in args[split..].iter().enumerate(){
                if i>0{call.push_str(", ");}
                call.push_str(&e.label());
                call.push_str(if self.descending&(1u32<<i)!=0{" DESC"}else{" ASC"});
                call.push_str(if self.nulls_first&(1u32<<i)!=0{" NULLS FIRST"}else{" NULLS LAST"});
            }
        }
        if let Some(f)=self.frame{
            if args.len()>start{call.push(' ');}
            call.push_str(match f.unit{FrameUnit::Rows=>"ROWS",FrameUnit::Groups=>"GROUPS",FrameUnit::Range=>"RANGE"});
            call.push_str(&format!(" BETWEEN {} AND {}",f.start.label(),f.end.label()));
        }
        match self.exclude{
            FrameExclude::None=>{},
            FrameExclude::Current=>call.push_str(" EXCLUDE CURRENT ROW"),
            FrameExclude::Group=>call.push_str(" EXCLUDE GROUP"),
            FrameExclude::Ties=>call.push_str(" EXCLUDE TIES"),
        }
        call.push(')');call
    }
}
#[derive(Clone,Copy,PartialEq,Eq)]
pub(crate) enum Agg {Count,Sum,Min,Max,Avg}
#[derive(Clone)]
pub(crate) enum Condition {
    Compare(Name,Compare,Option<Integer>), RealCompare(Name,Compare,String), TextCompare(Name,Compare,String), Regex(RegexSpec), Pattern(PatternSpec), IsNull(Name), Truth(Name),
    SubqueryExists(String),SubqueryCompare(Name,Compare,bool,String),ColumnCompare(Name,Compare,Name),Constant(bool),
    And(Box<Self>,Box<Self>), Or(Box<Self>,Box<Self>), Not(Box<Self>),
}
#[derive(Clone)]
pub(crate) enum OrderKey {Position(usize),Column(Name),All}
#[derive(Clone)]
pub(crate) struct Order {pub key:OrderKey,pub descending:bool,pub nulls_first:bool}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum JoinType{Inner,Left,Right,Full,Semi,Anti}
impl JoinType{
    pub(crate) fn outer(self)->bool{matches!(self,Self::Left|Self::Right|Self::Full)}
    pub(crate) fn existence(self)->bool{matches!(self,Self::Semi|Self::Anti)}
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum SetKind{Union,Intersect,Except}
#[derive(Clone,Copy,Debug)]
pub(crate) struct SetOp{pub kind:SetKind,pub all:bool,pub by_name:bool}
#[derive(Clone)]
pub(crate) struct Cte{pub name:String,pub columns:Option<Vec<String>>,pub source:Select,pub recursive:bool,pub key:Option<Vec<String>>,pub payload:Vec<(String,Agg)>}
// Deterministic scalar operands evaluated on a single input before
// joining. Do not admit effects, subqueries or cross-input arithmetic.
pub(crate) fn join_operand_alias(e:&Scalar)->Result<Option<&str>,String>{
    fn visit<'a>(e:&'a Scalar,alias:&mut Option<&'a str>)->Result<(),String>{
        match e{
            Scalar::Column(n)=>{
                let q=n.qualifier.as_deref().ok_or("JOIN ON requires qualified columns")?;
                if alias.is_some_and(|a|a!=q){return Err("computed JOIN operand spans multiple inputs".into());}
                *alias=Some(q);
            }
            Scalar::Literal(_)|Scalar::WideLiteral(_)|Scalar::RealLiteral(_)|Scalar::TextLiteral(_)|Scalar::Boolean(_)=>{},
            Scalar::Cast(a,..)=>visit(a,alias)?,
            Scalar::Binary(_,a,b)=>{visit(a,alias)?;visit(b,alias)?;}
            _=>return Err("JOIN operand currently requires a column, arithmetic or CAST".into()),
        }
        Ok(())
    }
    let mut alias=None;visit(e,&mut alias)?;
    Ok(alias)
}
#[derive(Clone)]
pub(crate) struct Select {
    // Qualified base sources requested by the entire parsed statement.
    pub main_tables:Vec<String>,
    pub ctes:Vec<Cte>,
    pub set_ops:Vec<(SetOp,Select)>,
    // None = ALL, empty = DISTINCT, nonempty = DISTINCT ON columns.
    pub distinct:Option<Vec<Name>>,
    pub distinct_args:Vec<bool>,
    pub items:Vec<Item>,pub relations:Vec<Relation>,pub equalities:Vec<(Name,Name)>,pub range_comparisons:Vec<(Name,Compare,Name)>,pub joins:Vec<JoinType>,
    // The stage identifies the input introduced by this ON clause.
    pub join_expressions:Vec<(usize,Scalar,Compare,Scalar)>,
    pub join_predicates:Vec<(usize,Scalar)>,
    // ASOF is directional and emits at most one right observation.
    pub asof:bool,pub positional:bool,
    // Each pending entry identifies the introduced relation. An empty
    // key list at that stage means NATURAL, resolved against the prefix.
    pub using_join:Option<Vec<(usize,Vec<String>)>>,pub using_columns:Vec<String>,
    pub filter:Option<Condition>,pub groups:Vec<Name>,
    pub grouping_sets:Option<Vec<Vec<Name>>>,pub having:Option<HavingSpec>,pub qualify:Option<Condition>,
    pub aliases:Vec<Option<String>>,pub order:Vec<Order>,pub limit:Option<usize>,pub offset:usize,
}
#[derive(Clone)]
pub(crate) struct HavingSpec{pub predicate:Condition,pub aggregates:Vec<(String,Item,bool)>}
// An internal deferred key, inaccessible to SQL identifiers. Only
// GROUP BY ALL introduces it; scope lowering resolves it before binding.
pub(crate) const GROUP_ALL_EXPANSION:&str="\0.group_all_expansion";
pub(crate) const MAX_GROUPING_SETS:usize=64;
pub(crate) const MAX_KEYS:usize=32;
pub(crate) const MAX_KEY_COLUMNS:usize=16;
pub(crate) struct KeySpec{pub columns:Vec<String>,pub primary:bool}
#[derive(Clone,Debug)]
pub(crate) struct ForeignSpec{pub columns:Vec<String>,pub parent:String,pub referenced:Vec<String>}
pub(crate) enum AlterAction{
    Add(String,LogicalType,Option<Input>),Drop(String),RenameColumn(String,String),RenameTable(String),
    Type(String,LogicalType),SetDefault(String,Option<Input>),SetNotNull(String,bool),AddKey(KeySpec),
}
pub(crate) enum UpsertValue{Excluded(String),Literal(Option<Input>),Default}
pub(crate) enum ConflictAction{
    Error,Ignore(Option<Vec<String>>),
    Update(Option<Vec<String>>,Vec<(String,UpsertValue)>),Replace,
}
impl ConflictAction{
    pub(crate) fn handles_conflict(&self)->bool{!matches!(self,Self::Error)}
    pub(crate) fn updates(&self)->bool{matches!(self,Self::Update(..)|Self::Replace)}
}
pub(crate) enum ReturnItem{Star,Column(Name,Option<String>)}
pub(crate) enum Statement {
    ConditionalDdl(Box<Statement>),
    CreateType(String,LogicalType),DropType(String),
    Returning(Box<Statement>,Vec<ReturnItem>),
    Create(String,Vec<(String,LogicalType,Option<Input>,bool)>,Vec<String>,Vec<KeySpec>,Vec<ForeignSpec>),Insert(String,Option<Vec<String>>,Vec<Vec<InsertCell>>,ConflictAction),
    InsertSelect(String,Option<Vec<String>>,bool,Select,ConflictAction),CreateAs(String,Select),Drop(String),Select(Select),
    Update(String,Vec<(String,Option<Input>)>,Option<Condition>),
    Delete(String,Option<Condition>),Alter(String,AlterAction),
    Begin,Commit,Rollback,
}
// Quoted dots are ordinary name data; internal scope keys cannot be
// constructed by the SQL lexer, which rejects NUL.
pub(crate) fn recurring_name(name:&str)->String{format!("\0recurring.{name}")}
pub(crate) fn main_relation_name(name:&str)->String{format!("\0main.{name}")}
pub(crate) fn base_relation_name(name:&str)->&str{name.strip_prefix("\0main.").unwrap_or(name)}
pub(crate) fn catalog_identifier(s:&str)->bool{
    !s.is_empty()&&s.len()<=1_048_576&&
        !s.chars().any(|c|c.is_control()||c.is_ascii_uppercase())
}
pub(crate) fn delimited_identifier(s:&str)->String{
    format!("\"{}\"",s.replace('"',"\"\""))
}
pub(crate) fn quote_identifier(s:&str)->String{
    if s.bytes().enumerate().all(|(i,b)|b==b'_'||b.is_ascii_lowercase()||(i>0&&b.is_ascii_digit()))&&!s.is_empty(){
        s.to_owned()
    }else{
        format!("\"{}\"",s.replace('"',"\"\""))
    }
}
// Yield one statement at a time. A malformed later statement must
// not suppress already committed earlier statements in a SQL 2.0
// autocommit batch. Share the lexer's quoting/comment conventions;
// actual tokenization and binding still run on each returned slice.
pub(crate) struct SqlBatch<'a>{sql:&'a str,at:usize}
impl<'a> SqlBatch<'a>{
    pub(crate) fn new(sql:&'a str)->Self{Self{sql,at:0}}
    pub(crate) fn next(&mut self)->Result<Option<&'a str>,String>{
        let b=self.sql.as_bytes();
        let mut start=None;
        while self.at<b.len(){
            let i=self.at;let c=b[i];
            if c.is_ascii_whitespace(){self.at+=1;continue;}
            if c==b'-'&&b.get(i+1)==Some(&b'-'){
                self.at+=2;
                while self.at<b.len()&&!matches!(b[self.at],b'\n'|b'\r'){self.at+=1;}
                continue;
            }
            if c==b'/'&&b.get(i+1)==Some(&b'*'){
                self.at+=2;let mut depth=1usize;
                while self.at<b.len()&&depth!=0{
                    match (b[self.at],b.get(self.at+1).copied()){
                        (b'/',Some(b'*'))=>{depth+=1;self.at+=2;}
                        (b'*',Some(b'/'))=>{depth-=1;self.at+=2;}
                        _=>self.at+=1,
                    }
                }
                if depth!=0{return Err(format!("unterminated SQL block comment at byte {i}"));}
                continue;
            }
            if c==b';'{
                self.at+=1;
                if let Some(start)=start{return Ok(Some(&self.sql[start..self.at]));}
                continue;
            }
            if start.is_none(){start=Some(i);}
            self.at+=1;
            if matches!(c,b'\''|b'"'){
                loop{
                    let Some(&v)=b.get(self.at)else{return Err("unterminated SQL quoted value".into());};
                    self.at+=1;
                    if v==c{
                        if b.get(self.at)==Some(&c){self.at+=1;}
                        else{break;}
                    }
                }
            }
        }
        Ok(start.map(|i|&self.sql[i..]))
    }
}

// SQL connection maintenance is resolved before starting an implicit
// transaction. Ordinary Database and legacy WAL parsers remain strict
// single-statement parsers and cannot replay a checkpoint as a write.
pub(crate) fn checkpoint_command(sql:&str)->Result<Option<bool>,String>{
    let first=sql.as_bytes().iter().take_while(|&&c|c.is_ascii_alphanumeric()||c==b'_'||c==b'
    if sql.len()>1_048_576 {return Err("statement too large".into());}
    let b=sql.as_bytes();let mut i=0;let mut out=Vec::new();
    while i<b.len() {
        let c=b[i];if c.is_ascii_whitespace(){i+=1;continue;}
        // SQL comments are whitespace, not tokens. Recognize them only at
        // token boundaries; quoted string contents are consumed separately.
        if c==b'-' && b.get(i+1)==Some(&b'-'){
            i+=2;
            while i<b.len() && !matches!(b[i],b'\n'|b'\r'){i+=1;}
            continue;
        }
        if c==b'/' && b.get(i+1)==Some(&b'*'){
            let start=i;
            i+=2;
            let mut depth=1usize;
            while i<b.len() && depth!=0{
                match (b[i],b.get(i+1).copied()){
                    (b'/',Some(b'*'))=>{depth+=1;i+=2;}
                    (b'*',Some(b'/'))=>{depth-=1;i+=2;}
                    _=>i+=1,
                }
            }
            if depth!=0{return Err(format!("unterminated SQL block comment at byte {start}"));}
            continue;
        }
        let start=i;i+=1;
        let t=match c {
            b'a'..=b'z'|b'A'..=b'Z'|b'_'|0x80..=0xff=>{
                while i<b.len() && (b[i].is_ascii_alphanumeric()||b[i]==b'_'||b[i]==b'$'||b[i]>=0x80){i+=1;}
                let name=sql[start..i].to_ascii_lowercase();
                if !catalog_identifier(&name){return Err("invalid unquoted identifier".into());}
                Token::Word(name)
            }
            b'0'..=b'9'=>{
                while i<b.len() && b[i].is_ascii_digit(){i+=1;}
                let mut real=false;
                if b.get(i)==Some(&b'.'){
                    real=true;i+=1;
                    while i<b.len()&&b[i].is_ascii_digit(){i+=1;}
                }
                if matches!(b.get(i),Some(b'e'|b'E')){
                    real=true;i+=1;
                    if matches!(b.get(i),Some(b'+'|b'-')){i+=1;}
                    let exp=i;while i<b.len()&&b[i].is_ascii_digit(){i+=1;}
                    if exp==i{return Err("invalid real exponent".into());}
                }
                if real{Token::Real(sql[start..i].to_owned())}
                else{Token::Int(sql[start..i].parse().map_err(|_|"integer literal out of range")?)}
            }
            b'"'=>{
                let mut value=Vec::new();
                loop{
                    let Some(&c)=b.get(i)else{return Err("unterminated quoted identifier".into());};
                    i+=1;
                    if c==b'"'{
                        if b.get(i)==Some(&b'"'){value.push(c);i+=1;}
                        else{break;}
                    }else{value.push(c);}
                }
                let name=String::from_utf8(value).map_err(|_|"invalid identifier UTF-8")?.to_ascii_lowercase();
                if !catalog_identifier(&name){return Err("invalid or reserved quoted identifier".into());}
                Token::QuotedIdent(name)
            }
            b'\''=>{
                let mut value=Vec::new();
                loop{
                    let Some(&c)=b.get(i)else{return Err("unterminated string literal".into());};
                    i+=1;
                    if c==b'\''{
                        if b.get(i)==Some(&b'\''){value.push(c);i+=1;}
                        else{break;}
                    }else{value.push(c);}
                }
                Token::Text(String::from_utf8(value).map_err(|_|"invalid UTF-8 literal")?)
            }
            b'.' if b.get(i).is_some_and(|v|v.is_ascii_digit())=>{
                while i<b.len()&&b[i].is_ascii_digit(){i+=1;}
                if matches!(b.get(i),Some(b'e'|b'E')){
                    i+=1;if matches!(b.get(i),Some(b'+'|b'-')){i+=1;}
                    let exp=i;while i<b.len()&&b[i].is_ascii_digit(){i+=1;}
                    if exp==i{return Err("invalid real exponent".into());}
                }
                Token::Real(sql[start..i].to_owned())
            }
            b'-' if b.get(i)==Some(&b'>')=>{
                i+=1;let text=b.get(i)==Some(&b'>');if text{i+=1;}Token::JsonArrow(text)
            }
            b'+'=>Token::Plus,b'-'=>Token::Minus,
            b'|' if b.get(i)==Some(&b'|')=>{i+=1;Token::Concat},
            b'&'=>Token::BitOp(crate::list::Function::BitwiseAnd),
            b'|'=>Token::BitOp(crate::list::Function::BitwiseOr),
            b'~'=>Token::BitOp(crate::list::Function::BitwiseNot),
            b'<' if b.get(i)==Some(&b'<')=>{i+=1;Token::BitOp(crate::list::Function::BitShiftLeft)},
            b'>' if b.get(i)==Some(&b'>')=>{i+=1;Token::BitOp(crate::list::Function::BitShiftRight)},
            b'('=>Token::L,b')'=>Token::R,b'['=>Token::LB,b']'=>Token::RB,b','=>Token::Comma,b'.'=>Token::Dot,
            b'*' if b.get(i)==Some(&b'*')=>{i+=1;Token::Power},
            b'/' if b.get(i)==Some(&b'/')=>{i+=1;Token::IntSlash},
            b'/'=>Token::Slash,b'%'=>Token::Percent,b'^'=>Token::Power,
            b'*'=>Token::Star,b';'=>Token::Semi,b':'=>Token::Colon,b'='=>Token::Op(Compare::Eq),
            b'<'|b'>'|b'!'=>Token::Op(match(c,b.get(i).copied()){
                (b'<',Some(b'='))=>{i+=1;Compare::Le}
                (b'>',Some(b'='))=>{i+=1;Compare::Ge}
                (b'<',Some(b'>'))|(b'!',Some(b'='))=>{i+=1;Compare::Ne}
                (b'<',_)=>Compare::Lt,(b'>',_)=>Compare::Gt,
                _=>return Err("invalid comparison".into()),
            }),
            _=>return Err(format!("unsupported SQL character at byte {start}")),
        };out.push(t);
        if out.len()>200_000{return Err("too many SQL tokens".into());}
    }Ok(out)
}
pub(crate) const MAX_CHECKS:usize=32;
pub(crate) const MAX_CHECK_BYTES:usize=4096;

// Persist only canonical admitted tokens, never a statement fragment
// that could escape the expression grammar during recovery.
fn render_tokens(tokens:&[Token])->String{
    tokens.iter().map(|t|match t{
        Token::Word(w)=>w.clone(),Token::QuotedIdent(w)=>format!("\"{}\"",w.replace('"',"\"\"")),Token::Text(s)=>format!("'{}'",s.replace('\'',"''")),
        Token::Int(n)=>n.to_string(),Token::Real(n)=>n.clone(),
        Token::Plus=>"+".into(),Token::Minus=>"-".into(),Token::Concat=>"||".into(),Token::JsonArrow(text)=>if *text{"->>".into()}else{"->".into()},Token::BitOp(f)=>f.name().into(),Token::LB=>"[".into(),Token::RB=>"]".into(),Token::L=>"(".into(),Token::R=>")".into(),
        Token::Comma=>",".into(),Token::Dot=>".".into(),Token::Star=>"*".into(),Token::Slash=>"/".into(),Token::IntSlash=>"//".into(),Token::Percent=>"%".into(),Token::Power=>"^".into(),Token::Semi=>";".into(),Token::Colon=>":".into(),
        Token::Op(op)=>match op{Compare::Eq=>"=",Compare::Ne=>"<>",Compare::Lt=>"<",
            Compare::Le=>"<=",Compare::Gt=>">",Compare::Ge=>">="}.into(),
    }).collect::<Vec<_>>().join(" ")
}
pub(crate) fn parse_check(source:&str)->Result<Condition,String>{
    if source.len()>MAX_CHECK_BYTES{return Err("CHECK expression length limit".into());}
    let aliases=std::collections::BTreeMap::new();
    let mut p=Parser{tokens:lex(source)?,at:0,boolean_nodes:0,scalar_nodes:0,values_nodes:0,with_depth:0,aliases:&aliases,having_aggregates:None};
    let c=p.disjunction(0)?;
    if p.peek().is_some(){return Err("unexpected CHECK expression token".into());}
    Ok(c)
}
pub(crate) fn check_columns(c:&Condition,out:&mut std::collections::BTreeSet<String>)->Result<(),String>{
    let n=match c{
        Condition::Compare(n,..)|Condition::RealCompare(n,..)|Condition::TextCompare(n,..)|Condition::IsNull(n)|Condition::Truth(n)=>n,
        Condition::Regex(s)=>&s.column,Condition::Pattern(s)=>&s.column,
        Condition::And(a,b)|Condition::Or(a,b)=>{
            check_columns(a,out)?;return check_columns(b,out);
        }
        Condition::Not(a)=>return check_columns(a,out),
        Condition::SubqueryExists(_)|Condition::SubqueryCompare(..)|Condition::ColumnCompare(..)|Condition::Constant(_)=>return Err("subquery in CHECK unsupported".into()),
    };
    if n.qualifier.is_some(){return Err("qualified CHECK column not supported".into());}
    out.insert(n.column.clone());Ok(())
}
#[derive(Clone,Copy)]
enum QueryHead{Select,Values,Table,Grouped}
struct Parser<'a> {tokens:Vec<Token>,at:usize,boolean_nodes:usize,scalar_nodes:usize,values_nodes:usize,with_depth:usize,aliases:&'a std::collections::BTreeMap<String,LogicalType>,having_aggregates:Option<Vec<(String,Item,bool)>>}
impl Parser<'_> {
    fn peek(&self)->Option<&Token>{self.tokens.get(self.at)}
    fn next(&mut self)->Option<Token>{let t=self.peek()?.clone();self.at+=1;Some(t)}
    fn take(&mut self,t:Token)->bool{if self.peek()==Some(&t){self.at+=1;true}else{false}}
    fn eat(&mut self,w:&str)->bool{
        if matches!(self.peek(),Some(Token::Word(s)) if s==w){self.at+=1;true}else{false}
    }
    fn expect(&mut self,t:Token)->Result<(),String>{
        if self.take(t.clone()){Ok(())}else{Err(format!("expected {t:?} at token {}",self.at))}
    }
    fn word(&mut self,w:&str)->Result<(),String>{
        if self.eat(w){Ok(())}else{Err(format!("expected {w} at token {}",self.at))}
    }
    fn ident(&mut self)->Result<String,String>{
        match self.next(){Some(Token::Word(w)|Token::QuotedIdent(w))=>Ok(w),_=>Err("expected identifier".into())}
    }
    // The persistent catalog currently has one schema, main. Mutation
    // targets never bind to statement-local CTEs. Keep qualified
    // relation reads separate until the lexical binder supports them.
    fn base_object_name(&mut self)->Result<String,String>{
        let first=self.ident()?;
        if !self.take(Token::Dot){return Ok(first);}
        if first!="main"{return Err("unknown or unsupported schema".into());}
        let name=self.ident()?;
        if self.peek()==Some(&Token::Dot){return Err("catalog-qualified object names not yet supported".into());}
        Ok(name)
    }
    fn name(&mut self)->Result<Name,String>{
        let first=self.ident()?;
        if self.take(Token::Dot){Ok(Name{qualifier:Some(first),column:self.ident()?})}
        else{Ok(Name{qualifier:None,column:first})}
    }
    fn literal(&mut self)->Result<Option<Integer>,String>{
        if self.eat("null"){return Ok(None);}
        if self.eat("true"){return Ok(Some(Integer::Signed(1)));}
        if self.eat("false"){return Ok(Some(Integer::Signed(0)));}
        let negative=self.take(Token::Minus);
        if !negative{self.take(Token::Plus);}
        match self.next(){
            Some(Token::Int(n))=>{
                if negative{
                    if n>(1u128<<127){return Err("negative integer literal out of range".into());}
                    Ok(Some(Integer::Signed(if n==(1u128<<127){i128::MIN}else{-(n as i128)})))
                }else{Ok(Some(Integer::Unsigned(n)))}
            }
            _=>Err("expected integer or NULL".into()),
        }
    }
    fn real_literal(&mut self)->Option<String>{
        let saved=self.at;let negative=self.take(Token::Minus);
        if !negative{self.take(Token::Plus);}
        if let Some(Token::Real(n))=self.peek(){
            let n=if negative{format!("-{n}")}else{n.clone()};
            self.at+=1;Some(n)
        }else{self.at=saved;None}
    }
    fn sequence_literal(&mut self)->Result<(String,LogicalType),String>{
        self.expect(Token::LB)?;
        let mut fields=Vec::<String>::new();
        let mut has_int=false;let mut has_real=false;let mut has_text=false;let mut has_bool=false;
        if !self.take(Token::RB){
            loop{
                if fields.len()>=crate::list::MAX_ELEMENTS{return Err("LIST element limit".into());}
                let value=if self.eat("null"){"NULL".into()}
                else if self.eat("true"){has_bool=true;"true".into()}
                else if self.eat("false"){has_bool=true;"false".into()}
                else if matches!(self.peek(),Some(Token::Text(_))){
                    has_text=true;format!("'{}'",self.text_literal()?.replace('\'',"''"))
                }else if let Some(real)=self.real_literal(){has_real=true;real}
                else{
                    if matches!(self.peek(),Some(Token::Word(_))){return Err("unsupported LIST element literal".into());}
                    has_int=true;
                    self.literal()?.ok_or("expected numeric LIST element")?.to_string()
                };
                if u8::from(has_int||has_real)+u8::from(has_text)+u8::from(has_bool)>1{
                    return Err("mixed LIST literal types not yet supported".into());
                }
                fields.push(value);
                if self.take(Token::RB){break;}
                self.expect(Token::Comma)?;
            }
        }
        let ty=if has_real{LogicalType::DoubleList}else if has_text{LogicalType::TextList}
            else if has_bool{LogicalType::BoolList}else{LogicalType::BigIntList};
        Ok((format!("[{}]",fields.join(", ")),ty))
    }
    fn input(&mut self)->Result<Option<Input>,String>{
        if self.peek()==Some(&Token::LB){return Ok(Some(Input::Text(self.sequence_literal()?.0)));}
        if let Some(n)=self.real_literal(){return Ok(Some(Input::Real(n)));}
        if matches!(self.peek(),Some(Token::Text(_))){
            let Some(Token::Text(s))=self.next()else{unreachable!()};
            return Ok(Some(Input::Text(s)));
        }
        Ok(self.literal()?.map(Input::Number))
    }
    // DEFAULT is not NULL: the target binder resolves the current
    // column default only after the explicit target order is known.
    fn conflict_action(&mut self,prefix:ConflictAction)->Result<ConflictAction,String>{
        if !self.eat("on"){return Ok(prefix);}
        if prefix.handles_conflict(){return Err("duplicate INSERT conflict action".into());}
        self.word("conflict")?;
        let columns=if self.peek()==Some(&Token::L){Some(self.key_columns(false)?.columns)}else{None};
        self.word("do")?;
        if self.eat("nothing"){return Ok(ConflictAction::Ignore(columns));}
        self.word("update")?;self.word("set")?;
        let mut assignments=Vec::new();
        loop{
            if assignments.len()>=256{return Err("UPSERT assignment limit".into());}
            let column=self.ident()?;self.expect(Token::Op(Compare::Eq))?;
            let value=if self.eat("excluded"){
                self.expect(Token::Dot)?;UpsertValue::Excluded(self.ident()?)
            }else if self.eat("default"){UpsertValue::Default}
            else{UpsertValue::Literal(self.input()?)};
            assignments.push((column,value));
            if !self.take(Token::Comma){break;}
        }
        Ok(ConflictAction::Update(columns,assignments))
    }
    fn foreign_reference(&mut self,columns:Vec<String>)->Result<ForeignSpec,String>{
        let parent=self.base_object_name()?;
        // Explicit parent columns are required in this admitted subset.
        let referenced=self.key_columns(false)?.columns;
        if columns.len()!=referenced.len(){return Err("foreign key width mismatch".into());}
        Ok(ForeignSpec{columns,parent,referenced})
    }
    fn key_kind(&mut self)->Result<Option<bool>,String>{
        if self.eat("primary"){self.word("key")?;Ok(Some(true))}
        else if self.eat("unique"){Ok(Some(false))}
        else{Ok(None)}
    }
    fn key_columns(&mut self,primary:bool)->Result<KeySpec,String>{
        self.expect(Token::L)?;
        let mut columns=vec![self.ident()?];
        while self.take(Token::Comma){
            if columns.len()>=MAX_KEY_COLUMNS{return Err("key column limit".into());}
            columns.push(self.ident()?);
        }
        self.expect(Token::R)?;Ok(KeySpec{columns,primary})
    }
    fn check_expression(&mut self,checks:&mut Vec<String>)->Result<(),String>{
        if checks.len()>=MAX_CHECKS{return Err("CHECK count limit".into());}
        self.expect(Token::L)?;
        let start=self.at;
        let c=self.disjunction(0)?;
        let end=self.at;
        self.expect(Token::R)?;
        check_columns(&c,&mut std::collections::BTreeSet::new())?;
        let source=render_tokens(&self.tokens[start..end]);
        if source.len()>MAX_CHECK_BYTES{return Err("CHECK expression length limit".into());}
        checks.push(source);Ok(())
    }
    fn insert_input(&mut self)->Result<InsertCell,String>{
        if self.eat("default"){Ok(InsertCell::Default)}else{self.input().map(InsertCell::Value)}
    }
    fn text_literal(&mut self)->Result<String,String>{
        match self.next(){Some(Token::Text(s))=>Ok(s),_=>Err("expected string literal".into())}
    }
    fn regex_function(&mut self)->Result<Option<RegexSpec>,String>{
        let full=self.eat("regexp_full_match");
        if !full&&!self.eat("regexp_matches"){return Ok(None);}
        self.expect(Token::L)?;let column=self.name()?;self.expect(Token::Comma)?;
        let pattern=if self.eat("null"){None}else{Some(self.text_literal()?)};
        let options=if self.take(Token::Comma){self.text_literal()?}else{String::new()};
        self.expect(Token::R)?;Ok(Some(RegexSpec{column,pattern,options,full}))
    }
    fn nullable_text(&mut self)->Result<Option<String>,String>{
        if self.eat("null"){Ok(None)}else{self.text_literal().map(Some)}
    }
    fn pattern_function(&mut self)->Result<Option<PatternSpec>,String>{
        if self.tokens.get(self.at+1)!=Some(&Token::L){return Ok(None);}
        let kind=if self.eat("starts_with")||self.eat("prefix"){PatternKind::Prefix}
            else if self.eat("ends_with")||self.eat("suffix"){PatternKind::Suffix}
            else if self.eat("contains"){PatternKind::Contains}
            else{return Ok(None);};
        self.expect(Token::L)?;let column=self.name()?;self.expect(Token::Comma)?;
        let pattern=self.nullable_text()?;self.expect(Token::R)?;
        Ok(Some(PatternSpec{column,kind,pattern,escape:None,negated:false}))
    }
    // Consume a postfix operator only when it is a supported pattern
    // operator. Restore the cursor otherwise.
    fn pattern_after(&mut self,column:Name)->Result<Option<PatternSpec>,String>{
        let saved=self.at;let negated=self.eat("not");
        let kind=if self.eat("like"){PatternKind::Like}
            else if self.eat("ilike"){PatternKind::ILike}
            else if self.eat("similar"){self.word("to")?;PatternKind::Similar}
            else{self.at=saved;return Ok(None);};
        let mut pattern=self.nullable_text()?;let mut escape=None;
        if self.eat("escape"){
            if kind==PatternKind::Similar{return Err("SIMILAR TO ESCAPE not supported".into());}
            match self.nullable_text()?{
                None=>pattern=None,
                Some(s)=>{
                    let mut chars=s.chars();escape=chars.next();
                    if chars.next().is_some(){return Err("ESCAPE must be empty or one character".into());}
                }
            }
        }
        Ok(Some(PatternSpec{column,kind,pattern,escape,negated}))
    }
    fn text_transform(&mut self)->Result<Option<TextSpec>,String>{
        let kind=if self.eat("regexp_extract"){0}
            else if self.eat("regexp_extract_all"){1}
            else if self.eat("regexp_replace"){2}
            else if self.eat("regexp_split_to_array")||self.eat("string_split_regex"){3}
            else{return Ok(None);};
        self.expect(Token::L)?;let column=self.name()?;self.expect(Token::Comma)?;
        let pattern=if self.eat("null"){None}else{Some(self.text_literal()?)};
        let mut options=String::new();
        let op=match kind{
            0|1=>{
                let mut group=0;
                if self.take(Token::Comma){
                    if matches!(self.peek(),Some(Token::Text(_))){options=self.text_literal()?;}
                    else{
                        group=self.nonnegative()?;
                        if group>9{return Err("capture group must be 0 through 9".into());}
                        if self.take(Token::Comma){options=self.text_literal()?;}
                    }
                }
                if kind==0{TextOp::Extract(group)}else{TextOp::ExtractAll(group)}
            }
            2=>{
                self.expect(Token::Comma)?;
                let replacement=if self.eat("null"){None}else{Some(self.text_literal()?)};
                if self.take(Token::Comma){options=self.text_literal()?;}
                TextOp::Replace(replacement)
            }
            _=>{
                if self.take(Token::Comma){options=self.text_literal()?;}
                TextOp::Split
            }
        };
        self.expect(Token::R)?;Ok(Some(TextSpec{column,pattern,options,op}))
    }
    fn logical_type(&mut self)->Result<LogicalType,String>{
        self.logical_type_at(1)
    }
    fn logical_type_at(&mut self,depth:usize)->Result<LogicalType,String>{
        if depth>crate::nested::MAX_DEPTH{return Err("nested type depth limit".into());}
        let name=self.ident()?;
        if self.take(Token::Dot){
            if name!="main"{return Err("unknown or unsupported type schema".into());}
            let name=self.ident()?;
            let ty=self.aliases.get(&name).copied().ok_or_else(||format!("unknown named type main.{name}"))?;
            return self.sequence_type_suffix(ty);
        }
        if name=="json"{
            let ty=crate::nested::catalog_type(&crate::nested::NestedType::Json).map_err(|_|"invalid JSON type")?;
            return self.sequence_type_suffix(ty);
        }
        if name=="enum"{
            self.expect(Token::L)?;
            let mut labels=Vec::new();
            loop{
                if labels.len()>=crate::nested::MAX_ELEMENTS{return Err("ENUM label limit".into());}
                labels.push(self.text_literal()?);
                if !self.take(Token::Comma){break;}
            }
            self.expect(Token::R)?;
            let t=crate::nested::catalog_type(&crate::nested::NestedType::Enum(labels)).map_err(|e|format!("ENUM type: {e:?}"))?;
            return self.sequence_type_suffix(t);
        }
        if name=="tuple"{
            let mut children=Vec::new();
            if self.take(Token::L)&&!self.take(Token::R){
                loop{
                    if children.len()>=crate::nested::MAX_FIELDS{return Err("TUPLE field limit".into());}
                    let ty=crate::nested::catalog_schema(self.logical_type_at(depth+1)?).map_err(|e|format!("TUPLE child: {e:?}"))?;
                    children.push(ty);
                    if !self.take(Token::Comma){break;}
                }
                self.expect(Token::R)?;
            }
            let mut schema=crate::nested::NestedType::Tuple(children);
            while self.take(Token::LB){
                if self.take(Token::RB){schema=crate::nested::NestedType::List(Box::new(schema));}
                else{
                    let n=self.nonnegative()?;
                    if n==0||n>crate::list::MAX_ELEMENTS{return Err("ARRAY dimension limit".into());}
                    self.expect(Token::RB)?;
                    schema=crate::nested::NestedType::Array(Box::new(schema),n as u32);
                }
                schema.validate().map_err(|e|format!("TUPLE schema: {e:?}"))?;
            }
            return crate::nested::intern_catalog_schema(&schema).map_err(|e|format!("TUPLE schema: {e:?}"));
        }
        if name=="struct"||name=="union"{
            self.expect(Token::L)?;
            let mut fields=Vec::new();
            loop{
                if fields.len()>=crate::nested::MAX_FIELDS{return Err("STRUCT field limit".into());}
                let name=self.ident()?;
                let ty=crate::nested::catalog_schema(self.logical_type_at(depth+1)?).map_err(|e|format!("STRUCT field: {e:?}"))?;
                fields.push(crate::nested::Field{name,ty});
                if !self.take(Token::Comma){break;}
            }
            self.expect(Token::R)?;
            let mut schema=if name=="union"{crate::nested::NestedType::Union(fields)}else{crate::nested::NestedType::Struct(fields)};
            while self.take(Token::LB){
                if self.take(Token::RB){schema=crate::nested::NestedType::List(Box::new(schema));}
                else{
                    let n=self.nonnegative()?;
                    if n==0||n>crate::list::MAX_ELEMENTS{return Err("ARRAY dimension limit".into());}
                    self.expect(Token::RB)?;
                    schema=crate::nested::NestedType::Array(Box::new(schema),n as u32);
                }
                schema.validate().map_err(|e|format!("nested type: {e:?}"))?;
            }
            return crate::nested::intern_catalog_schema(&schema).map_err(|e|format!("STRUCT type: {e:?}"));
        }
        if name=="map"{
            self.expect(Token::L)?;
            let key=self.logical_type_at(depth+1)?;
            self.expect(Token::Comma)?;
            let value=self.logical_type_at(depth+1)?;
            self.expect(Token::R)?;
            let key=crate::nested::catalog_schema(key).map_err(|e|format!("MAP key schema: {e:?}"))?;
            let value=crate::nested::catalog_schema(value).map_err(|e|format!("MAP value schema: {e:?}"))?;
            let mut schema=crate::nested::NestedType::Map(Box::new(key),Box::new(value));
            while self.take(Token::LB){
                if self.take(Token::RB){schema=crate::nested::NestedType::List(Box::new(schema));}
                else{
                    let n=self.nonnegative()?;
                    if n==0||n>crate::list::MAX_ELEMENTS{return Err("ARRAY dimension limit".into());}
                    self.expect(Token::RB)?;
                    schema=crate::nested::NestedType::Array(Box::new(schema),n as u32);
                }
                schema.validate().map_err(|e|format!("MAP schema: {e:?}"))?;
            }
            return crate::nested::catalog_type(&schema).map_err(|e|format!("MAP schema: {e:?}"));
        }
        if name=="decimal"||name=="numeric"{
            let t=if self.take(Token::L){
                let w=self.nonnegative()?;
                let s=if self.take(Token::Comma){self.nonnegative()?}else{0};
                self.expect(Token::R)?;
                let w=u8::try_from(w).map_err(|_|"DECIMAL precision out of range")?;
                let s=u8::try_from(s).map_err(|_|"DECIMAL scale out of range")?;
                crate::numeric::DecimalType::new(w,s).map_err(|_|"invalid DECIMAL precision or scale")?
            }else{crate::numeric::DecimalType::default()};
            return self.sequence_type_suffix(LogicalType::Decimal(t));
        }
        if name=="time"&&self.eat("with"){self.word("time")?;self.word("zone")?;return Ok(LogicalType::TimeTz);}
        if name=="time"&&self.eat("without"){self.word("time")?;self.word("zone")?;return Ok(LogicalType::Time);}
        if name=="timestamp"&&self.eat("with"){self.word("time")?;self.word("zone")?;return Ok(LogicalType::TimestampTz);}
        if name=="timestamp"&&self.eat("without"){self.word("time")?;self.word("zone")?;return Ok(LogicalType::Timestamp);}
        if name=="double"{self.eat("precision");}
        let t=LogicalType::parse(&name).or_else(||self.aliases.get(&name).copied()).ok_or_else(||format!("unsupported SQL type {name}"))?;
        self.sequence_type_suffix(t)
    }
    fn sequence_type_suffix(&mut self,mut t:LogicalType)->Result<LogicalType,String>{
        while self.take(Token::LB){
            let dim=if self.take(Token::RB){None}else{
                let n=self.nonnegative()?;
                if n==0||n>crate::list::MAX_ELEMENTS{return Err("ARRAY dimension limit".into());}
                self.expect(Token::RB)?;
                Some(n as u32)
            };
            let child=crate::nested::catalog_schema(t).map_err(|e|format!("sequence child: {e:?}"))?;
            let schema=if let Some(n)=dim{crate::nested::NestedType::Array(Box::new(child),n)}else{crate::nested::NestedType::List(Box::new(child))};
            t=crate::nested::catalog_type(&schema).map_err(|e|format!("sequence schema: {e:?}"))?;
        }
        Ok(t)
    }
    fn scalar_node(&mut self)->Result<(),String>{
        self.scalar_nodes+=1;
        if self.scalar_nodes>256{Err("scalar expression too large".into())}else{Ok(())}
    }
    // Capture one parenthesized SELECT as canonical admitted tokens.
    // Reparse in the current catalog/type scope during statement
    // preparation. Round-trip equality prevents token reinterpretation.
    fn subquery_start(&self)->bool{
        matches!(self.peek(),Some(Token::Word(w)) if w=="select"||w=="with"||w=="values"||w=="table")
    }
    fn subquery_source(&mut self)->Result<Scalar,String>{
        if !self.subquery_start(){return Err("expected SELECT subquery".into());}
        self.capture_query_tokens()
    }
    fn capture_query_tokens(&mut self)->Result<Scalar,String>{
        let start=self.at;let mut nesting=0usize;
        while let Some(t)=self.peek(){
            match t{
                Token::L=>{nesting+=1;if nesting>64{return Err("subquery nesting limit".into());}},
                Token::R if nesting==0=>{
                    let tokens=&self.tokens[start..self.at];
                    let source=render_tokens(tokens);
                    if lex(&source)?.as_slice()!=tokens{return Err("subquery token round trip unsupported".into());}
                    self.at+=1;
                    return Ok(Scalar::TextLiteral(source));
                }
                Token::R=>nesting-=1,
                Token::Semi=>return Err("statement separator inside subquery".into()),
                _=>{},
            }
            self.at+=1;
        }
        Err("unterminated subquery".into())
    }
    fn primary(&mut self,depth:usize)->Result<Scalar,String>{
        if depth>64{return Err("scalar nesting too deep".into());}
        self.scalar_node()?;
        if self.peek()==Some(&Token::LB){
            // Preserve the existing fast literal codec, including its large
            // flat-list limit. Fall back to the expression grammar for nested
            // lists or computed elements.
            let start=self.at;
            if let Ok((text,ty))=self.sequence_literal(){return Ok(Scalar::Cast(Box::new(Scalar::TextLiteral(text)),ty,false));}
            self.at=start;
            self.expect(Token::LB)?;
            let mut args=Vec::new();
            if !self.take(Token::RB){
                loop{
                    if args.len()>=64{return Err("recursive LIST constructor argument limit".into());}
                    args.push(self.scalar(depth+1)?);
                    if self.take(Token::RB){break;}
                    self.expect(Token::Comma)?;
                }
            }
            return Ok(Scalar::ListCall(crate::list::Function::ListValue,args));
        }
        if self.eat("exists"){
            self.expect(Token::L)?;
            return Ok(Scalar::BinaryCall(crate::blob::Function::SubqueryExists,vec![self.subquery_source()?]));
        }
        if self.take(Token::L){
            if self.subquery_start(){
                return Ok(Scalar::BinaryCall(crate::blob::Function::SubqueryScalar,vec![self.subquery_source()?]));
            }
            if self.take(Token::R){return Ok(Scalar::ListCall(crate::list::Function::Row,Vec::new()));}
            let e=self.scalar(depth+1)?;
            if !self.take(Token::Comma){self.expect(Token::R)?;return Ok(e);}
            let mut args=vec![e];
            while !self.take(Token::R){
                if args.len()>=64{return Err("TUPLE argument limit".into());}
                args.push(self.scalar(depth+1)?);
                if !self.take(Token::Comma){self.expect(Token::R)?;break;}
            }
            return Ok(Scalar::ListCall(crate::list::Function::Row,args));
        }
        if let Some(v)=self.real_literal(){return Ok(Scalar::RealLiteral(v));}
        if matches!(self.peek(),Some(Token::Text(_))){return Ok(Scalar::TextLiteral(self.text_literal()?));}
        if matches!(self.tokens.get(self.at+1),Some(Token::Text(_))){
            let ty=match self.peek(){Some(Token::Word(w))=>LogicalType::parse(w).filter(|t|t.is_temporal()||matches!(t,LogicalType::Uuid|LogicalType::Blob|LogicalType::BitString)),_=>None};
            if let Some(ty)=ty{
                self.next();
                return Ok(Scalar::Cast(Box::new(Scalar::TextLiteral(self.text_literal()?)),ty,false));
            }
        }
        if self.eat("case"){
            let simple=!matches!(self.peek(),Some(Token::Word(w)) if w=="when");
            let mut args=if simple{vec![self.scalar(depth+1)?]}else{Vec::new()};
            let start=args.len();
            while self.eat("when"){
                if args.len()>=62+start{return Err("CASE arm limit".into());}
                args.push(self.scalar(depth+1)?);
                self.word("then")?;
                args.push(self.scalar(depth+1)?);
            }
            if args.len()==start{return Err("CASE requires WHEN".into());}
            args.push(if self.eat("else"){self.scalar(depth+1)?}else{Scalar::Literal(None)});
            self.word("end")?;
            return Ok(Scalar::BinaryCall(if simple{crate::blob::Function::CaseValue}else{crate::blob::Function::CaseWhen},args));
        }
        // SQL clock keywords need no parentheses. Function aliases
        // continue through the ordinary temporal call parser.
        let clock=match self.peek(){
            Some(Token::Word(w)) if matches!(w.as_str(),"current_date"|"current_timestamp"|"current_time"|"localtimestamp"|"localtime")
                &&self.tokens.get(self.at+1)!=Some(&Token::L)&&self.tokens.get(self.at+1)!=Some(&Token::Dot)
                =>crate::temporal::CalendarCall::parse(w),
            _=>None,
        };
        if let Some(clock)=clock{
            self.next();
            return Ok(Scalar::TemporalCall(clock,Vec::new()));
        }
        // DuckDB supports both POSITION(needle IN haystack) and the
        // comma form POSITION(haystack, needle). Lower to the existing
        // character-aware INSTR kernel; IN is a delimiter, not a predicate.
        if matches!(self.peek(),Some(Token::Word(w)) if w=="position") &&
            self.tokens.get(self.at+1)==Some(&Token::L){
            self.next();self.expect(Token::L)?;
            let first=self.scalar_concat(depth+1)?;
            let in_form=self.eat("in");
            if !in_form{self.expect(Token::Comma)?;}
            let second=self.scalar(depth+1)?;
            self.expect(Token::R)?;
            let args=if in_form{vec![second,first]}else{vec![first,second]};
            return Ok(Scalar::BinaryCall(crate::blob::Function::Instr,args));
        }
        if self.eat("extract"){
            self.expect(Token::L)?;let part=self.ident()?;self.word("from")?;
            let e=self.scalar(depth+1)?;self.expect(Token::R)?;
            return Ok(Scalar::TemporalPart(part,Box::new(e),false));
        }
        // Named calendar-part functions use the same expression
        // representation as DATE_PART and EXTRACT.
        if self.tokens.get(self.at+1)==Some(&Token::L){
            let part=match self.peek(){
                Some(Token::Word(w))=>crate::temporal::Part::named_function(w),
                _=>None,
            };
            if let Some(part)=part{
                self.next();self.expect(Token::L)?;
                let input=self.scalar(depth+1)?;
                if part=="timezone"&&self.take(Token::Comma){
                    let timestamp=self.scalar(depth+1)?;self.expect(Token::R)?;
                    return Ok(Scalar::TemporalCall(crate::temporal::CalendarCall::TimezoneConvert,vec![input,timestamp]));
                }
                self.expect(Token::R)?;
                return Ok(Scalar::TemporalPart(part.into(),Box::new(input),false));
            }
        }
        // Named arithmetic operators are the same typed expression
        // as their infix spelling, including overflow and NULL behavior.
        if self.tokens.get(self.at+1)==Some(&Token::L){
            let op=match self.peek(){
                Some(Token::Word(w))=>match w.as_str(){
                    "add"=>Some(Arithmetic::Add),
                    "subtract"=>Some(Arithmetic::Subtract),
                    "multiply"=>Some(Arithmetic::Multiply),
                    _=>None,
                },
                _=>None,
            };
            if let Some(op)=op{
                self.next();self.expect(Token::L)?;
                let a=self.scalar(depth+1)?;self.expect(Token::Comma)?;
                let b=self.scalar(depth+1)?;self.expect(Token::R)?;
                return Ok(Scalar::Binary(op,Box::new(a),Box::new(b)));
            }
        }
        if self.tokens.get(self.at+1)==Some(&Token::L){
            let list=match self.peek(){Some(Token::Word(w))=>crate::list::Function::parse(w),_=>None};
            if let Some(function)=list{
                let push_front=matches!(self.peek(),Some(Token::Word(w)) if w=="array_push_front");
                self.next();self.expect(Token::L)?;
                if matches!(function,crate::list::Function::UnionValue|crate::list::Function::StructPack|crate::list::Function::StructInsert|crate::list::Function::StructUpdate){
                    let mut args=Vec::new();
                    if !matches!(function,crate::list::Function::StructPack|crate::list::Function::UnionValue){
                        args.push(self.scalar(depth+1)?);
                        self.expect(Token::Comma)?;
                    }
                    loop{
                        if args.len()>=128{return Err("STRUCT named argument limit".into());}
                        let field=self.ident()?;
                        self.expect(Token::Colon)?;self.expect(Token::Op(Compare::Eq))?;
                        args.push(Scalar::TextLiteral(field));
                        args.push(self.scalar(depth+1)?);
                        if !self.take(Token::Comma){break;}
                    }
                    self.expect(Token::R)?;
                    if !function.accepts_arity(args.len()){return Err("invalid named function arity".into());}
                    return Ok(Scalar::ListCall(function,args));
                }
                if function==crate::list::Function::Unnest{
                    let expr=self.scalar(depth+1)?;
                    let mut args=vec![expr];
                    if self.take(Token::Comma){
                        let name=self.ident()?;
                        self.expect(Token::Colon)?;self.expect(Token::Op(Compare::Eq))?;
                        let depth=match name.as_str(){
                            "recursive"=>if self.eat("true"){crate::nested::MAX_DEPTH as i64}else if self.eat("false"){1}else{return Err("UNNEST recursive requires boolean constant".into());},
                            "max_depth"=>match self.next(){Some(Token::Int(n)) if n>0&&n<=crate::nested::MAX_DEPTH as u128=>n as i64,_=>return Err("UNNEST max_depth out of range".into())},
                            _=>return Err("unsupported UNNEST option".into()),
                        };
                        args.push(Scalar::Literal(Some(depth)));
                    }
                    self.expect(Token::R)?;
                    return Ok(Scalar::ListCall(function,args));
                }
                if function==crate::list::Function::Reduce{
                    let list=self.scalar(depth+1)?;
                    self.expect(Token::Comma)?;self.word("lambda")?;
                    let acc=self.ident()?;self.expect(Token::Comma)?;
                    let elem=self.ident()?;
                    let index=if self.take(Token::Comma){self.ident()?}else{String::new()};
                    if acc==elem||acc==index||elem==index{return Err("duplicate lambda parameter".into());}
                    self.expect(Token::Colon)?;
                    let body=self.scalar(depth+1)?;
                    let mut args=vec![list,Scalar::TextLiteral(acc),Scalar::TextLiteral(elem),Scalar::TextLiteral(index),body];
                    if self.take(Token::Comma){args.push(self.scalar(depth+1)?);}
                    self.expect(Token::R)?;
                    return Ok(Scalar::ListCall(function,args));
                }
                if matches!(function,crate::list::Function::Transform|crate::list::Function::Filter){
                    let list=self.scalar(depth+1)?;
                    self.expect(Token::Comma)?;self.word("lambda")?;
                    let param=self.ident()?;
                    let index=if self.take(Token::Comma){self.ident()?}else{String::new()};
                    if param==index{return Err("duplicate lambda parameter".into());}
                    self.expect(Token::Colon)?;
                    let body=self.scalar(depth+1)?;
                    self.expect(Token::R)?;
                    return Ok(Scalar::ListCall(function,vec![list,Scalar::TextLiteral(param),Scalar::TextLiteral(index),body]));
                }
                if self.take(Token::R){
                    if !function.accepts_arity(0){return Err("invalid LIST function arity".into());}
                    return Ok(Scalar::ListCall(function,Vec::new()));
                }
                let mut args=vec![self.scalar(depth+1)?];
                while self.take(Token::Comma){
                    if args.len()>=64{return Err("LIST function argument limit".into());}
                    args.push(self.scalar(depth+1)?);
                }
                self.expect(Token::R)?;
                if !function.accepts_arity(args.len()){return Err("invalid LIST function arity".into());}
                if push_front{args.swap(0,1);}
                return Ok(Scalar::ListCall(function,args));
            }
            let binary=match self.peek(){Some(Token::Word(w))=>crate::blob::Function::parse(w),_=>None};
            if let Some(function)=binary{
                self.next();self.expect(Token::L)?;
                use crate::blob::Function as F;
                // Lower SQL-standard text syntax to the same native
                // functions as the existing comma-delimited calls.
                if function==F::Substring{
                    let input=self.scalar(depth+1)?;
                    let mut args=vec![input];
                    if self.eat("from"){
                        args.push(self.scalar(depth+1)?);
                        if self.eat("for"){args.push(self.scalar(depth+1)?);}
                    }else if self.eat("for"){
                        args.push(Scalar::Literal(Some(1)));
                        args.push(self.scalar(depth+1)?);
                    }else{
                        while self.take(Token::Comma){
                            if args.len()>=3{return Err("invalid SUBSTRING arity".into());}
                            args.push(self.scalar(depth+1)?);
                        }
                    }
                    self.expect(Token::R)?;
                    if !function.accepts_arity(args.len()){return Err("invalid SUBSTRING arity".into());}
                    return Ok(Scalar::BinaryCall(function,args));
                }
                if function==F::Trim{
                    let directional=!matches!(self.tokens.get(self.at+1),Some(Token::Comma|Token::R|Token::Dot));
                    let trim=if directional&&self.eat("leading"){F::LTrim}
                        else if directional&&self.eat("trailing"){F::RTrim}
                        else {if directional{self.eat("both");} F::Trim};
                    let args=if self.eat("from"){
                        vec![self.scalar(depth+1)?]
                    }else{
                        let first=self.scalar(depth+1)?;
                        if self.eat("from"){
                            vec![self.scalar(depth+1)?,first]
                        }else if self.take(Token::Comma){
                            vec![first,self.scalar(depth+1)?]
                        }else{vec![first]}
                    };
                    self.expect(Token::R)?;
                    return Ok(Scalar::BinaryCall(trim,args));
                }
                let mut args=Vec::new();
                if !self.take(Token::R){
                    loop{
                        if args.len()>=32{return Err("binary function argument limit".into());}
                        args.push(self.scalar(depth+1)?);
                        if self.take(Token::R){break;}
                        self.expect(Token::Comma)?;
                    }
                }
                if matches!(function,F::LikeMatch(..))&&args.len()!=3{
                    return Err("LIKE escape function requires three arguments".into());
                }
                if !function.accepts_arity(args.len()){return Err("invalid binary function arity".into());}
                return Ok(Scalar::BinaryCall(function,args));
            }
            let function=match self.peek(){Some(Token::Word(w))=>crate::temporal::CalendarCall::parse(w),_=>None};
            if let Some(function)=function{
                self.next();self.expect(Token::L)?;
                let mut args=Vec::new();
                if !self.take(Token::R){
                    loop{
                        if args.len()>=7{return Err("temporal argument limit".into());}
                        args.push(self.scalar(depth+1)?);
                        if self.take(Token::R){break;}
                        self.expect(Token::Comma)?;
                    }
                }
                if !function.accepts_arity(args.len()){return Err("invalid temporal function arity".into());}
                if function==crate::temporal::CalendarCall::MakeTimestampTz&&args.len()==7{
                    let zone=args.pop().ok_or("missing time zone")?;
                    let local=Scalar::TemporalCall(crate::temporal::CalendarCall::MakeTimestamp,args);
                    return Ok(Scalar::TemporalCall(crate::temporal::CalendarCall::TimezoneConvert,vec![zone,local]));
                }
                return Ok(Scalar::TemporalCall(function,args));
            }
        }
        let complete=self.eat("date_sub")||self.eat("datesub");
        if complete||self.eat("date_diff")||self.eat("datediff"){
            use crate::temporal::CalendarCall as C;
            self.expect(Token::L)?;let unit=self.scalar(depth+1)?;self.expect(Token::Comma)?;
            let a=self.scalar(depth+1)?;self.expect(Token::Comma)?;
            let b=self.scalar(depth+1)?;self.expect(Token::R)?;
            return Ok(match unit{
                Scalar::TextLiteral(part)=>Scalar::TemporalDiff(part,Box::new(a),Box::new(b),complete),
                unit=>Scalar::TemporalCall(if complete{C::DynamicSub}else{C::DynamicDiff},vec![unit,a,b]),
            });
        }
        let truncate=self.eat("date_trunc")||self.eat("datetrunc");
        if truncate||self.eat("date_part")||self.eat("datepart"){
            use crate::temporal::CalendarCall as C;
            self.expect(Token::L)?;let unit=self.scalar(depth+1)?;self.expect(Token::Comma)?;
            let e=self.scalar(depth+1)?;self.expect(Token::R)?;
            return Ok(match unit{
                Scalar::TextLiteral(part) if !truncate&&part.eq_ignore_ascii_case("epoch")=>Scalar::TemporalCall(C::Epoch,vec![e]),
                Scalar::TextLiteral(part) if !truncate&&part.eq_ignore_ascii_case("julian")=>Scalar::TemporalCall(C::Julian,vec![e]),
                Scalar::TextLiteral(part)=>Scalar::TemporalPart(part,Box::new(e),truncate),
                unit=>Scalar::TemporalCall(if truncate{C::DynamicTrunc}else{C::DynamicPart},vec![unit,e]),
            });
        }
        // Fold a signed numeric literal before range checking, admitting
        // i64::MIN without first trying to represent its positive magnitude.
        if matches!(self.peek(),Some(Token::Int(_))) ||
            matches!(self.peek(),Some(Token::Plus|Token::Minus)) &&
            matches!(self.tokens.get(self.at+1),Some(Token::Int(_)))
        {
            let v=self.literal()?;
            return Ok(match v{
                Some(v)=>match v.as_i128().and_then(|n|i64::try_from(n).ok()){
                    Some(v)=>Scalar::Literal(Some(v)),None=>Scalar::WideLiteral(v)},
                None=>Scalar::Literal(None),
            });
        }
        if self.eat("null"){return Ok(Scalar::Literal(None));}
        if self.eat("true"){return Ok(Scalar::Boolean(true));}
        if self.eat("false"){return Ok(Scalar::Boolean(false));}
        let try_cast=self.eat("try_cast");
        if try_cast||self.eat("cast"){
            self.expect(Token::L)?;
            let e=self.scalar(depth+1)?;self.word("as")?;
            let ty=self.logical_type()?;self.expect(Token::R)?;
            return Ok(Scalar::Cast(Box::new(e),ty,try_cast));
        }
        if self.take(Token::BitOp(crate::list::Function::BitwiseNot)){
            self.scalar_node()?;
            return Ok(Scalar::ListCall(crate::list::Function::BitwiseNot,vec![self.primary(depth+1)?]));
        }
        if self.take(Token::Plus){return self.primary(depth+1);}
        if self.take(Token::Minus){
            return Ok(Scalar::Binary(Arithmetic::Subtract,Box::new(Scalar::Literal(Some(0))),
                Box::new(self.primary(depth+1)?)));
        }
        Ok(Scalar::Column(self.name()?))
    }
    fn indexed_primary(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.primary(depth)?;
        loop{
            if self.take(Token::LB){
                self.scalar_node()?;
                let index=self.scalar(depth+1)?;self.expect(Token::RB)?;
                e=Scalar::ListCall(crate::list::Function::Subscript,vec![e,index]);
            }else if self.take(Token::Dot){
                self.scalar_node()?;
                let field=self.ident()?;
                e=Scalar::ListCall(crate::list::Function::StructExtract,vec![e,Scalar::TextLiteral(field)]);
            }else if matches!(self.peek(),Some(Token::Word(w)) if w=="at")&&
                matches!(self.tokens.get(self.at+1),Some(Token::Word(w)) if w=="time")&&
                matches!(self.tokens.get(self.at+2),Some(Token::Word(w)) if w=="zone"){
                self.next();self.next();self.next();self.scalar_node()?;
                let zone=self.primary(depth+1)?;
                e=Scalar::TemporalCall(crate::temporal::CalendarCall::TimezoneConvert,vec![zone,e]);
            }else{break;}
        }
        Ok(e)
    }
    fn power(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.indexed_primary(depth)?;
        while self.take(Token::Power){
            self.scalar_node()?;
            e=Scalar::BinaryCall(crate::blob::Function::Math(crate::numeric::MathFunction::Pow),
                vec![e,self.indexed_primary(depth)?]);
        }
        Ok(e)
    }
    fn product(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.power(depth)?;
        loop{
            if self.take(Token::Star){
                self.scalar_node()?;
                e=Scalar::Binary(Arithmetic::Multiply,Box::new(e),Box::new(self.power(depth)?));
                continue;
            }
            use crate::numeric::MathFunction as M;
            let f=if self.take(Token::Slash){M::Divide}
                else if self.take(Token::IntSlash){M::IntDivide}
                else if self.take(Token::Percent){M::Mod}
                else{break;};
            self.scalar_node()?;
            e=Scalar::BinaryCall(crate::blob::Function::Math(f),vec![e,self.power(depth)?]);
        }
        Ok(e)
    }
    fn sum(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.product(depth)?;
        loop{
            let op=if self.take(Token::Plus){Arithmetic::Add}
                else if self.take(Token::Minus){Arithmetic::Subtract}else{break;};
            self.scalar_node()?;
            e=Scalar::Binary(op,Box::new(e),Box::new(self.product(depth)?));
        }
        Ok(e)
    }
    fn scalar_not(&mut self,depth:usize)->Result<Scalar,String>{
        if depth>64{return Err("scalar nesting too deep".into());}
        if self.eat("not"){
            self.scalar_node()?;return Ok(Scalar::Not(Box::new(self.scalar_not(depth+1)?)));
        }
        let mut e=self.scalar_concat(depth)?;
        if let Some(Token::Op(op))=self.peek().cloned(){
            self.next();self.scalar_node()?;
            let all=self.eat("all");
            if all||self.eat("any")||self.eat("some"){
                self.expect(Token::L)?;
                e=Scalar::BinaryCall(crate::blob::Function::SubqueryQuantified(op,all),vec![e,self.subquery_source()?]);
            }else{
                e=Scalar::ListCall(crate::list::Function::Comparison(op),vec![e,self.scalar_concat(depth)?]);
            }
        }else if self.eat("is"){
            let not=self.eat("not");self.scalar_node()?;
            if self.eat("distinct"){
                self.word("from")?;
                e=Scalar::BinaryCall(crate::blob::Function::DistinctFrom(not),vec![e,self.scalar_concat(depth)?]);
            }else{
                self.word("null")?;
                e=Scalar::ListCall(crate::list::Function::IsNull(not),vec![e]);
            }
        }else{
            let saved=self.at;let neg=self.eat("not");
            use crate::blob::Function as F;
            if self.eat("between"){
                self.scalar_node()?;
                let lo=self.scalar_concat(depth)?;self.word("and")?;
                let hi=self.scalar_concat(depth)?;
                e=Scalar::BinaryCall(F::Between(neg),vec![e,lo,hi]);
            }else if self.eat("in"){
                self.scalar_node()?;self.expect(Token::L)?;
                if self.subquery_start(){
                    return Ok(Scalar::BinaryCall(F::SubqueryQuantified(if neg{Compare::Ne}else{Compare::Eq},neg),vec![e,self.subquery_source()?]));
                }
                let mut args=vec![e];
                loop{
                    if args.len()>=65{return Err("IN tuple limit".into());}
                    args.push(self.scalar(depth+1)?);
                    if !self.take(Token::Comma){break;}
                }
                self.expect(Token::R)?;e=Scalar::BinaryCall(F::TupleIn(neg),args);
            }else{
                let insensitive=self.eat("ilike");
                if insensitive||self.eat("like"){
                    self.scalar_node()?;
                    let mut args=vec![e,self.scalar_concat(depth)?];
                    if self.eat("escape"){args.push(self.scalar_concat(depth)?);}
                    e=Scalar::BinaryCall(F::LikeMatch(insensitive,neg),args);
                }else{self.at=saved;}
            }
        }
        Ok(e)
    }
    fn scalar_concat(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.sum(depth)?;
        loop{
            if self.take(Token::Concat){
                self.scalar_node()?;
                e=Scalar::BinaryCall(crate::blob::Function::Concat,vec![e,self.sum(depth)?]);
            }else if let Some(Token::BitOp(op))=self.peek().cloned(){
                if op==crate::list::Function::BitwiseNot{break;}
                self.next();self.scalar_node()?;
                e=Scalar::ListCall(op,vec![e,self.sum(depth)?]);
            }else{break;}
        }
        Ok(e)
    }
    fn scalar_json_arrow(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.scalar_not(depth)?;
        while let Some(Token::JsonArrow(text))=self.peek().cloned(){
            self.next();self.scalar_node()?;
            let path=self.scalar_not(depth)?;
            let f=if text{crate::list::Function::JsonArrowText}else{crate::list::Function::JsonArrow};
            e=Scalar::ListCall(f,vec![e,path]);
        }
        Ok(e)
    }
    fn scalar_and(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.scalar_json_arrow(depth)?;
        while self.eat("and"){
            self.scalar_node()?;e=Scalar::Logic(true,Box::new(e),Box::new(self.scalar_json_arrow(depth)?));
        }
        Ok(e)
    }
    fn scalar(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.scalar_and(depth)?;
        while self.eat("or"){
            self.scalar_node()?;e=Scalar::Logic(false,Box::new(e),Box::new(self.scalar_and(depth)?));
        }
        Ok(e)
    }
    fn json_argument(&mut self)->Result<JsonArgument,String>{
        if self.eat("null"){return Ok(JsonArgument::Literal(None));}
        if matches!(self.peek(),Some(Token::Text(_))){return Ok(JsonArgument::Literal(Some(self.text_literal()?)));}
        Ok(JsonArgument::Column(self.name()?))
    }
    fn series_timestamp(&mut self)->Result<Option<i64>,String>{
        if self.eat("null"){return Ok(None);}
        let date=if self.eat("date"){true}else{self.word("timestamp")?;false};
        let s=self.text_literal()?;
        let n=if date{crate::temporal::date_to_timestamp(crate::temporal::parse_date(&s)?)?}else{crate::temporal::parse_timestamp(&s)?};
        if n==i64::MIN||n==i64::MAX{return Err("series bounds must be finite".into());}
        Ok(Some(n))
    }
    fn ppr_name(&mut self)->Result<String,String>{
        let name=self.text_literal()?;
        let mut bytes=name.bytes();
        if !bytes.next().is_some_and(|b|b.is_ascii_alphabetic()||b==b'_')||
            !bytes.all(|b|b.is_ascii_alphanumeric()||b==b'_'){return Err("PPR requires an ordinary table or column identifier".into());}
        Ok(name.to_ascii_lowercase())
    }
    fn ppr_weight_name(&mut self)->Result<Option<String>,String>{
        if self.eat("null"){Ok(None)}else{self.ppr_name().map(Some)}
    }
    fn ppr_size(&mut self)->Result<usize,String>{
        match self.next(){Some(Token::Int(n))=>usize::try_from(n).map_err(|_|"PPR integer argument overflow".into()),_=>Err("PPR requires a nonnegative integer literal".into())}
    }
    fn ppr_real(&mut self)->Result<f64,String>{
        match self.next(){
            Some(Token::Int(n))=>Ok(n as f64),
            Some(Token::Real(s))=>s.parse().map_err(|_|"invalid PPR numeric argument".into()),
            _=>Err("PPR requires a nonnegative numeric literal".into()),
        }
    }
    fn relation(&mut self)->Result<Relation,String>{
        if self.take(Token::L){
            let Scalar::TextLiteral(query)=self.subquery_source()?else{return Err("invalid derived query".into());};
            // Explicit aliases are supported with or without AS.
            let alias=if self.eat("as"){self.ident()?}
                else if matches!(self.peek(),Some(Token::QuotedIdent(_))) || matches!(self.peek(),Some(Token::Word(w)) if !matches!(w.as_str(),"where"|"join"|"inner"|"left"|"right"|"full"|"semi"|"anti"|"cross"|"asof"|"positional"|"natural"|"using"|"group"|"window"|"qualify"|"order"|"limit"|"offset"|"union"|"intersect"|"except"|"on")){self.ident()?}
                else{"\0.derived".into()};
            let columns=if self.take(Token::L){
                let mut names=vec![self.ident()?];
                while self.take(Token::Comma){if names.len()>=256{return Err("derived alias width limit".into());}names.push(self.ident()?);}
                self.expect(Token::R)?;Some(names)
            }else{None};
            return Ok(Relation{table:"\0.derived".into(),alias,json_source:None,series_source:None,unnest_source:None,ppr_source:None,
                derived:Some(DerivedSource{query,columns,lateral:false})});
        }
        let first=self.ident()?;
        if first=="personalized_pagerank"&&self.take(Token::L){
            let nodes=self.ppr_name()?;self.expect(Token::Comma)?;
            let node_id=self.ppr_name()?;self.expect(Token::Comma)?;
            let edges=self.ppr_name()?;self.expect(Token::Comma)?;
            let source=self.ppr_name()?;self.expect(Token::Comma)?;
            let target=self.ppr_name()?;self.expect(Token::Comma)?;
            let edge_weight=self.ppr_weight_name()?;self.expect(Token::Comma)?;
            let seeds=self.ppr_name()?;self.expect(Token::Comma)?;
            let seed_id=self.ppr_name()?;self.expect(Token::Comma)?;
            let seed_weight=self.ppr_weight_name()?;self.expect(Token::Comma)?;
            let top_k=self.ppr_size()?;
            let mut options=crate::graph::PprOptions::default();
            if self.take(Token::Comma){
                options.damping=self.ppr_real()?;
                if self.take(Token::Comma){
                    options.tolerance=self.ppr_real()?;
                    if self.take(Token::Comma){options.max_iterations=self.ppr_size()?;}
                }
            }
            self.expect(Token::R)?;
            let alias=if self.eat("as"){self.ident()?}else{first.clone()};
            let ppr_source=Some(PprSource{nodes,node_id,edges,source,target,edge_weight,seeds,seed_id,seed_weight,top_k,options});
            return Ok(Relation{table:first,alias,json_source:None,series_source:None,unnest_source:None,ppr_source,derived:None});
        }
        if first=="unnest"&&self.take(Token::L){
            let input=self.scalar(0)?;
            self.expect(Token::R)?;
            let ordinality=if self.eat("with"){self.word("ordinality")?;true}else{false};
            let alias=if self.eat("as"){self.ident()?}else{first.clone()};
            let columns=if self.take(Token::L){
                let mut names=vec![self.ident()?];
                while self.take(Token::Comma){
                    if names.len()>=2{return Err("UNNEST column alias width".into());}
                    names.push(self.ident()?);
                }
                self.expect(Token::R)?;Some(names)
            }else{None};
            return Ok(Relation{table:first,alias,json_source:None,series_source:None,unnest_source:Some(UnnestSource{input,ordinality,columns}),ppr_source:None,derived:None});
        }
        if matches!(first.as_str(),"range"|"generate_series")&&self.take(Token::L){
            let mut args=Vec::new();
            let mut input_columns=Vec::new();
            let temporal=if matches!(self.peek(),Some(Token::Word(w)) if w=="date"||w=="timestamp")||
                (matches!(self.peek(),Some(Token::Word(w)) if w=="null")&&self.tokens.get(self.at+1)==Some(&Token::Comma)&&matches!(self.tokens.get(self.at+2),Some(Token::Word(w)) if w=="date"||w=="timestamp")){
                let start=self.series_timestamp()?;self.expect(Token::Comma)?;
                let stop=self.series_timestamp()?;self.expect(Token::Comma)?;
                let step=if self.eat("null"){None}else{self.word("interval")?;Some(crate::temporal::Interval::parse(&self.text_literal()?)?)};
                Some(TemporalSeries{start,stop,step})
            }else{
            loop{
                if args.len()>=3{return Err("series accepts at most three arguments".into());}
                if matches!(self.peek(),Some(Token::Word(w)) if !matches!(w.as_str(),"null"|"true"|"false")){
                    input_columns.push(Some(self.name()?));args.push(None);
                }else{
                    let value=self.literal()?.map(|n|match n{
                        Integer::Signed(v)=>i64::try_from(v).map_err(|_|"series BIGINT argument overflow"),
                        Integer::Unsigned(v)=>i64::try_from(v).map_err(|_|"series BIGINT argument overflow"),
                    }).transpose()?;
                    args.push(value);input_columns.push(None);
                }
                if !self.take(Token::Comma){break;}
            }
            None};
            self.expect(Token::R)?;
            let ordinality=if self.eat("with"){self.word("ordinality")?;true}else{false};
            let alias=if self.eat("as"){self.ident()?}else{first.clone()};
            let columns=if self.take(Token::L){
                let mut names=vec![self.ident()?];
                while self.take(Token::Comma){
                    if names.len()>=2{return Err("series column alias width".into());}
                    names.push(self.ident()?);
                }
                self.expect(Token::R)?;
                Some(names)
            }else{None};
            let inclusive=first=="generate_series";
            return Ok(Relation{table:first,alias,json_source:None,series_source:Some(SeriesSource{args,input_columns,temporal,inclusive,ordinality,columns}),unnest_source:None,ppr_source:None,derived:None});
        }
        if matches!(first.as_str(),"json_each"|"json_tree")&&self.take(Token::L){
            let document=self.json_argument()?;
            let path=if self.take(Token::Comma){self.json_argument()?}else{JsonArgument::Literal(Some("$".into()))};
            self.expect(Token::R)?;
            let alias=if self.eat("as"){self.ident()?}else{first.clone()};
            let tree=first=="json_tree";
            return Ok(Relation{table:first,alias,json_source:Some(JsonSource{document,path,tree}),series_source:None,unnest_source:None,ppr_source:None,derived:None});
        }
        let (table,default_alias)=if self.take(Token::Dot){
            let name=self.ident()?;
            let key=match first.as_str(){
                "main"=>main_relation_name(&name),
                "recurring"=>recurring_name(&name),
                _=>return Err("unknown or unsupported relation schema".into()),
            };
            (key,name)
        }else{(first.clone(),first)};
        let alias=if self.eat("as"){self.ident()?}
            else if matches!(self.peek(),Some(Token::QuotedIdent(_))) || matches!(self.peek(),Some(Token::Word(w)) if !matches!(w.as_str(),
                "where"|"join"|"inner"|"left"|"right"|"full"|"outer"|"semi"|"anti"|"cross"|"asof"|
                "positional"|"natural"|"using"|"on"|"group"|"having"|"window"|"qualify"|"order"|"limit"|"offset"|
                "union"|"intersect"|"except"|"fetch"|"sample"|"tablesample"|"pivot"|"unpivot"|"with"|"returning"
            )){self.ident()?}else{default_alias};
        Ok(Relation{table,alias,json_source:None,series_source:None,unnest_source:None,ppr_source:None,derived:None})
    }
    fn window_bound(&mut self,unit:FrameUnit)->Result<FrameBound,String>{
        use FrameBound::*;
        if self.eat("unbounded"){
            if self.eat("preceding"){return Ok(UnboundedPreceding);}
            self.word("following")?;return Ok(UnboundedFollowing);
        }
        if self.eat("current"){self.word("row")?;return Ok(Current);}
        if self.eat("interval"){
            if unit!=FrameUnit::Range{return Err("INTERVAL offset requires RANGE".into());}
            let raw=if matches!(self.peek(),Some(Token::Text(_))){
                let raw=self.text_literal()?;
                // Also support the standard INTERVAL '3' DAY spelling.
                if raw.parse::<i128>().is_ok(){format!("{raw} {}",self.ident()?)}else{raw}
            }else{
                let n=self.nonnegative()?;
                format!("{n} {}",self.ident()?)
            };
            let i=crate::temporal::Interval::parse(&raw)?;
            if i.months<0||i.days<0||i.micros<0{return Err("negative or mixed-sign window interval".into());}
            if self.eat("preceding"){return Ok(IntervalPreceding(i.months,i.days,i.micros));}
            self.word("following")?;return Ok(IntervalFollowing(i.months,i.days,i.micros));
        }
        self.take(Token::Plus);
        if unit==FrameUnit::Range{
            if let Some(Token::Real(raw))=self.peek().cloned(){
                self.next();
                let (whole,frac)=raw.split_once('.').ok_or("RANGE decimal offset requires fixed-point notation")?;
                if frac.is_empty()||frac.len()>38||!whole.bytes().chain(frac.bytes()).all(|b|b.is_ascii_digit()){
                    return Err("invalid RANGE decimal offset".into());
                }
                let n=format!("{whole}{frac}").parse::<u128>().map_err(|_|"RANGE decimal offset overflow")?;
                if n>=10u128.pow(38){return Err("RANGE decimal offset exceeds 38 digits".into());}
                let scale=frac.len() as u8;
                if self.eat("preceding"){return Ok(DecimalPreceding(n,scale));}
                self.word("following")?;return Ok(DecimalFollowing(n,scale));
            }
        }
        let n=match self.next(){Some(Token::Int(n))=>usize::try_from(n).map_err(|_|"window offset overflow")?,
            _=>return Err("expected nonnegative window offset".into())};
        if self.eat("preceding"){Ok(Preceding(n))}
        else{self.word("following")?;Ok(Following(n))}
    }
    fn window_probability(&mut self)->Result<(i64,u64),String>{
        let neg=self.take(Token::Minus);if !neg{self.take(Token::Plus);}
        let raw=match self.next(){
            Some(Token::Int(n))=>n.to_string(),Some(Token::Real(s))=>s,
            _=>return Err("window quantile requires a constant decimal probability".into()),
        };
        let (whole,frac)=raw.split_once('.').unwrap_or((&raw,""));
        if frac.len()>18||!whole.bytes().chain(frac.bytes()).all(|b|b.is_ascii_digit()){
            return Err("window quantile requires fixed-point probability with <=18 fractional digits".into());
        }
        let den=10u64.pow(frac.len() as u32);
        let num=format!("{whole}{frac}").parse::<u64>().map_err(|_|"invalid window quantile probability")?;
        if num>den{return Err("quantile probability must be between -1 and 1".into());}
        Ok((if neg{-(num as i64)}else{num as i64},den))
    }
    fn window_item(&mut self)->Result<Option<Item>,String>{
        use WindowKind::*;
        let kind=match self.peek(){
            Some(Token::Word(w))=>match w.as_str(){
                "row_number"=>RowNumber,"rank"=>Rank,"dense_rank"=>DenseRank,
                "percent_rank"=>PercentRank,"cume_dist"=>CumeDist,"ntile"=>Ntile(0),
                "lag"=>Lag(1),"lead"=>Lead(1),"first_value"=>FirstValue,"last_value"=>LastValue,"nth_value"=>NthValue(0),
                "count"=>Count,"sum"=>Sum,"avg"=>Avg,"min"=>Min,"max"=>Max,"median"=>Median,"mode"=>Mode,
                "quantile_cont"=>QuantileCont(0,1),"quantile_disc"|"quantile"=>QuantileDisc(0,1),
                _=>match crate::statistics::Statistic::parse(w){Some(s)=>Stat(s),None=>return Ok(None)},
            },
            _=>return Ok(None),
        };
        if self.tokens.get(self.at+1)!=Some(&Token::L){return Ok(None);}
        // Ordinary aggregate calls must remain with the aggregate parser.
        if kind.aggregate(){
            let mut depth=0usize;let mut over=false;
            for (i,t) in self.tokens.iter().enumerate().skip(self.at+1){
                match t{
                    Token::L=>depth+=1,
                    Token::R=>{depth-=1;if depth==0{
                        over=matches!(self.tokens.get(i+1),Some(Token::Word(w)) if w=="over"||w=="filter");break;
                    }},
                    _=>{},
                }
            }
            if !over{return Ok(None);}
        }
        self.ident()?;self.expect(Token::L)?;
        let distinct=self.eat("distinct");
        if distinct&&!matches!(kind,Count|Sum|Avg|Min|Max){return Err("DISTINCT not yet supported for this window function".into());}
        let mut args=Vec::new();
        let mut offset_arg=false;let mut default_arg=false;
        let kind=match kind{
            Ntile(_)=>{let n=self.nonnegative()?;if n==0{return Err("NTILE requires a positive bucket count".into());}Ntile(n)},
            Lag(_)|Lead(_)=>{
                args.push(Scalar::Column(self.name()?));
                if self.take(Token::Comma){
                    offset_arg=true;args.push(self.scalar(0)?);
                    if self.take(Token::Comma){default_arg=true;args.push(self.scalar(0)?);}
                }
                kind
            }
            NthValue(_)=>{
                args.push(Scalar::Column(self.name()?));self.expect(Token::Comma)?;
                let n=self.nonnegative()?;if n==0{return Err("NTH_VALUE requires a positive index".into());}NthValue(n)
            }
            Count if self.take(Token::Star)=>CountStar,
            QuantileCont(..)|QuantileDisc(..)=>{
                args.push(Scalar::Column(self.name()?));self.expect(Token::Comma)?;
                let (n,d)=self.window_probability()?;
                if matches!(kind,QuantileCont(..)){QuantileCont(n,d)}else{QuantileDisc(n,d)}
            }
            Stat(s)=>{
                args.push(Scalar::Column(self.name()?));
                if s.arity()==2{self.expect(Token::Comma)?;args.push(Scalar::Column(self.name()?));}
                Stat(s)
            }
            k if k.has_value()=>{args.push(Scalar::Column(self.name()?));k}
            _=>kind,
        };
        let ignore_nulls=if self.eat("ignore"){self.word("nulls")?;true}
            else{if self.eat("respect"){self.word("nulls")?;}false};
        if ignore_nulls&&!matches!(kind,Lag(_)|Lead(_)|FirstValue|LastValue|NthValue(_)){
            return Err("IGNORE NULLS unsupported for this window function".into());
        }
        self.expect(Token::R)?;
        if distinct&&kind==CountStar{return Err("COUNT(DISTINCT *) is invalid".into());}
        let filtered=self.eat("filter");
        if filtered{
            if !kind.aggregate(){return Err("FILTER requires a window aggregate".into());}
            self.expect(Token::L)?;self.eat("where");
            args.push(self.scalar(0)?);self.expect(Token::R)?;
        }
        self.word("over")?;
        let (parent,mut spec,keys,copying)=if self.take(Token::L){
            let (parent,spec,keys)=self.window_definition()?;
            (parent,spec,keys,true)
        }else{
            (Some(self.ident()?),WindowSpec{kind,partitions:0,descending:0,nulls_first:0,frame:None,
                ignore_nulls,exclude:FrameExclude::None,named:false,distinct,filtered,offset_arg,default_arg},
                Vec::new(),false)
        };
        spec.kind=kind;spec.ignore_nulls=ignore_nulls;spec.distinct=distinct;spec.filtered=filtered;
        spec.offset_arg=offset_arg;spec.default_arg=default_arg;
        args.extend(keys);
        if let Some(name)=parent{
            // Parser-local markers are stripped before the AST is
            // returned. Direct reference and copying have distinct
            // frame semantics in DuckDB.
            spec.named=true;args.push(Scalar::TextLiteral(name));args.push(Scalar::Boolean(copying));
        }else{Self::validate_window(spec)?;}
        Ok(Some(Item::Expression(Scalar::BinaryCall(crate::blob::Function::Window(spec),args))))
    }
    fn window_definition(&mut self)->Result<(Option<String>,WindowSpec,Vec<Scalar>),String>{
        let parent=if matches!(self.peek(),Some(Token::QuotedIdent(_))) || matches!(self.peek(),Some(Token::Word(w)) if !matches!(w.as_str(),"partition"|"order"|"rows"|"range"|"groups"|"exclude")){
            Some(self.ident()?)
        }else{None};
        let mut args=Vec::new();
        let mut partitions=0u8;let mut descending=0u32;let mut nulls_first=0u32;
        if self.eat("partition"){
            self.word("by")?;
            loop{
                if partitions>=32{return Err("window partition key limit".into());}
                args.push(Scalar::Column(self.name()?));partitions+=1;
                if !self.take(Token::Comma){break;}
            }
        }
        if self.eat("order"){
            self.word("by")?;let mut n=0u32;
            loop{
                if n>=32{return Err("window ordering key limit".into());}
                args.push(Scalar::Column(self.name()?));
                if self.eat("desc"){descending|=1u32<<n;}else{self.eat("asc");}
                if self.eat("nulls"){
                    if self.eat("first"){nulls_first|=1u32<<n;}else{self.word("last")?;}
                }
                n+=1;if !self.take(Token::Comma){break;}
            }
        }
        let unit=if self.eat("rows"){Some(FrameUnit::Rows)}
            else if self.eat("groups"){Some(FrameUnit::Groups)}
            else if self.eat("range"){Some(FrameUnit::Range)}else{None};
        let frame=if let Some(unit)=unit{
            let between=self.eat("between");
            let start=self.window_bound(unit)?;
            let end=if between{self.word("and")?;self.window_bound(unit)?}else{FrameBound::Current};
            use FrameBound::*;
            if start==UnboundedFollowing||end==UnboundedPreceding||start.coordinate()>end.coordinate(){
                return Err("invalid window frame bounds".into());
            }
            let interval=[start,end].iter().any(|b|b.interval_offset().is_some());
            if interval&&[start,end].iter().any(|b|b.offset().is_some()){
                return Err("cannot mix numeric and INTERVAL RANGE offsets".into());
            }
            Some(WindowFrame{unit,start,end})
        }else{None};
        let exclude=if self.eat("exclude"){
            if frame.is_none(){return Err("EXCLUDE requires an explicit frame".into());}
            if self.eat("current"){self.word("row")?;FrameExclude::Current}
            else if self.eat("group"){FrameExclude::Group}
            else if self.eat("ties"){FrameExclude::Ties}
            else{self.word("no")?;self.word("others")?;FrameExclude::None}
        }else{FrameExclude::None};
        self.expect(Token::R)?;
        let spec=WindowSpec{kind:WindowKind::RowNumber,partitions,descending,nulls_first,frame,ignore_nulls:false,exclude,named:false,distinct:false,filtered:false,offset_arg:false,default_arg:false};
        if parent.is_none(){Self::validate_window_layout(spec,args.len())?;}
        Ok((parent,spec,args))
    }
    fn validate_window_layout(spec:WindowSpec,keys:usize)->Result<(),String>{
        let order=keys.checked_sub(usize::from(spec.partitions)).ok_or("invalid window layout")?;
        if order>32{return Err("window ordering key limit".into());}
        if let Some(f)=spec.frame{
            if f.unit==FrameUnit::Range&&[f.start,f.end].iter().any(|b|b.is_offset())&&order!=1{
                return Err("RANGE offset requires exactly one ORDER BY column".into());
            }
            if f.unit==FrameUnit::Groups&&order==0{return Err("GROUPS requires ORDER BY".into());}
        }
        Ok(())
    }
    fn inherit_window(name:&str,base:&(WindowSpec,Vec<Scalar>),mut child:WindowSpec,
        local:Vec<Scalar>,copying:bool)->Result<(WindowSpec,Vec<Scalar>),String>{
        let (parent,keys)=base;
        if copying&&parent.frame.is_some(){return Err(format!("cannot copy frame clause of window {name}"));}
        let pp=usize::from(parent.partitions);let cp=usize::from(child.partitions);
        let inherited_order=keys.len().checked_sub(pp).ok_or("invalid inherited window")?;
        let local_order=local.len().checked_sub(cp).ok_or("invalid local window")?;
        if pp!=0&&cp!=0{return Err(format!("cannot override PARTITION BY clause of window {name}"));}
        if inherited_order!=0&&local_order!=0{return Err(format!("cannot override ORDER BY clause of window {name}"));}
        let mut merged=Vec::with_capacity(keys.len()+local.len());
        if cp!=0{merged.extend_from_slice(&local[..cp]);}else{merged.extend_from_slice(&keys[..pp]);child.partitions=parent.partitions;}
        if local_order!=0{merged.extend_from_slice(&local[cp..]);}else{
            merged.extend_from_slice(&keys[pp..]);child.descending=parent.descending;child.nulls_first=parent.nulls_first;
        }
        if !copying{child.frame=parent.frame;child.exclude=parent.exclude;}
        child.named=false;
        Self::validate_window_layout(child,merged.len())?;
        Ok((child,merged))
    }
    fn validate_window(spec:WindowSpec)->Result<(),String>{
        if spec.frame.is_some()&&matches!(spec.kind,WindowKind::Lag(_)|WindowKind::Lead(_)){
            return Err("explicit frames for LAG/LEAD not yet supported".into());
        }
        if spec.exclude!=FrameExclude::None&&!spec.kind.framed(){
            return Err("EXCLUDE requires a frame-sensitive window function".into());
        }
        Ok(())
    }

    fn item(&mut self)->Result<Item,String>{
        if let Some(window)=self.window_item()?{return Ok(window);}
        if self.take(Token::Star){return Ok(Item::Star);}
        if let Some(spec)=self.regex_function()?{return Ok(Item::Regex(spec));}
        if let Some(spec)=self.text_transform()?{return Ok(Item::TextTransform(spec));}
        // Keep the dictionary fast path for standalone column/literal
        // predicates. Other arguments and composed expressions use Scalar.
        let pattern_start=self.at;
        if let Ok(Some(spec))=self.pattern_function(){
            if matches!(self.peek(),None|Some(Token::Comma|Token::R|Token::Semi))||
                matches!(self.peek(),Some(Token::Word(w)) if matches!(w.as_str(),"as"|"from"|"where"|"group"|"having"|"qualify"|"order"|"limit"|"offset"|"union"|"intersect"|"except")){
                return Ok(Item::Pattern(spec));
            }
        }
        self.at=pattern_start;
        // Simple named-column pattern projections use the same binder
        // as WHERE. Leave every other scalar expression untouched.
        let saved=self.at;
        if matches!(self.peek(),Some(Token::Word(_)|Token::QuotedIdent(_))){
            if let Ok(name)=self.name(){
                if let Ok(Some(spec))=self.pattern_after(name){
                    // Preserve the dictionary fast path for a standalone
                    // literal pattern; otherwise use the scalar grammar.
                    if !matches!(self.peek(),Some(Token::Word(w)) if w=="and"||w=="or"||w=="is"){
                        return Ok(Item::Pattern(spec));
                    }
                }
            }
        }
        self.at=saved;
        if matches!(self.peek(),Some(Token::Word(w)) if !matches!(w.as_str(),"cast"|"try_cast"|"not"|"exists"|"extract"|"position"|"add"|"subtract"|"multiply"|"date_part"|"datepart"|"date_trunc"|"datetrunc"|"date_diff"|"datediff"|"date_sub"|"datesub") && crate::temporal::Part::named_function(w).is_none() && crate::temporal::CalendarCall::parse(w).is_none() && crate::blob::Function::parse(w).is_none() && crate::list::Function::parse(w).is_none()) &&
            self.tokens.get(self.at+1)==Some(&Token::L){
            let word=self.ident()?;self.expect(Token::L)?;
            if let Some(stat)=crate::statistics::Statistic::parse(&word){
                let mut args=vec![Scalar::Column(self.name()?)];
                if stat.arity()==2{self.expect(Token::Comma)?;args.push(Scalar::Column(self.name()?));}
                self.expect(Token::R)?;
                return Ok(Item::Expression(Scalar::ListCall(crate::list::Function::Statistical(stat),args)));
            }
            let agg=match word.as_str(){"count"=>Agg::Count,"sum"=>Agg::Sum,
                "min"=>Agg::Min,"max"=>Agg::Max,"avg"=>Agg::Avg,_=>return Err("unsupported aggregate or function".into())};
            if self.eat("distinct"){
                let e=self.scalar(0)?;self.expect(Token::R)?;
                return Ok(match e{
                    Scalar::Column(n)=>Item::Aggregate(agg,Some(n)),
                    e=>Item::AggregateExpression(agg,e),
                });
            }
            if self.take(Token::Star){
                if agg!=Agg::Count{return Err("only COUNT accepts *".into());}
                self.expect(Token::R)?;return Ok(Item::Aggregate(agg,None));
            }
            let e=self.scalar(0)?;self.expect(Token::R)?;
            return Ok(match e{
                Scalar::Column(n)=>Item::Aggregate(agg,Some(n)),
                e=>Item::AggregateExpression(agg,e),
            });
        }
        Ok(match self.scalar(0)?{
            Scalar::Column(n)=>Item::Column(n),
            e=>Item::Expression(e),
        })
    }
    fn node(&mut self)->Result<(),String>{
        self.boolean_nodes+=1;
        if self.boolean_nodes>256{Err("Boolean expression too large".into())}else{Ok(())}
    }
    fn atom(&mut self,depth:usize)->Result<Condition,String>{
        if depth>64{return Err("Boolean nesting too deep".into());}
        self.node()?;
        if self.eat("not"){return Ok(Condition::Not(Box::new(self.atom(depth+1)?)));}
        if self.take(Token::L){let c=self.disjunction(depth+1)?;self.expect(Token::R)?;return Ok(c);}
        if self.eat("exists"){
            self.expect(Token::L)?;
            let Scalar::TextLiteral(source)=self.subquery_source()?else{return Err("invalid EXISTS source".into());};
            return Ok(Condition::SubqueryExists(source));
        }
        if let Some(spec)=self.regex_function()?{return Ok(Condition::Regex(spec));}
        if let Some(spec)=self.pattern_function()?{return Ok(Condition::Pattern(spec));}
        let n=if self.having_aggregates.is_some()&&matches!(self.peek(),Some(Token::Word(w)) if matches!(w.as_str(),"count"|"sum"|"min"|"max"|"avg"))&&self.tokens.get(self.at+1)==Some(&Token::L){
            let distinct=matches!(self.tokens.get(self.at+2),Some(Token::Word(w)) if w=="distinct");
            let item=self.item()?;
            if !matches!(&item,Item::Aggregate(..)|Item::AggregateExpression(..)){return Err("HAVING requires aggregate reference".into());}
            let aggregates=self.having_aggregates.as_mut().expect("HAVING scope");
            if aggregates.len()>=32{return Err("HAVING aggregate limit".into());}
            let name=format!("\0.having_{}",aggregates.len());
            aggregates.push((name.clone(),item,distinct));
            Name{qualifier:None,column:name}
        }else{self.name()?};
        if let Some(spec)=self.pattern_after(n.clone())?{return Ok(Condition::Pattern(spec));}
        if self.eat("is"){
            let not=self.eat("not");
            if self.eat("distinct"){
                self.word("from")?;
                // Lower to a two-valued expression using existing
                // exact literal comparison and null-mask operators.
                // For a non-NULL RHS: NOT NULL AND equality.
                let eq=self.comparison_literal(n.clone(),Compare::Eq)?;
                let same=if matches!(&eq,Condition::Compare(_,_,None)){
                    Condition::IsNull(n)
                }else{
                    self.node()?;self.node()?;self.node()?;
                    Condition::And(Box::new(Condition::Not(Box::new(Condition::IsNull(n)))),Box::new(eq))
                };
                return Ok(if not{same}else{self.node()?;Condition::Not(Box::new(same))});
            }
            self.word("null")?;
            let c=Condition::IsNull(n);
            return Ok(if not{Condition::Not(Box::new(c))}else{c});
        }
        // Lower literal range and tuple membership to the existing exact
        // three-valued comparison DAG, before binding physical coordinates.
        // NOT must wrap the entire predicate; NULL is never a match.
        let saved=self.at;let negated=self.eat("not");
        let range=if self.eat("between"){
            let lower=self.comparison_literal(n.clone(),Compare::Ge)?;
            self.word("and")?;
            let upper=self.comparison_literal(n.clone(),Compare::Le)?;
            self.node()?;self.node()?;
            Some(Condition::And(Box::new(lower),Box::new(upper)))
        }else if self.eat("in"){
            self.expect(Token::L)?;
            if self.subquery_start(){
                let Scalar::TextLiteral(source)=self.subquery_source()?else{return Err("invalid IN source".into());};
                return Ok(Condition::SubqueryCompare(n,if negated{Compare::Ne}else{Compare::Eq},negated,source));
            }
            let mut terms=vec![self.comparison_literal(n.clone(),Compare::Eq)?];
            while self.take(Token::Comma){
                // Charge both the additional leaf and its OR node.
                self.node()?;self.node()?;
                terms.push(self.comparison_literal(n.clone(),Compare::Eq)?);
            }
            self.expect(Token::R)?;
            Some(Self::membership_tree(terms))
        }else{None};
        if let Some(c)=range{
            return if negated{self.node()?;Ok(Condition::Not(Box::new(c)))}else{Ok(c)};
        }
        self.at=saved;
        if !matches!(self.peek(),Some(Token::Op(_))){return Ok(Condition::Truth(n));}
        let Some(Token::Op(op))=self.next()else{unreachable!()};
        let all=self.eat("all");
        if all||self.eat("any")||self.eat("some"){
            self.expect(Token::L)?;
            let Scalar::TextLiteral(source)=self.subquery_source()?else{return Err("invalid quantified source".into());};
            return Ok(Condition::SubqueryCompare(n,op,all,source));
        }
        // Qualified RHS columns permit an explicit correlation edge.
        // Ordinary literals, including NULL/TRUE/FALSE, keep their
        // original grammar. General column predicates still require
        // a dedicated binder and are not lowered as literals.
        if matches!(self.peek(),Some(Token::Word(_)|Token::QuotedIdent(_)))&&self.tokens.get(self.at+1)==Some(&Token::Dot){
            return Ok(Condition::ColumnCompare(n,op,self.name()?));
        }
        self.comparison_literal(n,op)
    }
    fn comparison_literal(&mut self,n:Name,op:Compare)->Result<Condition,String>{
        if self.peek()==Some(&Token::LB){return Ok(Condition::TextCompare(n,op,self.sequence_literal()?.0));}
        if matches!(self.peek(),Some(Token::Text(_))){
            return Ok(Condition::TextCompare(n,op,self.text_literal()?));
        }
        if let Some(v)=self.real_literal(){return Ok(Condition::RealCompare(n,op,v));}
        Ok(Condition::Compare(n,op,self.literal()?))
    }
    // A balanced OR tree avoids linear recursion depth for long tuples.
    // The parser charges all leaves/internal nodes before constructing it.
    fn membership_tree(mut terms:Vec<Condition>)->Condition{
        if terms.len()==1{return terms.pop().expect("nonempty IN tuple");}
        let right=terms.split_off(terms.len()/2);
        Condition::Or(Box::new(Self::membership_tree(terms)),Box::new(Self::membership_tree(right)))
    }
    fn conjunction(&mut self,depth:usize)->Result<Condition,String>{
        let mut c=self.atom(depth)?;
        while self.eat("and"){self.node()?;c=Condition::And(Box::new(c),Box::new(self.atom(depth)?));}
        Ok(c)
    }
    fn disjunction(&mut self,depth:usize)->Result<Condition,String>{
        let mut c=self.conjunction(depth)?;
        while self.eat("or"){self.node()?;c=Condition::Or(Box::new(c),Box::new(self.conjunction(depth)?));}
        Ok(c)
    }
    fn nonnegative(&mut self)->Result<usize,String>{
        self.take(Token::Plus);
        match self.next(){Some(Token::Int(n))=>usize::try_from(n).map_err(|_|"expected nonnegative integer".into()),_=>Err("expected nonnegative integer".into())}
    }
    // INTERSECT binds more tightly than UNION and EXCEPT. Each
    // level is left associative; a single final tail applies to the
    // whole compound, not the last operand.
    // WITH is a query-local prefix, not a catalog mutation.
    fn query(&mut self)->Result<Select,String>{
        if self.eat("with"){self.with_select()}
        else{let head=self.query_head()?;self.select_compound(head)}
    }
    fn query_head(&mut self)->Result<QueryHead,String>{
        if self.take(Token::L){Ok(QueryHead::Grouped)}
        else if self.eat("values"){Ok(QueryHead::Values)}
        else if self.eat("table"){Ok(QueryHead::Table)}
        else{self.word("select")?;Ok(QueryHead::Select)}
    }
    fn with_select(&mut self)->Result<Select,String>{
        if self.with_depth>=16{return Err("nested WITH depth limit".into());}
        self.with_depth+=1;
        let result=self.with_select_inner();
        self.with_depth-=1;
        result
    }
    fn with_select_inner(&mut self)->Result<Select,String>{
        let recursive=self.eat("recursive");
        let mut ctes=Vec::new();
        let mut names=std::collections::BTreeSet::new();
        loop{
            if ctes.len()>=32{return Err("CTE count limit".into());}
            let name=self.ident()?;
            if !names.insert(name.clone()){return Err("duplicate CTE name".into());}
            let columns=if self.take(Token::L){
                let mut columns=vec![self.ident()?];
                while self.take(Token::Comma){
                    if columns.len()>=256{return Err("CTE column limit".into());}
                    columns.push(self.ident()?);
                }
                self.expect(Token::R)?;Some(columns)
            }else{None};
            let mut payload=Vec::new();
            let key=if self.eat("using"){
                if !recursive{return Err("USING KEY requires WITH RECURSIVE".into());}
                self.word("key")?;self.expect(Token::L)?;
                let mut key=Vec::new();
                loop{
                    let n=self.ident()?;
                    if self.take(Token::L){
                        let kind=match n.as_str(){
                            "min"=>Agg::Min,"max"=>Agg::Max,"sum"=>Agg::Sum,"count"=>Agg::Count,
                            _=>return Err("recursive payload aggregate currently supports MIN, MAX, SUM and COUNT".into()),
                        };
                        if payload.len()>=256{return Err("recursive payload width limit".into());}
                        let column=self.ident()?;self.expect(Token::R)?;
                        payload.push((column,kind));
                    }else{
                        if key.len()>=MAX_KEY_COLUMNS{return Err("recursive key width limit".into());}
                        key.push(n);
                    }
                    if !self.take(Token::Comma){break;}
                }
                self.expect(Token::R)?;
                if key.is_empty(){return Err("USING KEY requires a key column".into());}
                Some(key)
            }else{None};
            self.word("as")?;
            // NOT MATERIALIZED is a planning hint. The bounded engine
            // still shares a query-local relation when inlining is
            // unavailable; do not duplicate volatile expressions.
            if self.eat("not"){self.word("materialized")?;}else{self.eat("materialized");}
            self.expect(Token::L)?;
            let source=self.query()?;
            self.expect(Token::R)?;
            ctes.push(Cte{name,columns,source,recursive,key,payload});
            if !self.take(Token::Comma){break;}
        }
        let head=self.query_head()?;
        let mut query=self.select_compound(head)?;query.ctes=ctes;Ok(query)
    }
    fn select(&mut self)->Result<Select,String>{self.select_compound(QueryHead::Select)}
    fn select_compound(&mut self,head:QueryHead)->Result<Select,String>{
        let mut budget=32;
        let mut select=self.set_term(&mut budget,head)?;
        loop{
            let kind=if self.eat("union"){SetKind::Union}
                else if self.eat("except"){SetKind::Except}else{break;};
            budget=budget.checked_sub(1).ok_or("set operation limit")?;
            let all=self.eat("all");if !all{self.eat("distinct");}
            let by_name=if kind==SetKind::Union&&self.eat("by"){self.word("name")?;true}else{false};
            let head=self.query_head()?;
            select.set_ops.push((SetOp{kind,all,by_name},self.set_term(&mut budget,head)?));
        }
        let (order,limit,offset)=self.select_tail()?;
        select.order=order;select.limit=limit;select.offset=offset;
        Ok(select)
    }
    fn set_term(&mut self,budget:&mut usize,head:QueryHead)->Result<Select,String>{
        let mut select=self.query_core(head)?;
        while self.eat("intersect"){
            *budget=budget.checked_sub(1).ok_or("set operation limit")?;
            let all=self.eat("all");if !all{self.eat("distinct");}
            let head=self.query_head()?;
            let rhs=self.query_core(head)?;
            select.set_ops.push((SetOp{kind:SetKind::Intersect,all,by_name:false},rhs));
        }
        Ok(select)
    }
    fn query_core(&mut self,head:QueryHead)->Result<Select,String>{
        match head{
            QueryHead::Select=>self.select_core(),
            QueryHead::Values=>self.values_core(),
            QueryHead::Table|QueryHead::Grouped=>{
                // Parentheses define a separate query scope, including
                // its ORDER/LIMIT/OFFSET and WITH definitions. Keep it
                // as one operand rather than flattening its bag.
                let relation=if matches!(head,QueryHead::Grouped){
                    let mut i=self.at;
                    while self.tokens.get(i)==Some(&Token::L){i+=1;}
                    if !matches!(self.tokens.get(i),Some(Token::Word(w)) if matches!(w.as_str(),"select"|"values"|"table"|"with")){
                        return Err("expected query inside set operand parentheses".into());
                    }
                    let Scalar::TextLiteral(query)=self.capture_query_tokens()?else{return Err("invalid grouped query".into());};
                    Relation{table:"\0.derived".into(),alias:"\0.set_operand".into(),json_source:None,
                        series_source:None,unnest_source:None,ppr_source:None,
                        derived:Some(DerivedSource{query,columns:None,lateral:false})}
                }else{self.relation()?};
                Ok(Select{main_tables:Vec::new(),ctes:Vec::new(),set_ops:Vec::new(),distinct:None,distinct_args:vec![false],
                    items:vec![Item::Star],relations:vec![relation],equalities:Vec::new(),range_comparisons:Vec::new(),
                    join_expressions:Vec::new(),join_predicates:Vec::new(),asof:false,positional:false,
                    using_join:None,using_columns:Vec::new(),joins:Vec::new(),filter:None,groups:Vec::new(),
                    grouping_sets:None,having:None,qualify:None,aliases:vec![None],
                    order:Vec::new(),limit:None,offset:0})
            }
        }
    }
    // VALUES is a bag of scalar rows. Reuse scalar projection and
    // positional UNION ALL type alignment. A multirow right operand
    // remains nested, so EXCEPT/INTERSECT see the whole input bag.
    fn values_core(&mut self)->Result<Select,String>{
        fn unit(items:Vec<Item>)->Select{
            let width=items.len();
            Select{main_tables:Vec::new(),ctes:Vec::new(),set_ops:Vec::new(),distinct:None,distinct_args:vec![false;width],
                items,relations:vec![Relation{table:"range".into(),alias:"\0.scalar_unit".into(),json_source:None,
                    series_source:Some(SeriesSource{args:vec![Some(1)],input_columns:vec![None],
                        temporal:None,inclusive:false,ordinality:false,columns:Some(vec!["_scalar_unit".into()])}),
                    unnest_source:None,ppr_source:None,derived:None}],
                equalities:Vec::new(),range_comparisons:Vec::new(),join_expressions:Vec::new(),
                join_predicates:Vec::new(),asof:false,positional:false,using_join:None,using_columns:Vec::new(),
                joins:Vec::new(),filter:None,groups:Vec::new(),grouping_sets:None,having:None,qualify:None,
                aliases:(0..width).map(|i|Some(format!("col{i}"))).collect(),
                order:Vec::new(),limit:None,offset:0}
        }
        let mut first:Option<Select>=None;
        let outside_nodes=self.scalar_nodes;
        loop{
            // Each row has its own expression budget. The statement
            // also has a separately metered total VALUES node budget.
            self.scalar_nodes=0;
            self.expect(Token::L)?;
            let mut items=Vec::new();
            loop{
                if items.len()>=256{return Err("VALUES column limit".into());}
                items.push(Item::Expression(self.scalar(0)?));
                if !self.take(Token::Comma){break;}
            }
            self.expect(Token::R)?;
            self.values_nodes=self.values_nodes.checked_add(self.scalar_nodes).ok_or("VALUES expression count overflow")?;
            if self.values_nodes>65_536{return Err("VALUES statement expression limit".into());}
            self.scalar_nodes=outside_nodes;
            let row=unit(items);
            if let Some(q)=&mut first{
                if q.items.len()!=row.items.len(){return Err("VALUES row width mismatch".into());}
                if q.set_ops.len()>=1023{return Err("VALUES row limit".into());}
                q.set_ops.push((SetOp{kind:SetKind::Union,all:true,by_name:false},row));
            }else{first=Some(row);}
            if !self.take(Token::Comma){break;}
        }
        Ok(first.expect("at least one VALUES row"))
    }
    fn select_core(&mut self)->Result<Select,String>{
        let distinct=if self.eat("distinct"){
            let mut columns=Vec::new();
            if self.eat("on"){
                self.expect(Token::L)?;
                columns.push(self.name()?);
                while self.take(Token::Comma){
                    if columns.len()>=256{return Err("DISTINCT ON column limit".into());}
                    columns.push(self.name()?);
                }
                self.expect(Token::R)?;
            }
            Some(columns)
        }else{self.eat("all");None};
        let mut items=Vec::new();let mut aliases=Vec::new();let mut distinct_args=Vec::new();
        loop{
            // The aggregate grammar admits DISTINCT only directly
            // after a recognized aggregate's opening parenthesis.
            let distinct_arg=matches!(self.peek(),Some(Token::Word(w)) if matches!(w.as_str(),"count"|"sum"|"min"|"max"|"avg"))
                &&self.tokens.get(self.at+1)==Some(&Token::L)
                &&matches!(self.tokens.get(self.at+2),Some(Token::Word(w)) if w=="distinct");
            let item=self.item()?;
            let alias=if self.eat("as"){
                if matches!(&item,Item::Star){return Err("cannot alias star".into());}
                Some(self.ident()?)
            }else{None};
            let window=matches!(&item,Item::Expression(Scalar::BinaryCall(crate::blob::Function::Window(_),_)));
            items.push(item);aliases.push(alias);distinct_args.push(distinct_arg&&!window);
            if !self.take(Token::Comma){break;}
        }
        let first=if self.eat("from"){self.relation()?}
        else if items.iter().any(|i|matches!(i,Item::Expression(Scalar::ListCall(crate::list::Function::Unnest,_)))){
            Relation{table:"\0.unnest_unit".into(),alias:"\0.unnest_unit".into(),json_source:None,series_source:None,unnest_source:None,ppr_source:None,derived:None}
        }else{
            // A SELECT of scalar expressions has one implicit row.
            // Reuse the native series source, with an internal alias
            // and column that cannot be named by the SQL lexer.
            if items.iter().any(|i|matches!(i,Item::Star|Item::Aggregate(..)|Item::AggregateExpression(..))||
                matches!(i,Item::Column(n) if n.qualifier.is_none())){
                return Err("FROM required for column or aggregate projection".into());
            }
            Relation{table:"range".into(),alias:"\0.scalar_unit".into(),json_source:None,
                series_source:Some(SeriesSource{args:vec![Some(1)],input_columns:vec![None],
                    temporal:None,inclusive:false,ordinality:false,columns:Some(vec!["_scalar_unit".into()])}),
                unnest_source:None,ppr_source:None,derived:None}
        };
        let mut relations=vec![first];let mut equalities=Vec::new();let mut range_comparisons=Vec::new();let mut joins=Vec::new();
        let mut join_expressions=Vec::new();let mut join_predicates=Vec::new();let mut asof=false;let mut positional=false;let mut using_join=None;
        loop{
            let comma=self.take(Token::Comma);
            let cross=if !comma&&self.eat("cross"){self.word("join")?;true}else{false};
            if comma||cross{
                let lateral=self.eat("lateral");
                let mut relation=self.relation()?;
                if lateral&&relation.derived.is_some(){
                    relation.derived.as_mut().expect("derived input").lateral=true;
                    relations.push(relation);joins.push(JoinType::Inner);
                    if relations.len()>16{return Err("derived LATERAL chain input limit".into());}
                    continue;
                }
                let expansion=relation.json_source.is_some()||relation.unnest_source.is_some()||relation.series_source.is_some();
                if lateral||expansion{
                    if relations.len()!=1||!expansion{return Err("lateral expansion requires one preceding table and a supported table function".into());}
                    relations.push(relation);joins.push(JoinType::Inner);break;
                }
                relations.push(relation);joins.push(JoinType::Inner);
                if relations.len()>16{return Err("too many relations".into());}
                continue;
            }
            if self.eat("positional"){
                if !joins.is_empty(){return Err("POSITIONAL currently requires exactly two inputs".into());}
                self.word("join")?;relations.push(self.relation()?);
                joins.push(JoinType::Full);positional=true;continue;
            }
            let natural=self.eat("natural");
            let this_asof=self.eat("asof");
            if natural&&this_asof{return Err("NATURAL ASOF is not supported".into());}
            let explicit=if self.eat("inner"){Some(JoinType::Inner)}
                else if self.eat("left"){Some(JoinType::Left)}
                else if self.eat("right"){Some(JoinType::Right)}
                else if self.eat("full"){Some(JoinType::Full)}
                else if self.eat("semi"){Some(JoinType::Semi)}
                else if self.eat("anti"){Some(JoinType::Anti)}
                else{None};
            if explicit.is_some_and(JoinType::outer){self.eat("outer");}
            if !self.eat("join"){if explicit.is_some()||this_asof||natural{return Err("expected JOIN".into());}break;}
            if this_asof{
                if !joins.is_empty(){
                    return Err("ASOF currently supports two inputs".into());
                }
                asof=true;
            }
            joins.push(explicit.unwrap_or(JoinType::Inner));
            let lateral=self.eat("lateral");
            relations.push(self.relation()?);
            if relations.len()>16{return Err("too many relations".into());}
            if natural||self.eat("using"){
                if lateral{return Err("LATERAL USING/NATURAL is not supported".into());}
                let stage=relations.len()-1;
                let keys=if natural{Vec::new()}else{
                    self.expect(Token::L)?;
                    let mut keys=vec![self.ident()?];
                    while self.take(Token::Comma){
                        if keys.len()>=64{return Err("USING key limit".into());}
                        let k=self.ident()?;
                        if keys.contains(&k){return Err("duplicate USING column".into());}
                        keys.push(k);
                    }
                    self.expect(Token::R)?;keys
                };
                using_join.get_or_insert_with(Vec::new).push((stage,keys));
                continue;
            }
            self.word("on")?;
            if lateral{
                if !this_asof&&matches!(joins.last(),Some(JoinType::Inner|JoinType::Left))&&relations.last().is_some_and(|r|r.derived.is_some()){
                    relations.last_mut().expect("right input").derived.as_mut().expect("derived input").lateral=true;
                    // The ordinary ON parser below binds the right
                    // output, not the inner SELECT's private columns.
                }else{
                    if relations.len()!=2||(relations[1].json_source.is_none()&&relations[1].unnest_source.is_none()&&relations[1].series_source.is_none())||!matches!(joins[0],JoinType::Inner|JoinType::Left){
                        return Err("unsupported LATERAL join shape".into());
                    }
                    self.word("true")?;break;
                }
            }
            let stage=relations.len()-1;
            // Parse the full Boolean expression, but extract only
            // top-level conjuncts; never push a leaf through OR or NOT.
            let predicate=self.scalar(0)?;
            let mut pending=vec![predicate];
            while let Some(p)=pending.pop(){
                match p{
                    Scalar::Logic(true,a,b)=>{pending.push(*b);pending.push(*a);}
                    Scalar::ListCall(crate::list::Function::Comparison(op),args) if args.len()==2=>{
                        let mut args=args.into_iter();let a=args.next().unwrap();let b=args.next().unwrap();
                        let la=join_operand_alias(&a);let ra=join_operand_alias(&b);
                        if let (Ok(la),Ok(ra))=(la,ra){
                            // A qualified reference outside the local FROM
                            // scope may be an enclosing LATERAL parameter.
                            // Keep it in its original stage predicate; the
                            // ordinary binder still rejects unknown aliases.
                            let local=[la,ra].into_iter().flatten().all(|alias|relations.iter().any(|r|r.alias==alias));
                            let separable=local&&match (la,ra){
                                (Some(l),Some(r))=>l!=r&&(relations[stage].alias==l||relations[stage].alias==r),
                                _=>true,
                            };
                            if separable{
                                if let (Scalar::Column(a),Scalar::Column(b))=(&a,&b){
                                    if op==Compare::Eq{equalities.push((a.clone(),b.clone()));}
                                    else{range_comparisons.push((a.clone(),op,b.clone()));}
                                }else{
                                    if join_expressions.len()>=32{return Err("computed JOIN condition limit".into());}
                                    join_expressions.push((stage,a,op,b));
                                }
                                continue;
                            }
                        }
                        join_predicates.push((stage,Scalar::ListCall(crate::list::Function::Comparison(op),vec![a,b])));
                    }
                    Scalar::Boolean(true) if joins.last()==Some(&JoinType::Inner)||
                        relations[stage].derived.as_ref().is_some_and(|d|d.lateral)=>{},
                    Scalar::Boolean(v)=>join_expressions.push((stage,Scalar::Boolean(true),Compare::Eq,Scalar::Boolean(v))),
                    Scalar::Literal(None)=>join_expressions.push((stage,Scalar::Boolean(true),Compare::Eq,Scalar::Boolean(false))),
                    p=>join_predicates.push((stage,p)),
                }
                if join_predicates.len()>32||join_expressions.len()>32{return Err("JOIN condition limit".into());}
            }
        }
        if relations.len()>2&&relations.iter().any(|r|r.derived.as_ref().is_some_and(|d|d.lateral))&&
            (relations.len()>16||asof||positional||using_join.is_some()||
             relations.iter().any(|r|r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some())){
            return Err("derived LATERAL chains require up to sixteen ordinary or derived inputs with ON or CROSS".into());
        }
        if relations.len()>2&&joins.iter().any(|j|*j!=JoinType::Inner){
            if relations.len()>16||asof||positional||
                relations.iter().any(|r|r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some()){
                return Err("non-INNER JOIN chains require up to sixteen ordinary or derived inputs with separable ON comparisons".into());
            }
        }
        if positional&&(relations.len()!=2||relations.iter().any(|r|r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some())){
            return Err("POSITIONAL requires two ordinary or derived inputs".into());
        }
        if using_join.is_some()&&(relations.len()>16||positional||(asof&&relations.len()!=2)||relations.iter().any(|r|r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some())){
            return Err("USING/NATURAL requires two to sixteen ordinary or derived inputs".into());
        }
        if asof&&(relations.len()!=2||relations.iter().any(|r|r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some())){
            return Err("ASOF requires two ordinary or derived inputs".into());
        }
        if !join_predicates.is_empty()&&(relations.len()>16||relations.iter().any(|r|r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some())){
            return Err("general Boolean JOIN requires two to sixteen ordinary or derived inputs".into());
        }
        if (!range_comparisons.is_empty()||!join_expressions.is_empty())&&(relations.len()>16||relations.iter().any(|r|r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some())){
            return Err("comparison JOIN requires two to sixteen ordinary or derived inputs".into());
        }
        let filter=if self.eat("where"){Some(self.disjunction(0)?)}else{None};
        let mut groups=Vec::new();let mut grouping_sets=None;
        if self.eat("group"){
            self.word("by")?;
            if self.eat("all"){
                let mut expand=false;
                for item in &items{
                    match item{
                        Item::Column(n)=>{if !groups.contains(n){groups.push(n.clone());}},
                        Item::Aggregate(..)|Item::AggregateExpression(..)=>{},
                        Item::Expression(Scalar::ListCall(crate::list::Function::Statistical(_),_))=>{},
                        Item::Expression(Scalar::BinaryCall(crate::blob::Function::Window(_),_))=>
                            return Err("GROUP BY ALL does not accept a window grouping key".into()),
                        Item::Expression(_)|Item::Star=>expand=true,
                        _=>return Err("unsupported specialized GROUP BY ALL expression".into()),
                    }
                }
                if expand{
                    if relations.len()>1&&(asof||using_join.is_some()||
                        relations.iter().any(|r|r.derived.as_ref().is_some_and(|d|d.lateral)||
                            r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some())){
                        return Err("computed or star GROUP BY ALL currently requires ordinary ON, CROSS or POSITIONAL inputs".into());
                    }
                    groups.push(Name{qualifier:None,column:GROUP_ALL_EXPANSION.into()});
                }
            }else if self.eat("grouping"){
                self.word("sets")?;self.expect(Token::L)?;
                let mut sets=Vec::new();
                loop{
                    if sets.len()>=MAX_GROUPING_SETS{return Err("grouping set limit".into());}
                    let set=if self.take(Token::L){
                        let mut keys=Vec::new();
                        if !self.take(Token::R){
                            loop{keys.push(self.name()?);if keys.len()>64{return Err("group key limit".into());}if !self.take(Token::Comma){break;}}
                            self.expect(Token::R)?;
                        }
                        keys
                    }else{vec![self.name()?]};
                    for key in &set{if !groups.contains(key){groups.push(key.clone());}}
                    sets.push(set);
                    if !self.take(Token::Comma){break;}
                }
                self.expect(Token::R)?;grouping_sets=Some(sets);
            }else{
                let rollup=self.eat("rollup");let cube=!rollup&&self.eat("cube");
                if rollup||cube{
                    self.expect(Token::L)?;
                    if !self.take(Token::R){
                        loop{
                            if groups.len()>=64{return Err("group key limit".into());}
                            groups.push(self.name()?);if !self.take(Token::Comma){break;}
                        }
                        self.expect(Token::R)?;
                    }
                    if groups.iter().enumerate().any(|(i,k)|groups[..i].contains(k)){return Err("duplicate ROLLUP/CUBE key".into());}
                    let sets=if rollup{
                        if groups.len()+1>MAX_GROUPING_SETS{return Err("ROLLUP set limit".into());}
                        (0..=groups.len()).rev().map(|n|groups[..n].to_vec()).collect()
                    }else{
                        if groups.len()>6{return Err("CUBE set limit".into());}
                        (0..(1usize<<groups.len())).rev().map(|mask|groups.iter().enumerate()
                            .filter_map(|(i,k)|((mask>>i)&1!=0).then(||k.clone())).collect()).collect()
                    };
                    grouping_sets=Some(sets);
                }else{
                    groups.push(self.name()?);
                    while self.take(Token::Comma){groups.push(self.name()?);}
                }
            }
        }
        let having=if self.eat("having"){
            self.having_aggregates=Some(Vec::new());
            let predicate=self.disjunction(0)?;
            Some(HavingSpec{predicate,aggregates:self.having_aggregates.take().expect("HAVING scope")})
        }else{None};
        let mut windows=std::collections::BTreeMap::new();
        if self.eat("window"){
            loop{
                if windows.len()>=64{return Err("named window limit".into());}
                let name=self.ident()?;self.word("as")?;self.expect(Token::L)?;
                let (parent,spec,keys)=self.window_definition()?;
                let definition=if let Some(parent)=parent{
                    let base=windows.get(&parent).ok_or_else(||format!("window {parent} does not exist"))?;
                    Self::inherit_window(&parent,base,spec,keys,true)?
                }else{(spec,keys)};
                if windows.insert(name,definition).is_some(){return Err("duplicate window name".into());}
                if !self.take(Token::Comma){break;}
            }
        }
        for item in &mut items{
            if let Item::Expression(Scalar::BinaryCall(crate::blob::Function::Window(spec),args))=item{
                if spec.named{
                    let Some(Scalar::Boolean(copying))=args.pop()else{return Err("invalid window reference mode".into());};
                    let Some(Scalar::TextLiteral(name))=args.pop()else{return Err("invalid window reference".into());};
                    let base=windows.get(&name).ok_or_else(||format!("unknown window {name}"))?;
                    let payload=spec.kind.payload_count()+usize::from(spec.offset_arg)+usize::from(spec.default_arg)+usize::from(spec.filtered);
                    if args.len()<payload{return Err("invalid window argument layout".into());}
                    let local=args.split_off(payload);
                    let (resolved,keys)=Self::inherit_window(&name,base,*spec,local,copying)?;
                    Self::validate_window(resolved)?;*spec=resolved;
                    args.extend(keys);
                }
            }
        }
        let qualify=if self.eat("qualify"){Some(self.disjunction(0)?)}else{None};
        if qualify.is_some()&&!items.iter().any(|i|matches!(i,Item::Expression(Scalar::BinaryCall(crate::blob::Function::Window(_),_)))){
            return Err("QUALIFY requires a projected window function".into());
        }
        Ok(Select{main_tables:Vec::new(),ctes:Vec::new(),set_ops:Vec::new(),distinct,distinct_args,items,relations,equalities,range_comparisons,join_expressions,join_predicates,asof,positional,using_join,using_columns:Vec::new(),joins,filter,groups,grouping_sets,having,qualify,aliases,
            order:Vec::new(),limit:None,offset:0})
    }
    fn select_tail(&mut self)->Result<(Vec<Order>,Option<usize>,usize),String>{
        let mut order=Vec::new();
        if self.eat("order"){
            self.word("by")?;
            loop{
                let key=if self.eat("all"){OrderKey::All}
                else if matches!(self.peek(),Some(Token::Int(_))){
                    let pos=self.nonnegative()?;
                    if pos==0{return Err("ORDER BY position starts at 1".into());}
                    OrderKey::Position(pos-1)
                }else{OrderKey::Column(self.name()?)};
                let descending=self.eat("desc");
                if !descending{self.eat("asc");}
                let nulls_first=if self.eat("nulls"){
                    if self.eat("first"){true}else{self.word("last")?;false}
                }else{false};
                order.push(Order{key,descending,nulls_first});
                if !self.take(Token::Comma){break;}
            }
            if order.len()>1 && order.iter().any(|o|matches!(&o.key,OrderKey::All)){
                return Err("ORDER BY ALL must be used alone".into());
            }
        }
        let mut limit=None;let mut offset=0;let mut seen_limit=false;let mut seen_offset=false;
        loop{
            if !seen_limit && self.eat("limit"){
                seen_limit=true;
                if !self.eat("all"){limit=Some(self.nonnegative()?);}
            }else if !seen_offset && self.eat("offset"){
                seen_offset=true;offset=self.nonnegative()?;
                if !self.eat("rows"){self.eat("row");}
            }else{break;}
        }
        Ok((order,limit,offset))
    }
    fn statement(&mut self)->Result<Statement,String>{
        if self.eat("begin"){
            if !self.eat("transaction"){self.eat("work");}
            Ok(Statement::Begin)
        }else if self.eat("start"){
            self.word("transaction")?;Ok(Statement::Begin)
        }else if self.eat("commit"){
            if !self.eat("transaction"){self.eat("work");}Ok(Statement::Commit)
        }else if self.eat("rollback")||self.eat("abort"){
            if !self.eat("transaction"){self.eat("work");}Ok(Statement::Rollback)
        }else if self.eat("create"){
            if self.eat("type"){
                let name=self.base_object_name()?;
                self.word("as")?;
                let ty=self.logical_type()?;
                return Ok(Statement::CreateType(name,ty));
            }
            self.word("table")?;
            let conditional=if self.eat("if"){self.word("not")?;self.word("exists")?;true}else{false};
            let name=self.base_object_name()?;
            if self.eat("as"){
                let wrapped=self.take(Token::L);
                let source=self.query()?;
                if wrapped{self.expect(Token::R)?;}
                let stmt=Statement::CreateAs(name,source);
                return Ok(if conditional{Statement::ConditionalDdl(Box::new(stmt))}else{stmt});
            }
            self.expect(Token::L)?;
            let mut columns=Vec::new();let mut checks=Vec::new();let mut keys=Vec::new();let mut foreign=Vec::new();
            loop{
                if self.eat("foreign"){
                    if foreign.len()>=MAX_KEYS{return Err("foreign key count limit".into());}
                    self.word("key")?;
                    let columns=self.key_columns(false)?.columns;
                    self.word("references")?;
                    foreign.push(self.foreign_reference(columns)?);
                    if !self.take(Token::Comma){break;}
                    continue;
                }
                if self.eat("check"){
                    self.check_expression(&mut checks)?;
                    if !self.take(Token::Comma){break;}
                    continue;
                }
                if let Some(primary)=self.key_kind()?{
                    if keys.len()>=MAX_KEYS{return Err("key constraint limit".into());}
                    keys.push(self.key_columns(primary)?);
                    if !self.take(Token::Comma){break;}
                    continue;
                }
                let column=self.ident()?;let ty=self.logical_type()?;
                let mut default=None;let mut seen_default=false;
                let mut not_null=false;let mut seen_nullability=false;
                loop{
                    if self.eat("default"){
                        if seen_default{return Err("duplicate DEFAULT".into());}
                        seen_default=true;default=self.input()?;
                    }else if self.eat("references"){
                        if foreign.len()>=MAX_KEYS{return Err("foreign key count limit".into());}
                        foreign.push(self.foreign_reference(vec![column.clone()])?);
                    }else if self.eat("check"){
                        self.check_expression(&mut checks)?;
                    }else if let Some(primary)=self.key_kind()?{
                        if keys.len()>=MAX_KEYS{return Err("key constraint limit".into());}
                        keys.push(KeySpec{columns:vec![column.clone()],primary});
                    }else if self.eat("not"){
                        if seen_nullability{return Err("duplicate nullability".into());}
                        self.word("null")?;seen_nullability=true;not_null=true;
                    }else if self.eat("null"){
                        if seen_nullability{return Err("duplicate nullability".into());}
                        seen_nullability=true;
                    }else{break;}
                }
                columns.push((column,ty,default,not_null));
                if !self.take(Token::Comma){break;}
            }self.expect(Token::R)?;
            if columns.is_empty(){return Err("empty schema".into());}
            let stmt=Statement::Create(name,columns,checks,keys,foreign);
            Ok(if conditional{Statement::ConditionalDdl(Box::new(stmt))}else{stmt})
        }else if self.eat("insert"){
            let prefix=if self.eat("or"){
                if self.eat("ignore"){ConflictAction::Ignore(None)}
                else{self.word("replace")?;ConflictAction::Replace}
            }else{ConflictAction::Error};
            self.word("into")?;let name=self.base_object_name()?;
            let by_name=if self.eat("by"){
                if self.eat("name"){true}else{self.word("position")?;false}
            }else{false};
            // Parenthesized SELECT is not an explicit target list.
            let query_paren=self.peek()==Some(&Token::L)&&matches!(
                self.tokens.get(self.at+1),Some(Token::Word(w)) if w=="select"||w=="with"||w=="table");
            let columns=if !query_paren&&self.take(Token::L){
                let mut columns=vec![self.ident()?];
                while self.take(Token::Comma){
                    if columns.len()>=256{return Err("INSERT target column limit".into());}
                    columns.push(self.ident()?);
                }
                self.expect(Token::R)?;Some(columns)
            }else{None};
            if by_name&&columns.is_some(){return Err("BY NAME cannot use an explicit target list".into());}
            let wrapped=self.take(Token::L);
            if matches!(self.peek(),Some(Token::Word(w)) if w=="select"||w=="with"||w=="table"){
                let source=self.query()?;
                if wrapped{self.expect(Token::R)?;}
                let conflict=self.conflict_action(prefix)?;
                return Ok(Statement::InsertSelect(name,columns,by_name,source,conflict));
            }
            if wrapped||by_name{return Err("expected SELECT for query INSERT".into());}
            if self.eat("default"){
                if columns.is_some(){return Err("DEFAULT VALUES requires no target list".into());}
                self.word("values")?;
                let conflict=self.conflict_action(prefix)?;
                return Ok(Statement::Insert(name,Some(Vec::new()),vec![Vec::new()],conflict));
            }
            self.word("values")?;
            let mut rows=Vec::new();
            loop{
                self.expect(Token::L)?;let mut row=vec![self.insert_input()?];
                while self.take(Token::Comma){row.push(self.insert_input()?);}
                self.expect(Token::R)?;rows.push(row);
                if !self.take(Token::Comma){break;}
            }let conflict=self.conflict_action(prefix)?;
            Ok(Statement::Insert(name,columns,rows,conflict))
        }else if self.eat("update"){
            let name=self.base_object_name()?;self.word("set")?;
            let mut assignments=Vec::new();
            loop {
                let col=self.ident()?;self.expect(Token::Op(Compare::Eq))?;
                assignments.push((col,self.input()?));
                if !self.take(Token::Comma){break;}
            }
            let filter=if self.eat("where"){Some(self.disjunction(0)?)}else{None};
            Ok(Statement::Update(name,assignments,filter))
        }else if self.eat("truncate"){
            self.eat("table");
            let name=self.base_object_name()?;
            if !matches!(self.peek(),None|Some(Token::Semi)){
                return Err("unsupported TRUNCATE syntax".into());
            }
            // DuckDB TRUNCATE is an unfiltered DELETE, including transaction semantics.
            Ok(Statement::Delete(name,None))
        }else if self.eat("delete"){
            self.word("from")?;let name=self.base_object_name()?;
            let filter=if self.eat("where"){Some(self.disjunction(0)?)}else{None};
            Ok(Statement::Delete(name,filter))
        }else if self.eat("alter"){
            self.word("table")?;let table=self.base_object_name()?;
            let action=if self.eat("add"){
                if let Some(primary)=self.key_kind()?{AlterAction::AddKey(self.key_columns(primary)?)}
                else{
                    self.eat("column");let name=self.ident()?;let ty=self.logical_type()?;
                    let default=if self.eat("default"){self.input()?}else{None};
                    AlterAction::Add(name,ty,default)
                }
            }else if self.eat("alter"){
                self.eat("column");let name=self.ident()?;
                if self.eat("drop"){
                    if self.eat("not"){self.word("null")?;AlterAction::SetNotNull(name,false)}
                    else{self.word("default")?;AlterAction::SetDefault(name,None)}
                }else if self.eat("set"){
                    if self.eat("default"){AlterAction::SetDefault(name,self.input()?)}
                    else if self.eat("not"){self.word("null")?;AlterAction::SetNotNull(name,true)}
                    else{self.eat("data");self.word("type")?;AlterAction::Type(name,self.logical_type()?)}
                }else{
                    self.word("type")?;AlterAction::Type(name,self.logical_type()?)
                }
            }else if self.eat("drop"){
                self.eat("column");AlterAction::Drop(self.ident()?)
            }else if self.eat("rename"){
                if self.eat("to"){AlterAction::RenameTable(self.ident()?)}
                else{
                    self.eat("column");let from=self.ident()?;
                    self.word("to")?;AlterAction::RenameColumn(from,self.ident()?)
                }
            }else{return Err("unsupported ALTER TABLE action".into());};
            Ok(Statement::Alter(table,action))
        }else if self.eat("drop"){
            if self.eat("type"){
                let conditional=if self.eat("if"){self.word("exists")?;true}else{false};
                let stmt=Statement::DropType(self.base_object_name()?);
                return Ok(if conditional{Statement::ConditionalDdl(Box::new(stmt))}else{stmt});
            }
            self.word("table")?;
            let conditional=if self.eat("if"){self.word("exists")?;true}else{false};
            let stmt=Statement::Drop(self.base_object_name()?);
            Ok(if conditional{Statement::ConditionalDdl(Box::new(stmt))}else{stmt})
        }else if self.eat("select"){Ok(Statement::Select(self.select()?))}
        else if self.eat("values"){Ok(Statement::Select(self.select_compound(QueryHead::Values)?))}
        else if self.eat("table"){Ok(Statement::Select(self.select_compound(QueryHead::Table)?))}
        else if self.take(Token::L){Ok(Statement::Select(self.select_compound(QueryHead::Grouped)?))}
        else if self.eat("with"){Ok(Statement::Select(self.with_select()?))}
        else{Err("unsupported SQL statement".into())}
    }
}
pub(crate) fn parse(sql:&str)->Result<Statement,String>{
    parse_with_types(sql,&std::collections::BTreeMap::new())
}
pub(crate) fn parse_with_types(sql:&str,aliases:&std::collections::BTreeMap<String,LogicalType>)->Result<Statement,String>{
    let mut p=Parser{tokens:lex(sql)?,at:0,boolean_nodes:0,scalar_nodes:0,values_nodes:0,with_depth:0,aliases,having_aggregates:None};
    let mut s=p.statement()?;
    if p.eat("returning"){
        if !matches!(&s,Statement::Insert(..)|Statement::InsertSelect(..)|Statement::Update(..)|Statement::Delete(..)){
            return Err("RETURNING requires INSERT, UPDATE or DELETE".into());
        }
        let mut items=Vec::new();
        loop{
            if items.len()>=256{return Err("RETURNING projection limit".into());}
            let item=if p.take(Token::Star){ReturnItem::Star}else{
                let name=p.name()?;
                let alias=if p.eat("as"){Some(p.ident()?)}else{None};
                ReturnItem::Column(name,alias)
            };
            items.push(item);
            if !p.take(Token::Comma){break;}
        }
        s=Statement::Returning(Box::new(s),items);
    }
    p.take(Token::Semi);
    if p.peek().is_some(){return Err(format!("unsupported trailing syntax at token {}",p.at));}
    // Include captured subqueries, whose canonical token strings are
    // parsed again only after entering the statement's lexical scopes.
    // A column qualification may over-admit a name here, but cannot
    // affect binding: only a qualified FROM source uses the private key.
    let mut names=std::collections::BTreeSet::new();
    for window in p.tokens.windows(3){
        if let [Token::Word(schema)|Token::QuotedIdent(schema),Token::Dot,
                Token::Word(name)|Token::QuotedIdent(name)]=window{
            if schema=="main"{names.insert(name.clone());}
        }
    }
    fn attach(s:&mut Statement,names:Vec<String>){
        match s{
            Statement::Select(q)|Statement::CreateAs(_,q)|Statement::InsertSelect(_,_,_,q,_)=>q.main_tables=names,
            Statement::ConditionalDdl(inner)|Statement::Returning(inner,_)=>attach(inner,names),
            _=>{},
        }
    }
    if !names.is_empty(){attach(&mut s,names.into_iter().collect());}
    Ok(s)
}


#[cfg(test)]
mod literal_predicate_tests{
    use crate::database::{Database,Limits,ResultSet,Value};
    fn count(db:&mut Database,sql:&str,expected:u128){
        match db.execute(sql).unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(expected)]],"{sql}"),
            _=>panic!("expected rows: {sql}"),
        }
    }
    #[test]
    fn inclusive_ranges_and_tuple_membership(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1),(2),(3),(4),(NULL),(2)").unwrap();
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x BETWEEN 2 AND 3",3);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x NOT BETWEEN 2 AND 3",2);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x BETWEEN 3 AND 2",0);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x NOT BETWEEN 3 AND 2",5);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x BETWEEN 2 AND 3 AND x <> 2",1);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x BETWEEN NULL AND 2",0);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x NOT BETWEEN NULL AND 2",2);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x IN (2,2,4,NULL)",3);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x NOT IN (2,NULL)",0);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x NOT IN (2,4)",2);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE NOT (x IN (1,3))",3);
        assert!(db.execute("SELECT COUNT(*) FROM t WHERE x IN ()").is_err());
        assert!(db.execute("SELECT COUNT(*) FROM t WHERE x BETWEEN 1 OR 3").is_err());
        let long=(0..200).map(|i|i.to_string()).collect::<Vec<_>>().join(",");
        assert!(db.execute(&format!("SELECT COUNT(*) FROM t WHERE x IN ({long})")).is_err());
    }
    #[test]
    fn text_ranges_and_mutation_share_predicate_binding(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE t (x VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES ('a'),('b'),('c'),('d'),(NULL),('b')").unwrap();
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x BETWEEN 'b' AND 'c'",3);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x NOT IN ('a',NULL)",0);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x IN ('b','d','b')",3);
        db.execute("DELETE FROM t WHERE x NOT BETWEEN 'b' AND 'c'").unwrap();
        count(&mut db,"SELECT COUNT(*) FROM t",4);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x IS NULL",1);
    }
}


#[cfg(test)]
mod insert_target_tests{
    use crate::database::{Database,Limits,ResultSet,Value};
    #[test]
    fn named_insert_reorders_and_fills_native_null_lanes(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE t (id BIGINT, name VARCHAR, wide HUGEINT, flag BOOLEAN)").unwrap();
        assert!(matches!(db.execute("INSERT INTO t (name,id) VALUES ('alpha',1),('beta',2)").unwrap(),ResultSet::Affected(2)));
        db.execute("INSERT INTO t BY POSITION (wide,id,flag) VALUES (170141183460469231731687303715884105727,3,TRUE)").unwrap();
        db.execute("INSERT INTO t (id,name,wide,flag) VALUES (4,DEFAULT,DEFAULT,DEFAULT)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,name,wide,flag FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![
            vec![Value::Integer(1),Value::Text("alpha".into()),Value::Null,Value::Null],
            vec![Value::Integer(2),Value::Text("beta".into()),Value::Null,Value::Null],
            vec![Value::Integer(3),Value::Null,Value::Integer(i128::MAX),Value::Boolean(true)],
            vec![Value::Integer(4),Value::Null,Value::Null,Value::Null],
        ]);
    }

    #[test]
    fn invalid_insert_targets_do_not_publish_any_rows(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE t (id TINYINT, name VARCHAR)").unwrap();
        db.execute("INSERT INTO t BY POSITION VALUES (1,'old')").unwrap();
        for q in [
            "INSERT INTO t (id,id) VALUES (2,3)",
            "INSERT INTO t (missing) VALUES (1)",
            "INSERT INTO t (id) VALUES (2,3)",
            "INSERT INTO t (id,name) VALUES (2,'new'),(128,'overflow')",
            "INSERT INTO t () VALUES (1)",
            "INSERT INTO t BY NAME VALUES (2,'new')",
        ]{assert!(db.execute(q).is_err(),"{q}");}
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,name FROM t").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("old".into())]]);
    }
}


#[cfg(test)]
mod insert_select_tests{
    use crate::database::{Database,Limits,ResultSet,Value};
    #[test]
    fn insert_select_by_position_by_name_and_self_import(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE source (id BIGINT, name VARCHAR)").unwrap();
        db.execute("CREATE TABLE target (id BIGINT, name VARCHAR, active BOOLEAN)").unwrap();
        db.execute("INSERT INTO source VALUES (1,'O''Brien'),(2,NULL),(3,'third')").unwrap();
        assert!(matches!(db.execute("INSERT INTO target (name,id) SELECT name,id FROM source WHERE id<=2").unwrap(),ResultSet::Affected(2)));
        db.execute("INSERT INTO target BY NAME (SELECT id,name FROM source WHERE id=3)").unwrap();
        assert!(matches!(db.execute("INSERT INTO target (id,name) SELECT id,name FROM target WHERE id=1").unwrap(),ResultSet::Affected(1)));
        assert!(matches!(db.execute("INSERT INTO target BY NAME SELECT id FROM source WHERE id=99").unwrap(),ResultSet::Affected(0)));
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,name,active FROM target ORDER BY id").unwrap()else{panic!("expected rows")};
        let first=vec![Value::Integer(1),Value::Text("O'Brien".into()),Value::Null];
        assert_eq!(rows,vec![first.clone(),first,vec![Value::Integer(2),Value::Null,Value::Null],vec![Value::Integer(3),Value::Text("third".into()),Value::Null]]);
    }
    #[test]
    fn insert_select_types_and_atomic_errors(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE s (id BIGINT, wide UHUGEINT)").unwrap();
        db.execute("CREATE TABLE t (id TINYINT, wide UHUGEINT)").unwrap();
        db.execute("INSERT INTO s VALUES (1,340282366920938463463374607431768211455),(128,NULL)").unwrap();
        for q in ["INSERT INTO t SELECT id,wide FROM s","INSERT INTO t BY NAME SELECT id AS missing FROM s WHERE id=99",
            "INSERT INTO t BY NAME SELECT id,id FROM s","INSERT INTO t SELECT id FROM s WHERE id=99"]{
            assert!(db.execute(q).is_err(),"{q}");
        }
        db.execute("INSERT INTO t BY NAME SELECT wide,id FROM s WHERE id=1").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,wide FROM t").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Unsigned(u128::MAX)]]);
    }
}


#[cfg(test)]
mod ctas_tests{
    use crate::database::{Database,Limits,LogicalType,ResultSet,Value};
    #[test]
    fn ctas_preserves_types_and_empty_schema(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE s (id TINYINT,name VARCHAR,wide UHUGEINT,flag BOOLEAN)").unwrap();
        db.execute("INSERT INTO s VALUES (1,'one',340282366920938463463374607431768211455,TRUE),(2,NULL,NULL,NULL)").unwrap();
        assert!(matches!(db.execute("CREATE TABLE t AS SELECT name,id,wide,flag FROM s ORDER BY id").unwrap(),ResultSet::Affected(2)));
        assert_eq!(db.column_types("t"),Some([LogicalType::Varchar,LogicalType::TinyInt,LogicalType::UHugeInt,LogicalType::Boolean].as_slice()));
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,name,wide,flag FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("one".into()),Value::Unsigned(u128::MAX),Value::Boolean(true)],
            vec![Value::Integer(2),Value::Null,Value::Null,Value::Null]]);
        db.execute("CREATE TABLE empty AS (SELECT * FROM s LIMIT 0)").unwrap();
        assert_eq!(db.column_types("empty"),db.column_types("s"));
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM empty").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Count(0)]]);
    }
    #[test]
    fn ctas_aggregates_and_failed_creation_are_atomic(){
        let mut db=Database::default();
        db.execute("CREATE TABLE s (x BIGINT)").unwrap();
        db.execute("INSERT INTO s VALUES (9223372036854775807),(9223372036854775807)").unwrap();
        db.execute("CREATE TABLE totals AS SELECT SUM(x) AS total, COUNT(*) AS n FROM s").unwrap();
        assert_eq!(db.column_types("totals"),Some([LogicalType::HugeInt,LogicalType::BigInt].as_slice()));
        let ResultSet::Rows{rows,..}=db.execute("SELECT * FROM totals").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(18446744073709551614),Value::Integer(2)]]);
        for q in ["CREATE TABLE bad AS SELECT x,x FROM s","CREATE TABLE bad AS SELECT missing FROM s",
            "CREATE TABLE bad AS SELECT x+1 AS overflow FROM s"]{
            assert!(db.execute(q).is_err(),"{q}");assert!(db.column_types("bad").is_none());
        }
        assert!(db.execute("CREATE TABLE totals AS SELECT x FROM s").is_err());
    }
}


#[cfg(test)]
mod alter_table_tests{
    use crate::database::{Database,Limits,LogicalType,ResultSet,Value};
    #[test]
    fn alter_native_schema_preserves_values_and_nulls(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE t (id BIGINT, name VARCHAR, wide UHUGEINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'one',340282366920938463463374607431768211455),(2,NULL,NULL)").unwrap();
        db.execute("ALTER TABLE t ADD COLUMN extra HUGEINT DEFAULT NULL").unwrap();
        db.execute("ALTER TABLE t ADD flag BOOLEAN").unwrap();
        db.execute("ALTER TABLE t DROP COLUMN wide").unwrap();
        db.execute("ALTER TABLE t RENAME COLUMN name TO label").unwrap();
        db.execute("ALTER TABLE t RENAME TO new_t").unwrap();
        assert!(db.column_types("t").is_none());
        assert_eq!(db.column_types("new_t"),Some([LogicalType::BigInt,LogicalType::Varchar,LogicalType::HugeInt,LogicalType::Boolean].as_slice()));
        db.execute("INSERT INTO new_t (id,extra,flag) VALUES (3,170141183460469231731687303715884105727,TRUE)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,label,extra,flag FROM new_t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![
            vec![Value::Integer(1),Value::Text("one".into()),Value::Null,Value::Null],
            vec![Value::Integer(2),Value::Null,Value::Null,Value::Null],
            vec![Value::Integer(3),Value::Null,Value::Integer(i128::MAX),Value::Boolean(true)],
        ]);
    }

    #[test]
    fn invalid_alter_and_rollback_preserve_schema(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7)").unwrap();
        for q in ["ALTER TABLE t DROP COLUMN x","ALTER TABLE t DROP COLUMN missing",
            "ALTER TABLE t ADD x BIGINT","ALTER TABLE t ADD y TINYINT DEFAULT 500",
            "ALTER TABLE t RENAME COLUMN missing TO y","ALTER TABLE t ALTER x TYPE VARCHAR USING x"]{
            assert!(db.execute(q).is_err(),"{q}");
        }
        db.execute("BEGIN").unwrap();
        db.execute("ALTER TABLE t ADD y VARCHAR").unwrap();
        db.execute("ALTER TABLE t RENAME TO other").unwrap();
        db.execute("ROLLBACK").unwrap();
        assert!(db.column_types("other").is_none());
        assert_eq!(db.column_types("t"),Some([LogicalType::BigInt].as_slice()));
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(7)]]);
    }
}


#[cfg(test)]
mod alter_type_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    #[test]
    fn exact_alter_type_preserves_wide_unsigned_and_null_values(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT,x UBIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,0),(2,18446744073709551615)").unwrap();
        db.execute("INSERT INTO t VALUES (3,NULL)").unwrap();
        db.execute("ALTER TABLE t ALTER COLUMN x SET DATA TYPE UHUGEINT").unwrap();
        assert_eq!(db.column_types("t"),Some([LogicalType::BigInt,LogicalType::UHugeInt].as_slice()));
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Unsigned(0)],vec![Value::Unsigned(u64::MAX as u128)],vec![Value::Null]]);
        db.execute("ALTER TABLE t ALTER x SET TYPE HUGEINT").unwrap();
        db.execute("ALTER TABLE t ALTER x TYPE VARCHAR").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Text("0".into())],vec![Value::Text("18446744073709551615".into())],vec![Value::Null]]);
    }

    #[test]
    fn exact_alter_type_rejects_late_overflow_without_publishing(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x BIGINT, flag BOOLEAN)").unwrap();
        db.execute("INSERT INTO t VALUES (127,TRUE),(NULL,NULL)").unwrap();
        db.execute("INSERT INTO t VALUES (128,FALSE)").unwrap();
        assert!(db.execute("ALTER TABLE t ALTER COLUMN x TYPE TINYINT").is_err());
        assert_eq!(db.column_types("t"),Some([LogicalType::BigInt,LogicalType::Boolean].as_slice()));
        db.execute("ALTER TABLE t ALTER x TYPE SMALLINT").unwrap();
        db.execute("ALTER TABLE t ALTER flag TYPE VARCHAR").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x,flag FROM t ORDER BY x").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(127),Value::Text("true".into())],
            vec![Value::Integer(128),Value::Text("false".into())],vec![Value::Null,Value::Null]]);
        db.execute("BEGIN").unwrap();
        db.execute("ALTER TABLE t ALTER x TYPE BOOLEAN").unwrap();
        db.execute("ROLLBACK").unwrap();
        assert_eq!(db.column_types("t"),Some([LogicalType::SmallInt,LogicalType::Varchar].as_slice()));
    }
}


#[cfg(test)]
mod column_default_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn omitted_default_and_explicit_null_are_distinct(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT DEFAULT 7, name VARCHAR DEFAULT 'O''Brien', wide UHUGEINT DEFAULT 340282366920938463463374607431768211455)").unwrap();
        db.execute("INSERT INTO t (id,name) VALUES (1,NULL),(2,DEFAULT)").unwrap();
        db.execute("INSERT INTO t DEFAULT VALUES").unwrap();
        db.execute("ALTER TABLE t ALTER COLUMN name SET DEFAULT 'new'").unwrap();
        db.execute("INSERT INTO t (id) VALUES (3)").unwrap();
        db.execute("ALTER TABLE t ALTER name DROP DEFAULT").unwrap();
        db.execute("INSERT INTO t (id) VALUES (4)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,name,wide FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        let u=Value::Unsigned(u128::MAX);
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Null,u.clone()],
            vec![Value::Integer(2),Value::Text("O'Brien".into()),u.clone()],
            vec![Value::Integer(3),Value::Text("new".into()),u.clone()],
            vec![Value::Integer(4),Value::Null,u.clone()],
            vec![Value::Integer(7),Value::Text("O'Brien".into()),u]]);
    }
    #[test]
    fn add_default_type_change_query_insert_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1),(2)").unwrap();
        db.execute("ALTER TABLE t ADD x TINYINT DEFAULT 6").unwrap();
        db.execute("ALTER TABLE t ALTER x TYPE VARCHAR").unwrap();
        db.execute("INSERT INTO t BY NAME SELECT id FROM t WHERE id=1").unwrap();
        db.execute("CREATE TABLE c AS SELECT * FROM t LIMIT 0").unwrap();
        db.execute("INSERT INTO c (id) VALUES (5)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Text("6".into())];3]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM c").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Null]]);
        db.execute("BEGIN").unwrap();
        db.execute("ALTER TABLE t ALTER x SET DEFAULT 'changed'").unwrap();
        db.execute("ROLLBACK").unwrap();
        db.execute("INSERT INTO t (id) VALUES (9)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t WHERE id=9").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Text("6".into())]]);
    }
}


#[cfg(test)]
mod not_null_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn not_null_enforces_insert_update_and_explicit_null(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT NOT NULL, x UHUGEINT DEFAULT 7 NOT NULL, name VARCHAR)").unwrap();
        db.execute("INSERT INTO t (id) VALUES (1),(2)").unwrap();
        for q in ["INSERT INTO t (id) VALUES (3),(NULL)",
            "INSERT INTO t (id,x) VALUES (3,NULL)",
            "INSERT INTO t DEFAULT VALUES",
            "UPDATE t SET x=NULL WHERE id=2",
            "INSERT INTO t (id,x) SELECT id,NULL FROM t"]{
            assert!(db.execute(q).is_err(),"{q}");
        }
        assert!(matches!(db.execute("UPDATE t SET x=NULL WHERE id=99").unwrap(),ResultSet::Affected(0)));
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,x FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Unsigned(7)],vec![Value::Integer(2),Value::Unsigned(7)]]);
        db.execute("ALTER TABLE t ALTER x DROP NOT NULL").unwrap();
        db.execute("UPDATE t SET x=NULL WHERE id=2").unwrap();
        assert!(db.execute("ALTER TABLE t ALTER x SET NOT NULL").is_err());
        db.execute("DELETE FROM t WHERE id=2").unwrap();
        db.execute("ALTER TABLE t ALTER x SET NOT NULL").unwrap();
        db.execute("ALTER TABLE t ALTER x TYPE HUGEINT").unwrap();
        assert!(db.execute("INSERT INTO t (id,x) VALUES (3,NULL)").is_err());
    }
    #[test]
    fn not_null_survives_schema_edits_and_rollback_but_not_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (a BIGINT, b BIGINT NOT NULL)").unwrap();
        db.execute("INSERT INTO t VALUES (NULL,7)").unwrap();
        db.execute("ALTER TABLE t DROP a").unwrap();
        db.execute("ALTER TABLE t RENAME b TO x").unwrap();
        db.execute("ALTER TABLE t ADD y BIGINT").unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("ALTER TABLE t ALTER x DROP NOT NULL").unwrap();
        db.execute("ROLLBACK").unwrap();
        assert!(db.execute("INSERT INTO t (y) VALUES (1)").is_err());
        db.execute("CREATE TABLE c AS SELECT * FROM t LIMIT 0").unwrap();
        db.execute("INSERT INTO c DEFAULT VALUES").unwrap();
        db.execute("ALTER TABLE t ALTER x DROP DEFAULT").unwrap();
        assert!(db.execute("INSERT INTO t DEFAULT VALUES").is_err());
    }
}


#[cfg(test)]
mod certified_check_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn checks_reject_false_accept_unknown_and_stage_atomically(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT, x INTEGER CHECK (x >= 0), y INTEGER, CHECK (x <= 100 OR y = 1))").unwrap();
        db.execute("INSERT INTO t VALUES (1,0,0),(2,NULL,0),(3,150,1)").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (4,1,0),(5,-1,1)").is_err());
        assert!(db.execute("UPDATE t SET y=0 WHERE id=3").is_err());
        assert!(db.execute("UPDATE t SET x=-1 WHERE id=1").is_err());
        db.execute("UPDATE t SET id=9 WHERE id=1").unwrap();
        db.execute("DELETE FROM t WHERE id=2").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,x,y FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(3),Value::Integer(150),Value::Integer(1)],
            vec![Value::Integer(9),Value::Integer(0),Value::Integer(0)]]);
        assert!(db.execute("ALTER TABLE t DROP x").is_err());
        db.execute("ALTER TABLE t ADD note VARCHAR").unwrap();
        db.execute("ALTER TABLE t RENAME id TO key").unwrap();
        db.execute("ALTER TABLE t RENAME TO new_t").unwrap();
        assert!(db.execute("INSERT INTO new_t (key,x) VALUES (10,-2)").is_err());
        db.execute("CREATE TABLE c AS SELECT * FROM new_t LIMIT 0").unwrap();
        db.execute("INSERT INTO c (key,x) VALUES (11,-2)").unwrap();
    }
    #[test]
    fn text_checks_rebind_staged_dictionary_and_survive_rollback(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT, name VARCHAR CHECK (name <> 'bad'))").unwrap();
        db.execute("INSERT INTO t VALUES (1,'good'),(2,NULL)").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (3,'new'),(4,'bad')").is_err());
        assert!(db.execute("UPDATE t SET name='bad' WHERE id=1").is_err());
        db.execute("BEGIN").unwrap();
        db.execute("UPDATE t SET name='fine' WHERE id=1").unwrap();
        db.execute("ROLLBACK").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT name FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Text("good".into())],vec![Value::Null]]);
        assert!(db.execute("CREATE TABLE bad (x BIGINT CHECK (missing > 0))").is_err());
        assert!(db.column_types("bad").is_none());
    }
}


#[cfg(test)]
mod key_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn primary_and_unique_are_atomic_and_null_aware(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY, a VARCHAR, b HUGEINT, UNIQUE(a,b))").unwrap();
        db.execute("INSERT INTO t VALUES (1,'x',7),(2,'x',NULL),(3,'x',NULL),(4,NULL,7)").unwrap();
        for q in ["INSERT INTO t VALUES (5,'x',8),(6,'x',7)","INSERT INTO t VALUES (1,'y',8)",
            "INSERT INTO t VALUES (NULL,'y',8)","UPDATE t SET id=1 WHERE id=2",
            "UPDATE t SET b=7 WHERE id=2","ALTER TABLE t ALTER id DROP NOT NULL"]{
            assert!(db.execute(q).is_err(),"{q}");
        }
        db.execute("UPDATE t SET b=8 WHERE id=2").unwrap();
        db.execute("DELETE FROM t WHERE id=1").unwrap();
        db.execute("INSERT INTO t VALUES (1,'x',7)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM t").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Count(4)]]);
    }
    #[test]
    fn add_keys_checks_existing_values_and_schema(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (payload BIGINT, a BIGINT,b BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (0,1,1),(0,1,2),(0,NULL,1)").unwrap();
        assert!(db.execute("ALTER TABLE t ADD PRIMARY KEY (a,b)").is_err());
        assert!(db.execute("ALTER TABLE t ADD UNIQUE (a)").is_err());
        db.execute("DELETE FROM t WHERE a IS NULL").unwrap();
        db.execute("ALTER TABLE t ADD PRIMARY KEY (a,b)").unwrap();
        db.execute("ALTER TABLE t DROP payload").unwrap();
        db.execute("ALTER TABLE t RENAME a TO x").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (1,1)").is_err());
        assert!(db.execute("ALTER TABLE t ADD PRIMARY KEY (b)").is_err());
        db.execute("BEGIN").unwrap();
        db.execute("ALTER TABLE t ADD UNIQUE (b)").unwrap();
        db.execute("ROLLBACK").unwrap();
        db.execute("INSERT INTO t VALUES (2,1)").unwrap();
        db.execute("CREATE TABLE c AS SELECT * FROM t LIMIT 0").unwrap();
        db.execute("INSERT INTO c DEFAULT VALUES").unwrap();
    }
}


#[cfg(test)]
mod foreign_key_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn foreign_keys_composite_text_nulls_and_statement_atomicity(){
        let mut db=Database::default();
        db.execute("CREATE TABLE p (id BIGINT, code VARCHAR, PRIMARY KEY(id,code))").unwrap();
        db.execute("CREATE TABLE c (id BIGINT, code VARCHAR, FOREIGN KEY(id,code) REFERENCES p(id,code))").unwrap();
        db.execute("INSERT INTO p VALUES (1,'a'),(2,'b')").unwrap();
        db.execute("INSERT INTO c VALUES (2,'b'),(1,'a'),(NULL,'missing')").unwrap();
        assert!(db.execute("INSERT INTO c VALUES (2,'b'),(1,'b')").is_err());
        assert!(db.execute("UPDATE c SET code='a' WHERE id=2").is_err());
        assert!(db.execute("DELETE FROM p WHERE id=1").is_err());
        assert!(db.execute("UPDATE p SET id=3 WHERE id=2").is_err());
        assert!(db.execute("DROP TABLE p").is_err());
        db.execute("DELETE FROM c WHERE id=1").unwrap();
        db.execute("DELETE FROM p WHERE id=1").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM c").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Count(2)]]);
        db.execute("BEGIN").unwrap();
        db.execute("INSERT INTO p VALUES (3,'c')").unwrap();
        db.execute("INSERT INTO c VALUES (3,'c')").unwrap();
        db.execute("ROLLBACK").unwrap();
        assert!(db.execute("INSERT INTO c VALUES (3,'c')").is_err());
    }
    #[test]
    fn foreign_schema_checks_and_unique_target(){
        let mut db=Database::default();
        db.execute("CREATE TABLE p (x HUGEINT UNIQUE, payload BIGINT)").unwrap();
        assert!(db.execute("CREATE TABLE bad (x BIGINT REFERENCES p(x))").is_err());
        assert!(db.execute("CREATE TABLE bad (x BIGINT REFERENCES p(payload))").is_err());
        db.execute("CREATE TABLE c (x HUGEINT REFERENCES p(x))").unwrap();
        db.execute("INSERT INTO p VALUES (170141183460469231731687303715884105727,1)").unwrap();
        db.execute("INSERT INTO c VALUES (170141183460469231731687303715884105727),(NULL)").unwrap();
        db.execute("UPDATE p SET payload=2").unwrap();
        assert!(db.execute("ALTER TABLE p DROP x").is_err());
        assert!(db.execute("ALTER TABLE c RENAME x TO y").is_err());
        db.execute("CREATE TABLE clone AS SELECT * FROM c LIMIT 0").unwrap();
        db.execute("INSERT INTO clone VALUES (0)").unwrap();
        db.execute("DROP TABLE c").unwrap();db.execute("DROP TABLE p").unwrap();
    }
}


#[cfg(test)]
mod conflict_ignore_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn ignore_exact_keys_and_only_accepted_rows_create_conflicts(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY, code VARCHAR UNIQUE, n BIGINT DEFAULT 7)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'a',1)").unwrap();
        assert!(matches!(db.execute("INSERT OR IGNORE INTO t (id,code) VALUES (1,'b'),(2,'b'),(3,'b'),(4,NULL),(5,NULL)").unwrap(),ResultSet::Affected(3)));
        assert!(db.execute("INSERT INTO t (id,code) VALUES (6,'a') ON CONFLICT (id) DO NOTHING").is_err());
        assert!(db.execute("INSERT INTO t (id,code) VALUES (6,'z') ON CONFLICT (n) DO NOTHING").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,code,n FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("a".into()),Value::Integer(1)],
            vec![Value::Integer(2),Value::Text("b".into()),Value::Integer(7)],
            vec![Value::Integer(4),Value::Null,Value::Integer(7)],
            vec![Value::Integer(5),Value::Null,Value::Integer(7)]]);
    }
    #[test]
    fn ignore_select_composite_and_atomic_other_constraints(){
        let mut db=Database::default();
        db.execute("CREATE TABLE p (id BIGINT PRIMARY KEY)").unwrap();
        db.execute("INSERT INTO p VALUES (1)").unwrap();
        db.execute("CREATE TABLE t (id BIGINT,pid BIGINT REFERENCES p(id),n BIGINT CHECK(n>=0),PRIMARY KEY(id,pid))").unwrap();
        db.execute("INSERT INTO t VALUES (1,1,1)").unwrap();
        db.execute("CREATE TABLE s AS SELECT * FROM t").unwrap();
        db.execute("INSERT INTO s VALUES (2,1,2)").unwrap();
        assert!(matches!(db.execute("INSERT INTO t SELECT * FROM s ORDER BY id ON CONFLICT (pid,id) DO NOTHING").unwrap(),ResultSet::Affected(1)));
        assert!(db.execute("INSERT INTO t VALUES (3,1,3),(4,9,4) ON CONFLICT DO NOTHING").is_err());
        assert!(db.execute("INSERT INTO t VALUES (3,1,-1) ON CONFLICT DO NOTHING").is_err());
        assert!(db.execute("INSERT INTO t VALUES (NULL,1,0) ON CONFLICT DO NOTHING").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM t").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Count(2)]]);
    }
}


#[cfg(test)]
mod native_upsert_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn upsert_copies_excluded_and_replaces_only_conflicting_rows(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY, label VARCHAR DEFAULT 'base', n BIGINT DEFAULT 7 CHECK(n>=0))").unwrap();
        db.execute("INSERT INTO t VALUES (1,'old',2),(2,'keep',3)").unwrap();
        assert!(matches!(db.execute("INSERT INTO t (id,n) VALUES (1,9),(3,4),(1,10) ON CONFLICT(id) DO UPDATE SET n=EXCLUDED.n").unwrap(),ResultSet::Affected(2)));
        db.execute("INSERT OR REPLACE INTO t VALUES (2,'new',5)").unwrap();
        db.execute("INSERT INTO t (id,n) VALUES (3,1) ON CONFLICT DO UPDATE SET label='O''Brien', n=DEFAULT").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,label,n FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("old".into()),Value::Integer(9)],
            vec![Value::Integer(2),Value::Text("new".into()),Value::Integer(5)],
            vec![Value::Integer(3),Value::Text("O'Brien".into()),Value::Integer(7)]]);
        assert!(db.execute("INSERT INTO t VALUES (1,'changed',0),(4,'new',0) ON CONFLICT DO UPDATE SET n=-1").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM t").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Count(3)]]);
    }
    #[test]
    fn empty_query_still_binds_upsert_assignments(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY, s VARCHAR)").unwrap();
        assert!(db.execute("INSERT INTO t SELECT * FROM t ON CONFLICT DO UPDATE SET absent=1").is_err());
        assert!(db.execute("INSERT INTO t SELECT * FROM t ON CONFLICT DO UPDATE SET s=EXCLUDED.id").is_err());
        assert!(matches!(db.execute("INSERT INTO t SELECT * FROM t ON CONFLICT DO UPDATE SET s=EXCLUDED.s").unwrap(),ResultSet::Affected(0)));
    }
    #[test]
    fn upsert_foreign_and_nonarbiter_collisions_are_atomic(){
        let mut db=Database::default();
        db.execute("CREATE TABLE p (id BIGINT PRIMARY KEY, code VARCHAR UNIQUE)").unwrap();
        db.execute("CREATE TABLE c (id BIGINT REFERENCES p(id))").unwrap();
        db.execute("INSERT INTO p VALUES (1,'a'),(2,'b')").unwrap();
        db.execute("INSERT INTO c VALUES (1)").unwrap();
        assert!(db.execute("INSERT INTO p VALUES (1,'z') ON CONFLICT(id) DO UPDATE SET id=3").is_err());
        assert!(db.execute("INSERT INTO p VALUES (1,'b') ON CONFLICT(id) DO UPDATE SET code=EXCLUDED.code").is_err());
        db.execute("INSERT INTO p VALUES (1,'z') ON CONFLICT(id) DO UPDATE SET code=EXCLUDED.code").unwrap();
        assert!(db.execute("INSERT INTO p VALUES (1,'z') ON CONFLICT DO UPDATE SET code='x'").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,code FROM p ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("z".into())],vec![Value::Integer(2),Value::Text("b".into())]]);
    }
}


#[cfg(test)]
mod mutation_returning_tests{
    use crate::database::{Database,Limits,ResultSet,Value};
    fn rows(r:ResultSet)->(Vec<String>,Vec<Vec<Value>>){
        match r{ResultSet::Rows{columns,rows}=>(columns,rows),_=>panic!("expected RETURNING rows")}
    }
    #[test]
    fn returning_typed_values_and_aliases(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY,s VARCHAR DEFAULT 'base',b BOOLEAN,w UHUGEINT)").unwrap();
        let (names,out)=rows(db.execute("INSERT INTO t (id,b,w) VALUES (1,TRUE,340282366920938463463374607431768211455) RETURNING t.id AS key,s,b,w").unwrap());
        assert_eq!(names,vec!["key","s","b","w"]);
        assert_eq!(out,vec![vec![Value::Integer(1),Value::Text("base".into()),Value::Boolean(true),Value::Unsigned(u128::MAX)]]);
        assert_eq!(rows(db.execute("UPDATE t SET s='new' WHERE id=1 RETURNING s").unwrap()).1,vec![vec![Value::Text("new".into())]]);
        assert_eq!(rows(db.execute("UPDATE t SET s='new' WHERE id=1 RETURNING s").unwrap()).1,vec![vec![Value::Text("new".into())]]);
        assert_eq!(rows(db.execute("DELETE FROM t WHERE id=1 RETURNING id,s").unwrap()).1,vec![vec![Value::Integer(1),Value::Text("new".into())]]);
        assert!(rows(db.execute("DELETE FROM t RETURNING *").unwrap()).1.is_empty());
    }
    #[test]
    fn returning_ignores_conflicts_and_projects_final_upsert_rows(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY,s VARCHAR,n BIGINT DEFAULT 7)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'old',2)").unwrap();
        assert_eq!(rows(db.execute("INSERT OR IGNORE INTO t (id,s) VALUES (1,'ignored'),(2,'new') RETURNING id,n").unwrap()).1,vec![vec![Value::Integer(2),Value::Integer(7)]]);
        assert_eq!(rows(db.execute("INSERT INTO t VALUES (1,'unused',9) ON CONFLICT(id) DO UPDATE SET n=EXCLUDED.n RETURNING *").unwrap()).1,vec![vec![Value::Integer(1),Value::Text("old".into()),Value::Integer(9)]]);
        assert_eq!(rows(db.execute("INSERT OR REPLACE INTO t VALUES (1,'replaced',4) RETURNING s,n").unwrap()).1,vec![vec![Value::Text("replaced".into()),Value::Integer(4)]]);
    }
    #[test]
    fn returning_limit_and_failed_constraints_are_atomic(){
        let mut limits=Limits::default();limits.max_result_rows=1;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY,n BIGINT CHECK(n>=0))").unwrap();
        db.execute("INSERT INTO t VALUES (1,1),(2,2)").unwrap();
        for q in ["INSERT INTO t VALUES (3,3),(4,4) RETURNING id",
            "UPDATE t SET n=7 RETURNING *","DELETE FROM t RETURNING id",
            "UPDATE t SET n=-1 WHERE id=1 RETURNING id","DELETE FROM t WHERE id=9 RETURNING absent"]{
            assert!(db.execute(q).is_err(),"{q}");
        }
        assert_eq!(rows(db.execute("SELECT COUNT(*) FROM t").unwrap()).1,vec![vec![Value::Count(2)]]);
        assert_eq!(rows(db.execute("SELECT n FROM t WHERE id=1").unwrap()).1,vec![vec![Value::Integer(1)]]);
    }
}


#[cfg(test)]
mod native_distinct_tests{
    use crate::database::{Database,Limits,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn native_distinct_nulls_wide_values_and_slice(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x VARCHAR,w UHUGEINT)").unwrap();
        db.execute("INSERT INTO t VALUES ('z',340282366920938463463374607431768211455),('z',340282366920938463463374607431768211455),('a',1),(NULL,NULL),(NULL,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT DISTINCT x,w FROM t ORDER BY x LIMIT 2 OFFSET 1").unwrap()),vec![
            vec![Value::Text("z".into()),Value::Unsigned(u128::MAX)],vec![Value::Null,Value::Null]]);
        assert_eq!(rows(db.execute("SELECT DISTINCT x AS label FROM t ORDER BY label").unwrap()),vec![
            vec![Value::Text("a".into())],vec![Value::Text("z".into())],vec![Value::Null]]);
        assert_eq!(rows(db.execute("SELECT DISTINCT x FROM t WHERE x IS NULL").unwrap()),vec![vec![Value::Null]]);
    }
    #[test]
    fn distinct_on_selects_best_with_hidden_order_and_null_key(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (g BIGINT,x BIGINT,label VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (1,1,'old'),(2,7,'other'),(NULL,2,'null-old')").unwrap();
        db.execute("INSERT INTO t VALUES (1,9,'winner'),(NULL,5,'null-winner'),(2,NULL,'missing')").unwrap();
        assert_eq!(rows(db.execute("SELECT DISTINCT ON(g) label FROM t ORDER BY x DESC NULLS LAST").unwrap()),vec![
            vec![Value::Text("winner".into())],vec![Value::Text("other".into())],vec![Value::Text("null-winner".into())]]);
        assert_eq!(rows(db.execute("SELECT DISTINCT ON(g) g,x FROM t ORDER BY x DESC LIMIT 1 OFFSET 1").unwrap()),vec![vec![Value::Integer(2),Value::Integer(7)]]);
    }
    #[test]
    fn constant_group_affine_endpoint_respects_filter(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (g BIGINT,x BIGINT,id BIGINT)").unwrap();
        for g in [1,2]{
            let values=(0..64).map(|i|format!("({g},{},{i})",100-2*i))
                .collect::<Vec<_>>().join(",");
            db.execute(&format!("INSERT INTO t VALUES {values}")).unwrap();
        }
        let result=rows(db.execute("SELECT DISTINCT ON(g) g,id FROM t WHERE id BETWEEN 10 AND 50 ORDER BY x ASC,g").unwrap());
        assert_eq!(result,vec![vec![Value::Integer(1),Value::Integer(50)],vec![Value::Integer(2),Value::Integer(50)]]);
        let result=rows(db.execute("SELECT DISTINCT ON(g) g,id FROM t WHERE id BETWEEN 10 AND 50 ORDER BY x DESC,g").unwrap());
        assert_eq!(result,vec![vec![Value::Integer(1),Value::Integer(10)],vec![Value::Integer(2),Value::Integer(10)]]);
    }
    #[test]
    fn unique_key_identity_and_nonunique_nullable_key(){
        let mut limits=Limits::default();limits.max_result_rows=1;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY,x BIGINT UNIQUE)").unwrap();
        db.execute("INSERT INTO t VALUES (1,NULL),(2,NULL),(3,4)").unwrap();
        assert_eq!(rows(db.execute("SELECT DISTINCT id FROM t LIMIT 1 OFFSET 1").unwrap()),vec![vec![Value::Integer(2)]]);
        assert_eq!(rows(db.execute("SELECT DISTINCT x FROM t WHERE x IS NULL").unwrap()),vec![vec![Value::Null]]);
        assert!(db.execute("SELECT DISTINCT x FROM t").is_err());
    }
    #[test]
    fn materialized_distinct_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,2),(2,1),(3,1)").unwrap();
        assert_eq!(rows(db.execute("SELECT DISTINCT x+y AS total FROM t ORDER BY total").unwrap()),vec![vec![Value::Integer(3)],vec![Value::Integer(4)]]);
        db.execute("CREATE TABLE d AS SELECT DISTINCT y FROM t").unwrap();
        assert_eq!(rows(db.execute("SELECT y FROM d ORDER BY y").unwrap()),vec![vec![Value::Integer(1)],vec![Value::Integer(2)]]);
    }
}


#[cfg(test)]
mod distinct_aggregate_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn grouped_distinct_and_ordinary_aggregates_share_null_semantics(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (g BIGINT,x BIGINT,s VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (1,1,'a'),(1,1,'b'),(1,2,'a'),(1,NULL,NULL),(2,NULL,NULL)").unwrap();
        let out=rows(db.execute("SELECT g,COUNT(DISTINCT x),SUM(DISTINCT x),COUNT(DISTINCT s),COUNT(*),SUM(x),MIN(DISTINCT x) FROM t GROUP BY g ORDER BY g").unwrap());
        assert_eq!(out,vec![vec![Value::Integer(1),Value::Count(2),Value::Integer(3),Value::Count(2),Value::Count(4),Value::Integer(4),Value::Integer(1)],
            vec![Value::Integer(2),Value::Count(0),Value::Null,Value::Count(0),Value::Count(1),Value::Null,Value::Null]]);
        assert_eq!(rows(db.execute("SELECT COUNT(DISTINCT x),SUM(DISTINCT x) FROM t WHERE g=99").unwrap()),vec![vec![Value::Count(0),Value::Null]]);
    }
    #[test]
    fn overlapping_affine_blocks_and_filtered_intervals(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        for (a,b) in [(0,63),(32,95)]{
            let v=(a..=b).rev().map(|n|format!("({n})")).collect::<Vec<_>>().join(",");
            db.execute(&format!("INSERT INTO t VALUES {v}")).unwrap();
        }
        assert_eq!(rows(db.execute("SELECT COUNT(DISTINCT x),SUM(DISTINCT x) FROM t WHERE x BETWEEN 20 AND 80").unwrap()),vec![vec![Value::Count(61),Value::Integer(3050)]]);
        assert_eq!(rows(db.execute("SELECT COUNT(DISTINCT x),SUM(DISTINCT x) FROM t WHERE x IN (0,32,95)").unwrap()),vec![vec![Value::Count(3),Value::Integer(127)]]);
    }
    #[test]
    fn wide_pairs_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x HUGEINT,u UHUGEINT)").unwrap();
        db.execute("INSERT INTO t VALUES (18446744073709551616,0),(18446744073709551617,340282366920938463463374607431768211455),(18446744073709551616,0),(NULL,NULL)").unwrap();
        db.execute("CREATE TABLE d AS SELECT COUNT(DISTINCT u) AS n,SUM(DISTINCT x) AS s FROM t").unwrap();
        assert_eq!(rows(db.execute("SELECT n,s FROM d").unwrap()),vec![vec![Value::Integer(2),Value::Integer(36893488147419103233)]]);
        assert!(db.execute("SELECT COUNT(DISTINCT *) FROM t").is_err());
    }
}


#[cfg(test)]
mod set_operation_tests{
    use crate::database::{Database,Limits,LogicalType,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    fn values(xs:&[Option<i128>])->Vec<Vec<Value>>{
        xs.iter().map(|v|vec![v.map_or(Value::Null,Value::Integer)]).collect()
    }
    #[test]
    fn all_six_set_operations_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a (x BIGINT)").unwrap();
        db.execute("CREATE TABLE b (y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(1),(2),(NULL),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1),(3),(3),(NULL)").unwrap();
        for (op,want) in [
            ("UNION",vec![Some(1),Some(2),Some(3),None]),
            ("UNION ALL",vec![Some(1),Some(1),Some(1),Some(2),Some(3),Some(3),None,None,None]),
            ("INTERSECT",vec![Some(1),None]),("INTERSECT ALL",vec![Some(1),None]),
            ("EXCEPT",vec![Some(2)]),("EXCEPT ALL",vec![Some(1),Some(2),None])]{
            let q=format!("SELECT x FROM a {op} SELECT y FROM b ORDER BY x");
            assert_eq!(rows(db.execute(&q).unwrap()),values(&want),"{q}");
        }
        assert_eq!(rows(db.execute("SELECT x FROM a UNION SELECT y FROM b ORDER BY 1 DESC NULLS FIRST LIMIT 2 OFFSET 1").unwrap()),values(&[Some(3),Some(2)]));
    }
    #[test]
    fn set_precedence_and_lossless_types_even_when_empty(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a (x TINYINT)").unwrap();
        db.execute("CREATE TABLE b (x UTINYINT)").unwrap();
        db.execute("CREATE TABLE c (x SMALLINT)").unwrap();
        db.execute("INSERT INTO a VALUES (-1),(1)").unwrap();
        db.execute("INSERT INTO b VALUES (2),(255)").unwrap();
        db.execute("INSERT INTO c VALUES (2)").unwrap();
        assert_eq!(rows(db.execute("SELECT x FROM a UNION SELECT x FROM b INTERSECT SELECT x FROM c ORDER BY x").unwrap()),values(&[Some(-1),Some(1),Some(2)]));
        db.execute("CREATE TABLE d AS SELECT x FROM a WHERE x=99 UNION ALL SELECT x FROM b WHERE x=99").unwrap();
        assert_eq!(db.column_types("d"),Some([LogicalType::SmallInt].as_slice()));
        assert!(db.execute("SELECT x FROM a UNION SELECT x,x FROM b").is_err());
    }
    #[test]
    fn logical_text_equality_and_compressed_bag_result_limit(){
        let mut limits=Limits::default();limits.max_result_rows=2;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE a (x VARCHAR)").unwrap();
        db.execute("CREATE TABLE b (x VARCHAR)").unwrap();
        db.execute("INSERT INTO a VALUES ('z'),('z'),('z'),('z'),('z')").unwrap();
        db.execute("INSERT INTO b VALUES ('a'),('z'),('z'),('z')").unwrap();
        assert_eq!(rows(db.execute("SELECT x FROM a EXCEPT ALL SELECT x FROM b ORDER BY x").unwrap()),
            vec![vec![Value::Text("z".into())];2]);
        assert_eq!(rows(db.execute("SELECT x FROM a UNION SELECT x FROM b ORDER BY x").unwrap()),
            vec![vec![Value::Text("a".into())],vec![Value::Text("z".into())]]);
        assert!(db.execute("SELECT x FROM a UNION ALL SELECT x FROM b").is_err());
        assert_eq!(rows(db.execute("SELECT x FROM a UNION ALL SELECT x FROM b LIMIT 2 OFFSET 4").unwrap()),
            vec![vec![Value::Text("z".into())],vec![Value::Text("a".into())]]);
        // The nested INTERSECT ALL has three rows, exceeding the
        // client result cap, but is never a separate client result.
        assert_eq!(rows(db.execute("SELECT x FROM a WHERE x='absent' UNION ALL SELECT x FROM a INTERSECT ALL SELECT x FROM b LIMIT 2 OFFSET 1").unwrap()),
            vec![vec![Value::Text("z".into())];2]);
    }
}


#[cfg(test)]
mod union_by_name_tests{
    use crate::database::{Database,Limits,LogicalType,ResultSet,Value};
    fn rows(r:ResultSet)->(Vec<String>,Vec<Vec<Value>>){
        let ResultSet::Rows{columns,rows}=r else{panic!("expected rows")};(columns,rows)
    }
    #[test]
    fn aligns_columns_and_nulls_before_duplicate_elimination(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a (id BIGINT, name VARCHAR)").unwrap();
        db.execute("CREATE TABLE b (name VARCHAR, id BIGINT, amount INTEGER)").unwrap();
        db.execute("INSERT INTO a VALUES (1,'a'),(1,'a'),(2,'b')").unwrap();
        db.execute("INSERT INTO b VALUES ('a',1,NULL),('c',3,7)").unwrap();
        let (names,out)=rows(db.execute("SELECT * FROM a UNION BY NAME SELECT * FROM b ORDER BY id").unwrap());
        assert_eq!(names,vec!["id","name","amount"]);
        assert_eq!(out,vec![vec![Value::Integer(1),Value::Text("a".into()),Value::Null],
            vec![Value::Integer(2),Value::Text("b".into()),Value::Null],
            vec![Value::Integer(3),Value::Text("c".into()),Value::Integer(7)]]);
        assert_eq!(rows(db.execute("SELECT * FROM a UNION ALL BY NAME SELECT * FROM b").unwrap()).1.len(),5);
        assert!(db.execute("SELECT id,id FROM a UNION BY NAME SELECT * FROM b").is_err());
    }
    #[test]
    fn empty_branches_widen_schema_and_preserve_ctas_and_insert(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a (id TINYINT)").unwrap();
        db.execute("CREATE TABLE b (id UTINYINT, note VARCHAR)").unwrap();
        db.execute("CREATE TABLE c (flag BOOLEAN)").unwrap();
        db.execute("INSERT INTO b VALUES (255,'b')").unwrap();
        db.execute("CREATE TABLE result AS SELECT * FROM a UNION ALL BY NAME SELECT * FROM b UNION ALL BY NAME SELECT * FROM c").unwrap();
        assert_eq!(db.column_types("result"),Some([LogicalType::SmallInt,LogicalType::Varchar,LogicalType::Boolean].as_slice()));
        assert_eq!(rows(db.execute("SELECT * FROM result").unwrap()).1,vec![vec![Value::Integer(255),Value::Text("b".into()),Value::Null]]);
        db.execute("INSERT INTO result BY NAME SELECT * FROM a UNION ALL BY NAME SELECT * FROM b").unwrap();
        assert_eq!(rows(db.execute("SELECT COUNT(*) FROM result").unwrap()).1,vec![vec![Value::Count(2)]]);
    }
    #[test]
    fn compressed_runs_and_mixed_positional_chain(){
        let mut limits=Limits::default();limits.max_result_rows=2;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE a (x BIGINT)").unwrap();
        db.execute("CREATE TABLE b (y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(1),(1),(1)").unwrap();
        db.execute("INSERT INTO b VALUES (2),(2),(2)").unwrap();
        assert_eq!(rows(db.execute("SELECT * FROM a UNION ALL BY NAME SELECT * FROM b LIMIT 2 OFFSET 3").unwrap()).1,
            vec![vec![Value::Integer(1),Value::Null],vec![Value::Null,Value::Integer(2)]]);
        assert_eq!(rows(db.execute("SELECT x AS y FROM a UNION BY NAME SELECT y FROM b EXCEPT SELECT y FROM b ORDER BY y").unwrap()).1,
            vec![vec![Value::Integer(1)]]);
    }
}


#[cfg(test)]
mod cte_tests{
    use crate::database::{Database,Limits,LogicalType,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn cte_scope_chain_aliases_and_shadow_restore(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT,n BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,5),(2,9),(3,12)").unwrap();
        db.execute("CREATE TABLE q (id BIGINT)").unwrap();
        db.execute("INSERT INTO q VALUES (99)").unwrap();
        assert_eq!(rows(db.execute("WITH q AS (SELECT id,n FROM t WHERE n>=9), r(k,v) AS MATERIALIZED (SELECT * FROM q) SELECT k,v FROM r ORDER BY k").unwrap()),
            vec![vec![Value::Integer(2),Value::Integer(9)],vec![Value::Integer(3),Value::Integer(12)]]);
        assert_eq!(rows(db.execute("SELECT id FROM q").unwrap()),vec![vec![Value::Integer(99)]]);
        assert!(db.column_types("r").is_none());
        assert!(db.execute("WITH q AS (SELECT * FROM t), r AS (SELECT absent FROM q) SELECT * FROM r").is_err());
        assert_eq!(rows(db.execute("SELECT id FROM q").unwrap()),vec![vec![Value::Integer(99)]]);
    }
    #[test]
    fn cte_identity_view_reuses_rows_above_output_cap(){
        let mut limits=Limits::default();limits.max_result_rows=2;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE t (id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1),(2),(3),(4)").unwrap();
        assert_eq!(rows(db.execute("WITH q AS (SELECT * FROM t) SELECT COUNT(*) FROM q").unwrap()),vec![vec![Value::Count(4)]]);
        assert_eq!(rows(db.execute("WITH q AS (SELECT * FROM t) SELECT id FROM q WHERE id=2 UNION ALL SELECT id FROM q WHERE id=3 ORDER BY id").unwrap()),vec![vec![Value::Integer(2)],vec![Value::Integer(3)]]);
        assert!(db.execute("WITH q AS (SELECT * FROM t) SELECT * FROM q").is_err());
        assert!(db.column_types("q").is_none());
    }
    #[test]
    fn cte_ctas_and_insert_keep_empty_types(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x UHUGEINT,s VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (340282366920938463463374607431768211455,'a')").unwrap();
        db.execute("CREATE TABLE d AS WITH q AS (SELECT * FROM t WHERE s='absent') SELECT * FROM q").unwrap();
        assert_eq!(db.column_types("d"),Some([LogicalType::UHugeInt,LogicalType::Varchar].as_slice()));
        db.execute("INSERT INTO d WITH q AS (SELECT * FROM t) SELECT * FROM q").unwrap();
        assert_eq!(rows(db.execute("SELECT * FROM d").unwrap()),vec![vec![Value::Unsigned(u128::MAX),Value::Text("a".into())]]);
        assert!(db.column_types("q").is_none());
        assert!(db.execute("WITH q(k) AS (SELECT * FROM t) SELECT * FROM q").is_err());
        assert!(db.execute("WITH q AS (SELECT * FROM t), q AS (SELECT * FROM t) SELECT * FROM q").is_err());
    }
}


#[cfg(test)]
mod recursive_cte_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn delta_recursion_closes_cyclic_graph(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (id BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1),(1)").unwrap();
        db.execute("CREATE TABLE edge (src BIGINT,dst BIGINT)").unwrap();
        db.execute("INSERT INTO edge VALUES (1,2),(1,3),(2,3),(3,1),(3,4),(4,4)").unwrap();
        let result=db.execute("WITH RECURSIVE reach(id) AS (SELECT id FROM seed UNION SELECT e.dst FROM reach AS r JOIN edge AS e ON r.id=e.src) SELECT id FROM reach ORDER BY id").unwrap();
        assert_eq!(rows(result),(1..=4).map(|i|vec![Value::Integer(i)]).collect::<Vec<_>>());
        assert!(db.column_types("reach").is_none());
    }
    #[test]
    fn union_all_retains_multiplicity_and_scalar_rounds(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (n BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1),(1)").unwrap();
        let result=db.execute("WITH RECURSIVE q(n) AS (SELECT n FROM seed UNION ALL SELECT n+1 AS n FROM q WHERE n<4) SELECT n,COUNT(*) FROM q GROUP BY n ORDER BY n").unwrap();
        assert_eq!(rows(result),(1..=4).map(|i|vec![Value::Integer(i),Value::Count(2)]).collect::<Vec<_>>());
    }
    #[test]
    fn recursion_limit_and_shadow_restore(){
        let mut db=Database::default();
        db.execute("CREATE TABLE q (n BIGINT)").unwrap();
        db.execute("INSERT INTO q VALUES (99)").unwrap();
        db.execute("CREATE TABLE seed (n BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1)").unwrap();
        assert!(db.execute("WITH RECURSIVE q(n) AS (SELECT n FROM seed UNION ALL SELECT n FROM q) SELECT n FROM q").is_err());
        assert_eq!(rows(db.execute("SELECT n FROM q").unwrap()),vec![vec![Value::Integer(99)]]);
        assert_eq!(rows(db.execute("WITH RECURSIVE q(n) AS (SELECT n FROM seed UNION SELECT a.n FROM q AS a JOIN q AS b ON a.n=b.n) SELECT n FROM q").unwrap()),vec![vec![Value::Integer(1)]]);
        assert_eq!(rows(db.execute("SELECT n FROM q").unwrap()),vec![vec![Value::Integer(99)]]);
    }
    #[test]
    fn empty_anchor_and_ctas_recursive_scope(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (n BIGINT)").unwrap();
        db.execute("CREATE TABLE result AS WITH RECURSIVE q(n) AS (SELECT n FROM seed UNION SELECT n+1 AS n FROM q WHERE n<4) SELECT n FROM q").unwrap();
        assert!(rows(db.execute("SELECT n FROM result").unwrap()).is_empty());
        db.execute("INSERT INTO seed VALUES (1)").unwrap();
        db.execute("INSERT INTO result WITH RECURSIVE q(n) AS (SELECT n FROM seed UNION SELECT n+1 AS n FROM q WHERE n<4) SELECT n FROM q").unwrap();
        assert_eq!(rows(db.execute("SELECT n FROM result ORDER BY n").unwrap()),(1..=4).map(|i|vec![Value::Integer(i)]).collect::<Vec<_>>());
    }
}


#[cfg(test)]
mod keyed_cte_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn keyed_recursion_overwrites_payload_and_terminates_on_unchanged(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1,1),(2,2)").unwrap();
        assert_eq!(rows(db.execute("WITH RECURSIVE q(k,v) USING KEY(k) AS (SELECT * FROM seed UNION SELECT k,v+1 AS v FROM q WHERE v<4) SELECT k,v FROM q ORDER BY k").unwrap()),
            vec![vec![Value::Integer(1),Value::Integer(4)],vec![Value::Integer(2),Value::Integer(4)]]);
        assert_eq!(rows(db.execute("WITH RECURSIVE q(k,v) USING KEY(k) AS (SELECT * FROM seed UNION SELECT * FROM q) SELECT COUNT(*) FROM q").unwrap()),vec![vec![Value::Count(2)]]);
        assert!(db.execute("WITH RECURSIVE q(k,v) USING KEY(k) AS (SELECT * FROM seed UNION ALL SELECT * FROM q) SELECT * FROM q").is_err());
    }
    #[test]
    fn recurring_snapshot_is_distinct_from_frontier(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1,10),(2,20)").unwrap();
        db.execute("CREATE TABLE edge (src BIGINT,dst BIGINT)").unwrap();
        db.execute("INSERT INTO edge VALUES (1,3),(3,4)").unwrap();
        let q="WITH RECURSIVE q(k,v) USING KEY(k) AS (SELECT * FROM seed UNION SELECT e.dst,a.v FROM q AS f JOIN edge AS e ON f.k=e.src JOIN recurring.q AS a ON f.v=a.v) SELECT k,v FROM q ORDER BY k";
        assert_eq!(rows(db.execute(q).unwrap()),vec![vec![Value::Integer(1),Value::Integer(10)],vec![Value::Integer(2),Value::Integer(20)],vec![Value::Integer(3),Value::Integer(10)],vec![Value::Integer(4),Value::Integer(10)]]);
        let q="WITH RECURSIVE q(k,v) USING KEY(k) AS (SELECT * FROM seed UNION SELECT f.k,a.v FROM q AS f JOIN recurring.q AS a ON f.k=a.k) SELECT k,v FROM q ORDER BY k";
        assert_eq!(rows(db.execute(q).unwrap()),vec![vec![Value::Integer(1),Value::Integer(10)],vec![Value::Integer(2),Value::Integer(20)]]);
        assert!(db.execute("SELECT * FROM recurring.q").is_err());
        assert!(db.column_types("q").is_none());
    }
    #[test]
    fn keyed_composite_alias_binding_and_cleanup(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (a BIGINT,b VARCHAR,v BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1,'x',2),(1,'y',3)").unwrap();
        let q="WITH RECURSIVE q(a,b,v) USING KEY(a,b) AS (SELECT * FROM seed UNION SELECT a,b,v+1 AS v FROM q WHERE v<4) SELECT a,b,v FROM q ORDER BY b";
        assert_eq!(rows(db.execute(q).unwrap()),vec![vec![Value::Integer(1),Value::Text("x".into()),Value::Integer(4)],vec![Value::Integer(1),Value::Text("y".into()),Value::Integer(4)]]);
        assert!(db.execute("WITH RECURSIVE q USING KEY(missing) AS (SELECT * FROM seed UNION SELECT * FROM q) SELECT * FROM q").is_err());
        assert!(db.execute("WITH RECURSIVE q USING KEY(a,a) AS (SELECT * FROM seed UNION SELECT * FROM q) SELECT * FROM q").is_err());
        assert!(db.column_types("q").is_none());
    }
}


#[cfg(test)]
mod recursive_payload_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn recursive_min_and_max_with_distinct_frontier(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,lo BIGINT,hi BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1,5,1),(1,8,2),(2,NULL,NULL)").unwrap();
        let q="WITH RECURSIVE q(k,lo,hi) USING KEY(k,MIN(lo),MAX(hi)) AS (SELECT * FROM seed UNION SELECT k,lo-1 AS lo,hi+1 AS hi FROM q WHERE lo>1) SELECT * FROM q ORDER BY k";
        assert_eq!(rows(db.execute(q).unwrap()),vec![
            vec![Value::Integer(1),Value::Integer(1),Value::Integer(6)],
            vec![Value::Integer(2),Value::Null,Value::Null]]);
    }
    #[test]
    fn aggregate_union_all_preserves_raw_frontier_and_minimum_state(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1,4),(1,2)").unwrap();
        let q="WITH RECURSIVE q(k,v) USING KEY(k,MAX(v)) AS (SELECT * FROM seed UNION ALL SELECT k,v-1 AS v FROM q WHERE v>0) SELECT * FROM q";
        assert_eq!(rows(db.execute(q).unwrap()),vec![vec![Value::Integer(1),Value::Integer(4)]]);
    }
    #[test]
    fn recursive_payload_binding_rejects_ambiguous_specifications(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,v BIGINT)").unwrap();
        for spec in ["k,min(k)","k,min(v),max(v)","k,max(absent)","k,avg(v)","min(v)"]{
            let q=format!("WITH RECURSIVE q USING KEY({spec}) AS (SELECT * FROM seed UNION SELECT * FROM q) SELECT * FROM q");
            assert!(db.execute(&q).is_err(),"{q}");
            assert!(db.column_types("q").is_none());
        }
    }
}


#[cfg(test)]
mod recursive_accumulator_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn recursive_sum_count_have_widened_result_and_raw_input_frontier(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,n BIGINT,v BIGINT,c BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1,3,3,1),(1,2,2,NULL),(2,0,NULL,NULL)").unwrap();
        let q="CREATE TABLE result AS WITH RECURSIVE q USING KEY(k,SUM(v),COUNT(c)) AS (SELECT * FROM seed UNION ALL SELECT k,n-1 AS n,v-1 AS v,c FROM q WHERE n>1) SELECT * FROM q";
        db.execute(q).unwrap();
        assert_eq!(db.column_types("result"),Some([LogicalType::BigInt,LogicalType::BigInt,LogicalType::HugeInt,LogicalType::BigInt].as_slice()));
        let r=rows(db.execute("SELECT k,v,c FROM result ORDER BY k").unwrap());
        assert_eq!(r,vec![vec![Value::Integer(1),Value::Integer(9),Value::Integer(3)],
            vec![Value::Integer(2),Value::Null,Value::Integer(0)]]);
    }
    #[test]
    fn recursive_union_observes_finalized_count_and_restores_scope(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,c BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1,1)").unwrap();
        let q="WITH RECURSIVE q USING KEY(k,COUNT(c)) AS (SELECT * FROM seed UNION SELECT k,c FROM q WHERE c<3) SELECT * FROM q";
        assert_eq!(rows(db.execute(q).unwrap()),vec![vec![Value::Integer(1),Value::Integer(3)]]);
        assert!(db.column_types("q").is_none());
    }
    #[test]
    fn recursive_sum_rejects_unsupported_domain_and_average(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,s VARCHAR)").unwrap();
        for spec in ["k,sum(s)","k,avg(s)"]{
            let q=format!("WITH RECURSIVE q USING KEY({spec}) AS (SELECT * FROM seed UNION ALL SELECT * FROM q) SELECT * FROM q");
            assert!(db.execute(&q).is_err());
        }
    }
}


#[cfg(test)]
mod floating_sql_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn float_and_double_literals_order_and_null(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (f REAL,d DOUBLE PRECISION)").unwrap();
        db.execute("INSERT INTO t VALUES (16777217,1.25),(1.5,-2e0),(-0.0,'-inf'),(0.0,'NaN'),(NULL,NULL)").unwrap();
        assert_eq!(db.column_types("t"),Some([LogicalType::Float,LogicalType::Double].as_slice()));
        assert_eq!(rows(db.execute("SELECT f FROM t WHERE d BETWEEN -2.0 AND 1.25 ORDER BY f").unwrap()),
            vec![vec![Value::float(1.5)],vec![Value::float(16777216.0)]]);
        assert_eq!(rows(db.execute("SELECT d FROM t ORDER BY d").unwrap()),vec![
            vec![Value::float(f64::NEG_INFINITY)],vec![Value::float(-2.0)],vec![Value::float(1.25)],vec![Value::float(f64::NAN)],vec![Value::Null]]);
        assert_eq!(rows(db.execute("SELECT DISTINCT f FROM t WHERE f=0 ORDER BY f").unwrap()),vec![vec![Value::float(0.0)]]);
        assert_eq!(rows(db.execute("SELECT COUNT(d),MIN(d),MAX(d) FROM t").unwrap()),
            vec![vec![Value::Count(4),Value::float(f64::NEG_INFINITY),Value::float(f64::NAN)]]);
    }
    #[test]
    fn float_dml_defaults_and_checks(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT, f FLOAT DEFAULT .5 CHECK(f>=-1.0))").unwrap();
        assert_eq!(rows(db.execute("INSERT INTO t(id) VALUES(1) RETURNING f").unwrap()),vec![vec![Value::float(0.5)]]);
        assert!(db.execute("UPDATE t SET f=-2.5 WHERE id=1").is_err());
        assert_eq!(rows(db.execute("UPDATE t SET f=2.5e-1 WHERE id=1 RETURNING f").unwrap()),vec![vec![Value::float(0.25)]]);
        assert_eq!(rows(db.execute("DELETE FROM t WHERE f=0.25 RETURNING f").unwrap()),vec![vec![Value::float(0.25)]]);
    }
    #[test]
    fn floating_sum_ctas_and_union_widening(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a (f FLOAT)").unwrap();
        db.execute("CREATE TABLE b (f DOUBLE)").unwrap();
        db.execute("INSERT INTO a VALUES (0.25),(1.5),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (0.25)").unwrap();
        db.execute("CREATE TABLE c AS SELECT f FROM a UNION SELECT f FROM b").unwrap();
        assert_eq!(db.column_types("c"),Some([LogicalType::Double].as_slice()));
        db.execute("CREATE TABLE s AS SELECT SUM(f) AS v FROM c").unwrap();
        assert_eq!(db.column_types("s"),Some([LogicalType::Double].as_slice()));
        assert_eq!(rows(db.execute("SELECT v FROM s").unwrap()),vec![vec![Value::float(1.75)]]);
        assert_eq!(rows(db.execute("SELECT f+1 FROM a ORDER BY f").unwrap()),vec![vec![Value::float(1.25)],vec![Value::float(2.5)],vec![Value::Null]]);
        assert_eq!(rows(db.execute("SELECT CAST(f AS BIGINT) FROM a ORDER BY f").unwrap()),vec![vec![Value::Integer(0)],vec![Value::Integer(2)],vec![Value::Null]]);
        assert!(db.execute("SELECT COUNT(DISTINCT f) FROM a").is_err());
        assert!(db.execute("SELECT a.f FROM a JOIN b ON a.f=b.f").is_err());
    }
}


#[cfg(test)]
mod decimal_sql_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    use crate::numeric::{Decimal,DecimalType};
    fn ty(w:u8,s:u8)->LogicalType{LogicalType::Decimal(DecimalType::new(w,s).unwrap())}
    fn d(w:u8,s:u8,v:&str)->Value{Value::Decimal(Decimal::parse_exact(DecimalType::new(w,s).unwrap(),v).unwrap())}
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn decimal_catalog_dml_rounding_and_predicates(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT, a DECIMAL(12,2) DEFAULT 1.235 CHECK(a>=-100), b NUMERIC(38,6))").unwrap();
        assert_eq!(db.column_types("t"),Some([LogicalType::BigInt,ty(12,2),ty(38,6)].as_slice()));
        let r=db.execute("INSERT INTO t(id,b) VALUES (1,99999999999999999999999999999999.999999) RETURNING a,b").unwrap();
        assert_eq!(rows(r),vec![vec![d(12,2,"1.24"),d(38,6,"99999999999999999999999999999999.999999")]]);
        db.execute("INSERT INTO t VALUES (2,-1.235,-18446744073709.551616),(3,NULL,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT a FROM t WHERE b<0 ORDER BY a").unwrap()),vec![vec![d(12,2,"-1.24")]]);
        assert_eq!(rows(db.execute("SELECT a FROM t WHERE a BETWEEN -2 AND 2.00 ORDER BY a").unwrap()),vec![vec![d(12,2,"-1.24")],vec![d(12,2,"1.24")]]);
        assert!(db.execute("UPDATE t SET a=-101.00 WHERE id=1").is_err());
        assert!(db.execute("SELECT a FROM t WHERE a=0.001").is_err());
        assert_eq!(rows(db.execute("UPDATE t SET a=.5 WHERE id=1 RETURNING a").unwrap()),vec![vec![d(12,2,"0.50")]]);
        assert_eq!(rows(db.execute("DELETE FROM t WHERE a=0.5 RETURNING a").unwrap()),vec![vec![d(12,2,"0.50")]]);
    }
    #[test]
    fn decimal_sum_and_grouping_keep_declared_scale(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (a DECIMAL(18,2))").unwrap();
        db.execute("INSERT INTO t VALUES (0.10),(0.20),(0.20),(NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT SUM(a),MIN(a),MAX(a),COUNT(a) FROM t").unwrap()),
            vec![vec![d(38,2,"0.50"),d(18,2,"0.10"),d(18,2,"0.20"),Value::Count(3)]]);
        assert_eq!(rows(db.execute("SELECT a,COUNT(*) FROM t GROUP BY a ORDER BY a").unwrap()),
            vec![vec![d(18,2,"0.10"),Value::Count(1)],vec![d(18,2,"0.20"),Value::Count(2)],vec![Value::Null,Value::Count(1)]]);
        assert_eq!(rows(db.execute("SELECT SUM(a) FROM t WHERE a IS NULL").unwrap()),vec![vec![Value::Null]]);
        db.execute("CREATE TABLE s AS SELECT SUM(a) AS total FROM t").unwrap();
        assert_eq!(db.column_types("s"),Some([ty(38,2)].as_slice()));
        assert_eq!(rows(db.execute("SELECT total FROM s").unwrap()),vec![vec![d(38,2,"0.50")]]);
    }
    #[test]
    fn decimal_union_rescales_exactly_before_equality(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a (v DECIMAL(10,2))").unwrap();
        db.execute("CREATE TABLE b (v DECIMAL(12,4))").unwrap();
        db.execute("INSERT INTO a VALUES (1.20),(-3.45),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1.2000),(1.2345),(NULL)").unwrap();
        db.execute("CREATE TABLE c AS SELECT v FROM a UNION SELECT v FROM b").unwrap();
        assert_eq!(db.column_types("c"),Some([ty(12,4)].as_slice()));
        assert_eq!(rows(db.execute("SELECT v FROM c ORDER BY v").unwrap()),vec![
            vec![d(12,4,"-3.4500")],vec![d(12,4,"1.2000")],vec![d(12,4,"1.2345")],vec![Value::Null]]);
    }
    #[test]
    fn decimal_bounds_and_unsupported_paths_fail_closed(){
        let mut db=Database::default();
        for spec in ["DECIMAL(0,0)","DECIMAL(39,0)","DECIMAL(4,5)"]{
            assert!(db.execute(&format!("CREATE TABLE bad(v {spec})")).is_err());
        }
        db.execute("CREATE TABLE t (v DECIMAL(4,2))").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (99.995)").is_err());
        db.execute("CREATE TABLE w (v DECIMAL(38,0))").unwrap();
        db.execute("INSERT INTO w VALUES (99999999999999999999999999999999999999),(1)").unwrap();
        assert!(db.execute("SELECT SUM(v) FROM w").is_err());
        assert!(rows(db.execute("SELECT v+1 FROM t").unwrap()).is_empty());
        assert!(rows(db.execute("SELECT CAST(v AS BIGINT) FROM t").unwrap()).is_empty());
        assert!(db.execute("SELECT COUNT(DISTINCT v) FROM t").is_err());
        assert!(db.execute("SELECT a.v FROM t AS a JOIN t AS b ON a.v=b.v").is_err());
        assert!(db.execute("ALTER TABLE t ALTER COLUMN v TYPE BIGINT").is_err());
    }
}


#[cfg(test)]
mod typed_arithmetic_sql_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    use crate::numeric::{Decimal,DecimalType};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    fn dec(w:u8,s:u8,text:&str)->Value{
        Value::Decimal(Decimal::parse_exact(DecimalType::new(w,s).unwrap(),text).unwrap())
    }
    #[test]
    fn decimal_projection_exact_scale_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT, a DECIMAL(8,2),b DECIMAL(4,1))").unwrap();
        db.execute("INSERT INTO t VALUES (1,1.25,2.0),(2,-3.50,1.5),(3,NULL,2.0)").unwrap();
        let q="CREATE TABLE c AS SELECT id,a*b AS product,a+0.25 AS total FROM t";
        db.execute(q).unwrap();
        assert_eq!(db.column_types("c"),Some([LogicalType::BigInt,
            LogicalType::Decimal(DecimalType::new(12,3).unwrap()),
            LogicalType::Decimal(DecimalType::new(9,2).unwrap())].as_slice()));
        assert_eq!(rows(db.execute("SELECT product,total FROM c ORDER BY id").unwrap()),vec![
            vec![dec(12,3,"2.500"),dec(9,2,"1.50")],
            vec![dec(12,3,"-5.250"),dec(9,2,"-3.25")],
            vec![Value::Null,Value::Null]]);
    }
    #[test]
    fn float_precision_and_double_promotion(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT,f FLOAT,d DOUBLE)").unwrap();
        db.execute("INSERT INTO t VALUES (1,16777216,1.0),(2,NULL,2.0)").unwrap();
        let q="SELECT f+1 AS narrow,f+d AS wide,CAST(f AS DOUBLE)+1 AS promoted FROM t ORDER BY id";
        assert_eq!(rows(db.execute(q).unwrap()),vec![
            vec![Value::float(16777216.0),Value::float(16777217.0),Value::float(16777217.0)],
            vec![Value::Null,Value::Null,Value::Null]]);
    }
    #[test]
    fn filtered_decimal_cast_never_evaluates_excluded_rows(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT,a DECIMAL(8,3))").unwrap();
        db.execute("INSERT INTO t VALUES (1,1.235),(2,99999.999),(3,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT CAST(a AS DECIMAL(4,2)) AS x FROM t WHERE id=1").unwrap()),vec![vec![dec(4,2,"1.24")]]);
        assert!(db.execute("SELECT CAST(a AS DECIMAL(4,2)) FROM t").is_err());
        assert_eq!(rows(db.execute("SELECT TRY_CAST(a AS DECIMAL(4,2)) AS x FROM t ORDER BY id").unwrap()),vec![
            vec![dec(4,2,"1.24")],vec![Value::Null],vec![Value::Null]]);
    }
    #[test]
    fn typed_literal_binding_on_integer_schema_and_precision_limit(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1)").unwrap();
        assert_eq!(rows(db.execute("SELECT CAST(1.5 AS FLOAT)*2 FROM t").unwrap()),vec![vec![Value::float(3.0)]]);
        assert!(db.execute("SELECT CAST(1 AS DECIMAL(38,0))+1 FROM t").is_err());
        assert!(db.execute("SELECT id+0.25 FROM t").is_err());
    }
}


#[cfg(test)]
mod typed_aggregate_sql_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    use crate::numeric::{Decimal,DecimalType};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    fn dec(w:u8,s:u8,text:&str)->Value{
        Value::Decimal(Decimal::parse_exact(DecimalType::new(w,s).unwrap(),text).unwrap())
    }
    #[test]
    fn computed_decimal_aggregates_and_masked_polynomial_sum(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT,a DECIMAL(6,2),b DECIMAL(6,2))").unwrap();
        db.execute("INSERT INTO t VALUES (1,1.00,2.00),(2,2.00,4.00),(3,3.00,6.00),(4,4.00,8.00)").unwrap();
        let q="SELECT SUM(a*b),SUM(a+b),COUNT(a*b),MIN(a*b),MAX(a*b) FROM t WHERE id<>2";
        assert_eq!(rows(db.execute(q).unwrap()),vec![vec![dec(38,4,"52.0000"),
            dec(38,2,"24.00"),Value::Count(3),dec(12,4,"2.0000"),dec(12,4,"32.0000")]]);
        db.execute("CREATE TABLE c AS SELECT SUM(a*b) AS total FROM t").unwrap();
        assert_eq!(db.column_types("c"),Some([LogicalType::Decimal(DecimalType::new(38,4).unwrap())].as_slice()));
        assert_eq!(rows(db.execute("SELECT total FROM c").unwrap()),vec![vec![dec(38,4,"60.0000")]]);
    }
    #[test]
    fn computed_aggregates_group_null_and_empty(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (g BIGINT,a DECIMAL(6,2),b DECIMAL(6,2))").unwrap();
        db.execute("INSERT INTO t VALUES (1,1.00,2.00),(1,NULL,4.00),(2,NULL,NULL)").unwrap();
        let q="SELECT g,SUM(a*b),COUNT(a*b),COUNT(*) FROM t GROUP BY g ORDER BY g";
        assert_eq!(rows(db.execute(q).unwrap()),vec![
            vec![Value::Integer(1),dec(38,4,"2.0000"),Value::Count(1),Value::Count(2)],
            vec![Value::Integer(2),Value::Null,Value::Count(0),Value::Count(1)]]);
        assert_eq!(rows(db.execute("SELECT SUM(a*b),COUNT(a*b),MAX(a*b) FROM t WHERE g=3").unwrap()),
            vec![vec![Value::Null,Value::Count(0),Value::Null]]);
    }
    #[test]
    fn floating_computed_sum_and_ctas_type(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (a FLOAT,b DOUBLE)").unwrap();
        db.execute("INSERT INTO t VALUES (1.25,2.0),(2.0,3.0),(NULL,4.0)").unwrap();
        db.execute("CREATE TABLE s AS SELECT SUM(a*b) AS total FROM t").unwrap();
        assert_eq!(db.column_types("s"),Some([LogicalType::Double].as_slice()));
        assert_eq!(rows(db.execute("SELECT total FROM s").unwrap()),vec![vec![Value::float(8.5)]]);
    }
}


#[cfg(test)]
mod native_avg_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn integer_avg_grouped_and_computed(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (g BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,1),(1,2),(1,NULL),(2,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT g,AVG(v),AVG(v*2),COUNT(v) FROM t GROUP BY g ORDER BY g").unwrap()),
            vec![vec![Value::Integer(1),Value::float(1.5),Value::float(3.0),Value::Count(2)],
            vec![Value::Integer(2),Value::Null,Value::Null,Value::Count(0)]]);
        assert_eq!(rows(db.execute("SELECT AVG(v) FROM t WHERE g=3").unwrap()),vec![vec![Value::Null]]);
    }
    #[test]
    fn decimal_avg_masked_product_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT,a DECIMAL(6,2),b DECIMAL(6,2))").unwrap();
        db.execute("INSERT INTO t VALUES (1,1.00,2.00),(2,2.00,4.00),(3,3.00,6.00),(4,4.00,8.00)").unwrap();
        db.execute("CREATE TABLE s AS SELECT AVG(a*b) AS mean FROM t WHERE id<>2").unwrap();
        assert_eq!(db.column_types("s"),Some([LogicalType::Double].as_slice()));
        assert_eq!(rows(db.execute("SELECT mean FROM s").unwrap()),vec![vec![Value::float(52.0/3.0)]]);
    }
    #[test]
    fn floating_avg_ignores_null_and_retains_nonfinite_semantics(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (a FLOAT,b DOUBLE)").unwrap();
        db.execute("INSERT INTO t VALUES (1.25,2.0),(2.0,3.0),(NULL,4.0)").unwrap();
        assert_eq!(rows(db.execute("SELECT AVG(a*b),AVG(a),AVG(b) FROM t").unwrap()),
            vec![vec![Value::float(4.25),Value::float(1.625),Value::float(3.0)]]);
        db.execute("INSERT INTO t VALUES (NULL,'NaN')").unwrap();
        assert_eq!(rows(db.execute("SELECT AVG(b) FROM t").unwrap()),vec![vec![Value::float(f64::NAN)]]);
    }
    #[test]
    fn avg_unsupported_paths_fail_closed(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (k BIGINT,v VARCHAR)").unwrap();
        for q in ["SELECT AVG(v) FROM t",
            "SELECT AVG(a.k) FROM t AS a LEFT JOIN t AS b ON a.k=b.k LEFT JOIN t AS c ON b.k=c.k GROUP BY a.k","SELECT AVG(*) FROM t"]{
            assert!(db.execute(q).is_err(),"{q}");
        }
        db.execute("INSERT INTO t VALUES (1,'a'),(1,'b'),(3,'c'),(NULL,'d')").unwrap();
        let crate::database::ResultSet::Rows{rows,..}=db.execute("SELECT AVG(DISTINCT k) FROM t").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![crate::database::Value::float(2.0)]]);
    }
}


#[cfg(test)]
mod factorized_avg_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    fn setup()->Database{
        let mut db=Database::default();
        db.execute("CREATE TABLE a (k BIGINT,v BIGINT)").unwrap();
        db.execute("CREATE TABLE b (k BIGINT,w BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,2),(1,4),(1,NULL),(2,9),(3,12),(NULL,15)").unwrap();
        db.execute("INSERT INTO b VALUES (1,3),(1,5),(1,NULL),(2,7),(4,20),(NULL,22)").unwrap();
        db
    }
    #[test]
    fn avg_weighted_by_matching_multiplicity_and_nonnull_count(){
        let mut db=setup();
        let q="SELECT AVG(a.v),AVG(b.w),AVG(a.v*b.w),COUNT(*) FROM a JOIN b ON a.k=b.k";
        assert_eq!(rows(db.execute(q).unwrap()),vec![vec![
            Value::float(27.0/7.0),Value::float(31.0/7.0),Value::float(111.0/5.0),Value::Count(10)]]);
    }
    #[test]
    fn avg_outer_join_and_grouped_null_extension(){
        let mut db=setup();
        let q="SELECT a.k,AVG(a.v),AVG(b.w),AVG(a.v+b.w) FROM a LEFT JOIN b ON a.k=b.k GROUP BY a.k ORDER BY a.k";
        assert_eq!(rows(db.execute(q).unwrap()),vec![
            vec![Value::Integer(1),Value::float(3.0),Value::float(4.0),Value::float(7.0)],
            vec![Value::Integer(2),Value::float(9.0),Value::float(7.0),Value::float(16.0)],
            vec![Value::Integer(3),Value::float(12.0),Value::Null,Value::Null],
            vec![Value::Null,Value::float(15.0),Value::Null,Value::Null]]);
    }
    #[test]
    fn avg_symbolic_ctas_and_empty_input(){
        let mut db=setup();
        db.execute("CREATE TABLE result AS SELECT AVG((a.v+1)*(b.w-1)) AS mean FROM a JOIN b ON a.k=b.k").unwrap();
        assert_eq!(db.column_types("result"),Some([LogicalType::Double].as_slice()));
        assert_eq!(rows(db.execute("SELECT mean FROM result").unwrap()),vec![vec![Value::float(108.0/5.0)]]);
        assert_eq!(rows(db.execute("SELECT AVG(a.v),AVG(a.v*b.w) FROM a JOIN b ON a.k=b.k WHERE a.k=99").unwrap()),
            vec![vec![Value::Null,Value::Null]]);
    }
}

#[cfg(test)]
mod truncate_tests{
    use crate::database::{Database,ResultSet,Value};
    fn count(db:&mut Database,table:&str,expected:u128){
        let ResultSet::Rows{rows,..}=db.execute(&format!("SELECT COUNT(*) FROM {table}")).unwrap()
            else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Count(expected)]]);
    }
    #[test]
    fn truncate_alias_preserves_schema_and_transaction_semantics(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY,n BIGINT DEFAULT 7)").unwrap();
        db.execute("INSERT INTO t(id) VALUES (1),(2)").unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("TRUNCATE TABLE t").unwrap();
        count(&mut db,"t",0);
        db.execute("ROLLBACK").unwrap();
        count(&mut db,"t",2);
        db.execute("TRUNCATE t;").unwrap();
        count(&mut db,"t",0);
        db.execute("INSERT INTO t(id) VALUES (1)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT n FROM t").unwrap()
            else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(7)]]);
        for q in ["TRUNCATE missing","TRUNCATE t WHERE id=1","TRUNCATE t RETURNING *","TRUNCATE t, t"]{
            assert!(db.execute(q).is_err(),"{q}");
        }
        count(&mut db,"t",1);
    }
    #[test]
    fn truncate_preserves_foreign_key_checks(){
        let mut db=Database::default();
        db.execute("CREATE TABLE p (id BIGINT PRIMARY KEY)").unwrap();
        db.execute("CREATE TABLE c (id BIGINT REFERENCES p(id))").unwrap();
        db.execute("INSERT INTO p VALUES (1)").unwrap();
        db.execute("INSERT INTO c VALUES (1)").unwrap();
        assert!(db.execute("TRUNCATE p").is_err());
        count(&mut db,"p",1);
        db.execute("TRUNCATE c").unwrap();
        db.execute("TRUNCATE p").unwrap();
        count(&mut db,"p",0);
        count(&mut db,"c",0);
    }
}

#[cfg(test)]
mod conditional_ddl_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn guarded_ddl_preserves_existing_data_and_transaction_catalog(){
        let mut db=Database::default();
        db.execute("DROP TABLE IF EXISTS t").unwrap();
        db.execute("CREATE TABLE IF NOT EXISTS t (x BIGINT PRIMARY KEY)").unwrap();
        db.execute("INSERT INTO t VALUES (1)").unwrap();
        db.execute("CREATE TABLE IF NOT EXISTS t (other VARCHAR)").unwrap();
        db.execute("CREATE TABLE IF NOT EXISTS t AS SELECT x FROM t").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1)]]);
        db.execute("BEGIN").unwrap();
        db.execute("DROP TABLE IF EXISTS t").unwrap();
        db.execute("CREATE TABLE IF NOT EXISTS t (y BIGINT)").unwrap();
        db.execute("ROLLBACK").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1)]]);
        db.execute("CREATE TABLE IF NOT EXISTS copied AS SELECT x FROM t").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM copied").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1)]]);
        assert!(db.execute("CREATE TABLE t (x BIGINT)").is_err());
        assert!(db.execute("DROP TABLE missing").is_err());
    }
    #[test]
    fn guarded_drop_keeps_foreign_key_checks(){
        let mut db=Database::default();
        db.execute("CREATE TABLE p (id BIGINT PRIMARY KEY)").unwrap();
        db.execute("CREATE TABLE c (id BIGINT REFERENCES p(id))").unwrap();
        assert!(db.execute("DROP TABLE IF EXISTS p").is_err());
        db.execute("DROP TABLE IF EXISTS c").unwrap();
        db.execute("DROP TABLE IF EXISTS p").unwrap();
        db.execute("DROP TABLE IF EXISTS p").unwrap();
    }
}


/// Parse one built-in logical type without admitting statement syntax.
pub(crate) fn parse_type_expression(text:&str)->Result<LogicalType,String>{
    let aliases=std::collections::BTreeMap::new();
    let mut p=Parser{tokens:lex(text)?,at:0,boolean_nodes:0,scalar_nodes:0,values_nodes:0,with_depth:0,aliases:&aliases,having_aggregates:None};
    let ty=p.logical_type()?;
    if p.peek().is_some(){return Err("unexpected type expression token".into());}
    Ok(ty)
}


#[cfg(test)]
mod nested_with_port_tests{
    use super::*;
    #[test]
    fn nested_with_and_materialization_hints_parse(){
        let Statement::Select(q)=parse("WITH a AS NOT MATERIALIZED (WITH b AS MATERIALIZED (SELECT 1 AS x) SELECT x FROM b) SELECT x FROM a").unwrap()else{panic!("select");};
        assert_eq!(q.ctes.len(),1);
        assert_eq!(q.ctes[0].source.ctes.len(),1);
        assert_eq!(q.ctes[0].source.ctes[0].name,"b");
    }
    #[test]
    fn nested_with_depth_is_bounded(){
        let mut sql="SELECT 1 AS x".to_owned();
        for i in 0..17{sql=format!("WITH c{i} AS ({sql}) SELECT x FROM c{i}");}
        assert!(parse(&sql).is_err());
    }
    #[test]
    fn nested_with_catalog_scope_restores_outer_binding(){
        let mut db=crate::database::Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (9)").unwrap();
        let sql="WITH a AS MATERIALIZED (SELECT CAST(1 AS BIGINT) AS x), b AS NOT MATERIALIZED (WITH a AS (SELECT CAST(2 AS BIGINT) AS x) SELECT x FROM a) SELECT a.x AS ax,b.x AS bx FROM a CROSS JOIN b";
        let crate::database::ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![crate::database::Value::Integer(1),crate::database::Value::Integer(2)]]);
        let crate::database::ResultSet::Rows{rows,..}=db.execute("SELECT x FROM a").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![crate::database::Value::Integer(9)]]);
    }
}


#[cfg(test)]
mod values_query_port_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn values_bag_and_compound_precedence(){
        let mut db=Database::default();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"VALUES (2),(1),(2) ORDER BY 1"),vec![vec![i(1)],vec![i(2)],vec![i(2)]]);
        assert_eq!(rows(&mut db,"VALUES (1),(2),(3) EXCEPT VALUES (1),(3)"),vec![vec![i(2)]]);
        assert_eq!(rows(&mut db,"VALUES (1),(2) INTERSECT VALUES (2),(3)"),vec![vec![i(2)]]);
        assert!(db.execute("VALUES (1,2),(3)").is_err());
    }
    #[test]
    fn values_cte_and_recursive_seed(){
        let mut db=Database::default();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"WITH seed(x) AS (VALUES (1),(2)) SELECT x FROM seed ORDER BY x"),vec![vec![i(1)],vec![i(2)]]);
        assert_eq!(rows(&mut db,"WITH RECURSIVE t(x) AS (VALUES (CAST(1 AS BIGINT)),(CAST(2 AS BIGINT)) UNION SELECT CAST(x+2 AS BIGINT) FROM t WHERE x<3) SELECT x FROM t ORDER BY x"),
            [1,2,3,4].into_iter().map(|n|vec![i(n)]).collect::<Vec<_>>());
        assert_eq!(rows(&mut db,"SELECT d.x FROM (VALUES (1),(2)) AS d(x) ORDER BY d.x"),vec![vec![i(1)],vec![i(2)]]);
    }
    #[test]
    fn values_using_key_raw_frontier(){
        let mut db=Database::default();
        assert_eq!(rows(&mut db,"WITH RECURSIVE t(k,v) USING KEY(k) AS (VALUES (CAST(1 AS BIGINT),CAST(1 AS BIGINT)) UNION ALL SELECT k,CAST(v+1 AS BIGINT) FROM t WHERE v<4) SELECT k,v FROM t"),
            vec![vec![Value::Integer(1),Value::Integer(4)]]);
    }
}


#[cfg(test)]
mod table_query_port_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn table_shorthand_in_compounds_and_nested_queries(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (3),(1),(2)").unwrap();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"TABLE a ORDER BY x LIMIT 2"),vec![vec![i(1)],vec![i(2)]]);
        assert_eq!(rows(&mut db,"TABLE a EXCEPT VALUES (CAST(2 AS BIGINT)) ORDER BY 1"),vec![vec![i(1)],vec![i(3)]]);
        assert_eq!(rows(&mut db,"SELECT d.x FROM (TABLE a) d ORDER BY d.x"),vec![vec![i(1)],vec![i(2)],vec![i(3)]]);
        db.execute("CREATE TABLE b AS TABLE a").unwrap();
        db.execute("INSERT INTO b TABLE a").unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM b"),vec![vec![Value::Count(6)]]);
    }
    #[test]
    fn table_shorthand_recursive_consumer(){
        let mut db=Database::default();
        let q="WITH RECURSIVE t(x) AS (VALUES (CAST(1 AS BIGINT)) UNION ALL SELECT CAST(x+1 AS BIGINT) FROM t WHERE x<3) TABLE t ORDER BY x";
        assert_eq!(rows(&mut db,q),[1,2,3].into_iter().map(|n|vec![Value::Integer(n)]).collect::<Vec<_>>());
    }
}


#[cfg(test)]
mod parenthesized_set_operand_port_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn parentheses_control_set_precedence_and_preserve_bags(){
        let mut db=Database::default();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"(VALUES (1),(2) UNION VALUES (3)) INTERSECT VALUES (2),(3) ORDER BY 1"),
            vec![vec![i(2)],vec![i(3)]]);
        assert!(rows(&mut db,"VALUES (1),(2) INTERSECT (VALUES (2),(3) EXCEPT VALUES (2))").is_empty());
        assert_eq!(rows(&mut db,"VALUES (2),(2) INTERSECT ALL (VALUES (2),(2),(2))"),vec![vec![i(2)],vec![i(2)]]);
    }
    #[test]
    fn local_sort_slice_and_nested_scope_do_not_escape_operand(){
        let mut db=Database::default();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"(VALUES (3),(1) ORDER BY 1 LIMIT 1) UNION ALL (VALUES (5),(2) ORDER BY 1 DESC LIMIT 1) ORDER BY 1"),
            vec![vec![i(1)],vec![i(5)]]);
        assert_eq!(rows(&mut db,"VALUES (0) UNION ALL (WITH t(x) AS (VALUES (4),(8)) SELECT x FROM t ORDER BY x LIMIT 1) ORDER BY 1"),
            vec![vec![i(0)],vec![i(4)]]);
        assert!(db.column_types("t").is_none());
        assert_eq!(rows(&mut db,"((VALUES (2),(1))) ORDER BY 1"),vec![vec![i(1)],vec![i(2)]]);
    }
    #[test]
    fn positional_headings_and_error_cleanup(){
        let mut db=Database::default();
        let ResultSet::Rows{columns,rows}=db.execute("(SELECT 1 AS x,2 AS x) UNION ALL SELECT 3 AS y,4 AS z ORDER BY 1").unwrap()else{panic!("rows");};
        assert_eq!(columns,vec!["x","x"]);
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2)],vec![Value::Integer(3),Value::Integer(4)]]);
        assert!(db.execute("VALUES (1) UNION ALL (WITH local(x) AS (VALUES (2)) SELECT absent FROM local)").is_err());
        assert!(db.column_types("local").is_none());
        assert!(db.execute("VALUES (1) UNION ALL (1+2)").is_err());
    }
}


#[cfg(test)]
mod values_independent_budget_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn large_literal_bag_does_not_consume_set_operator_budget(){
        let mut db=Database::default();
        let data=(0..128).map(|i|format!("({})",i%8)).collect::<Vec<_>>().join(",");
        let sql=format!("WITH v(x) AS (VALUES {data} UNION ALL VALUES (7)) SELECT x,COUNT(*) FROM v GROUP BY x ORDER BY x");
        let ResultSet::Rows{rows,..}=db.execute(&sql).unwrap()else{panic!("rows");};
        let expected=(0..8).map(|i|vec![Value::Integer(i),Value::Count(if i==7{17}else{16})]).collect::<Vec<_>>();
        assert_eq!(rows,expected);
    }
    #[test]
    fn scalar_and_explicit_set_guards_remain(){
        let mut db=Database::default();
        let data=vec!["(1)";1025].join(",");
        assert!(db.execute(&format!("VALUES {data}")).is_err());
        let sql=vec!["SELECT 1";34].join(" UNION ALL ");
        assert!(db.execute(&sql).is_err());
    }
}

#[cfg(test)]
mod position_compatibility_tests{
    use crate::database::{Database,ResultSet,Value};

    #[test]
    fn both_position_forms_reuse_instr_character_semantics(){
        let mut db=Database::default();
        db.execute("CREATE TABLE position_test (id BIGINT, s VARCHAR)").unwrap();
        db.execute("INSERT INTO position_test VALUES (1,'ä🦆x'),(2,'abc'),(3,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute(
            "SELECT position('x' IN s),position(s,'x'),instr(s,'x') FROM position_test ORDER BY id"
        ).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(3);3],vec![Value::Integer(0);3],vec![Value::Null;3]]);
    }

    #[test]
    fn position_literals_nested_calls_and_arity(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute(
            "SELECT position('x' IN concat('ab','x')),position('abc',''),position('z' IN 'abc')"
        ).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(3),Value::Integer(1),Value::Integer(0)]]);
        for sql in ["SELECT position('x')","SELECT position('x','y','z')","SELECT position('x' IN)"]{
            assert!(db.execute(sql).is_err());
        }
    }
}

#[cfg(test)]
mod standard_text_syntax_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        rows
    }
    #[test]
    fn substring_keyword_forms_share_native_execution(){
        let mut db=Database::default();
        assert_eq!(
            rows(&mut db,"SELECT substring('ä🦆xyz' FROM 2 FOR 2),substring('abcdef' FROM 4),substring('abcdef' FOR 3),substring('abc' FROM NULL)"),
            rows(&mut db,"SELECT substring('ä🦆xyz',2,2),substring('abcdef',4),substring('abcdef',1,3),substring('abc',NULL)")
        );
        assert!(db.execute("SELECT substring('abc' FROM 1 FOR)").is_err());
        assert!(db.execute("SELECT substring('abc',1,2,3)").is_err());
    }
    #[test]
    fn directional_trim_and_column_arguments(){
        let mut db=Database::default();
        db.execute("CREATE TABLE trim_test (s VARCHAR)").unwrap();
        db.execute("INSERT INTO trim_test VALUES ('xxabxx'),(NULL)").unwrap();
        assert_eq!(
            rows(&mut db,"SELECT trim(LEADING 'x' FROM s),trim(TRAILING 'x' FROM s),trim(BOTH 'x' FROM s),trim('x' FROM s) FROM trim_test"),
            rows(&mut db,"SELECT ltrim(s,'x'),rtrim(s,'x'),trim(s,'x'),trim(s,'x') FROM trim_test")
        );
        assert_eq!(
            rows(&mut db,"SELECT trim(LEADING FROM '  ab  '),trim(TRAILING FROM '  ab  '),trim(BOTH FROM '  ab  ')"),
            rows(&mut db,"SELECT ltrim('  ab  '),rtrim('  ab  '),trim('  ab  ')")
        );
        assert!(db.execute("SELECT trim(LEADING 'x' FROM)").is_err());
    }
}

#[cfg(test)]
mod scalar_text_predicate_compatibility_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        rows
    }
    #[test]
    fn scalar_text_predicates_accept_literals_and_expressions(){
        let mut db=Database::default();
        assert_eq!(rows(&mut db,"SELECT prefix('ä🦆x','ä'),suffix('ä🦆x','x'),contains(concat('ab','c'),'bc'),prefix('abc','z'),suffix('abc',NULL)"),
            vec![vec![Value::Boolean(true),Value::Boolean(true),Value::Boolean(true),Value::Boolean(false),Value::Null]]);
        assert_eq!(rows(&mut db,"SELECT prefix('abc','a') AND NOT suffix('abc','z')"),vec![vec![Value::Boolean(true)]]);
    }
    #[test]
    fn column_patterns_preserve_fast_path_and_aliases(){
        let mut db=Database::default();
        db.execute("CREATE TABLE prefix_test (id BIGINT, s VARCHAR, needle VARCHAR)").unwrap();
        db.execute("INSERT INTO prefix_test VALUES (1,'abc','ab'),(2,'xyz','ab'),(3,NULL,'ab')").unwrap();
        assert_eq!(rows(&mut db,"SELECT prefix(s,needle),starts_with(s,'a'),ends_with(s,'c') FROM prefix_test ORDER BY id"),
            vec![vec![Value::Boolean(true);3],vec![Value::Boolean(false);3],vec![Value::Null;3]]);
        assert_eq!(rows(&mut db,"SELECT id FROM prefix_test WHERE prefix(s,'a') AND suffix(s,'c')"),vec![vec![Value::Integer(1)]]);
    }
}

#[cfg(test)]
mod explicit_like_escape_compatibility_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn escape_functions_share_exact_pattern_execution(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute(
            "SELECT like_escape('a_b','a!_b','!'),ilike_escape('AbC','a%c','!'),not_like_escape('abc','a!_c','!'),not_ilike_escape('AbC','a%c','!'),like_escape('x',NULL,'!')"
        ).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Boolean(true),Value::Boolean(true),Value::Boolean(true),Value::Boolean(false),Value::Null]]);
        assert!(db.execute("SELECT like_escape('x','x')").is_err());
        assert!(db.execute("SELECT ilike_escape('x','x','!!')").is_err());
    }
}

#[cfg(test)]
mod path_function_compatibility_tests{
    use crate::database::{Database,ResultSet,Value};
    use std::sync::Arc;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        rows
    }
    fn t(s:&str)->Value{Value::Text(Arc::from(s))}
    #[test]
    fn documented_path_functions_and_overloads(){
        let mut db=Database::default();
        assert_eq!(rows(&mut db,"SELECT parse_dirname('path/to/file.csv','system'),parse_dirpath('path/to/file.csv','forward_slash'),parse_filename('path/to/file.csv'),parse_filename('path/to/file.csv',true,'forward_slash'),parse_filename('path/to/file.csv','forward_slash')"),
            vec![vec![t("path"),t("path/to"),t("file.csv"),t("file"),t("file.csv")]]);
        assert_eq!(rows(&mut db,"SELECT parse_path('path/to/file.csv')"),
            vec![vec![Value::TextList(vec![Some(Arc::from("path")),Some(Arc::from("to")),Some(Arc::from("file.csv"))].into())]]);
    }
    #[test]
    fn path_columns_and_nullable_options(){
        let mut db=Database::default();
        db.execute("CREATE TABLE paths (id BIGINT, p VARCHAR, trim_ext BOOLEAN)").unwrap();
        db.execute("INSERT INTO paths VALUES (1,'a/ä.txt',true),(2,'b/duck.csv',false),(3,NULL,true),(4,'x.txt',NULL)").unwrap();
        assert_eq!(rows(&mut db,"SELECT parse_filename(p,trim_ext) FROM paths ORDER BY id"),vec![vec![t("ä")],vec![t("duck.csv")],vec![Value::Null],vec![Value::Null]]);
        assert!(db.execute("SELECT parse_path('a/b','invalid')").is_err());
    }
}

#[cfg(test)]
mod named_arithmetic_compatibility_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        rows
    }
    #[test]
    fn arithmetic_names_lower_to_the_same_typed_operators(){
        let mut db=Database::default();
        assert_eq!(rows(&mut db,"SELECT add(2,3),subtract(2,3),multiply(2,3),add(2,multiply(3,4)),multiply(2,NULL)"),
            rows(&mut db,"SELECT 2+3,2-3,2*3,2+3*4,2*NULL"));
        db.execute("CREATE TABLE arithmetic_test(id BIGINT, a DECIMAL(12,2), b DECIMAL(12,2))").unwrap();
        db.execute("INSERT INTO arithmetic_test VALUES (1,1.25,2.50),(2,NULL,3.00)").unwrap();
        assert_eq!(rows(&mut db,"SELECT add(a,b),subtract(a,b),multiply(a,b) FROM arithmetic_test ORDER BY id"),
            rows(&mut db,"SELECT a+b,a-b,a*b FROM arithmetic_test ORDER BY id"));
        for sql in ["SELECT add(1)","SELECT subtract(1,2,3)","SELECT multiply()"]{
            assert!(db.execute(sql).is_err());
        }
    }
}

#[cfg(test)]
mod named_calendar_parts_sql_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn iso_week_and_clock_aliases(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT year(DATE '2021-01-01'),isoyear(DATE '2021-01-01'),weekofyear(DATE '2021-01-01'),yearweek(DATE '2021-01-01'),dayofweek(DATE '2021-01-01'),weekday(DATE '2021-01-01'),isodow(DATE '2021-01-01'),dayofyear(DATE '2020-12-31'),month(DATE '2021-01-01'),quarter(DATE '2021-01-01'),dayofmonth(DATE '2021-01-01'),hour(TIME '12:34:56.123456'),minute(TIME '12:34:56.123456'),second(TIME '12:34:56.123456'),millisecond(TIME '12:34:56.123456'),microsecond(TIME '12:34:56.123456')").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![2021,2020,53,202053,5,5,5,366,1,1,1,12,34,56,56123,56123456].into_iter().map(Value::Integer).collect::<Vec<_>>()]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT year(NULL::DATE),dayofweek(DATE 'infinity')").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Null;2]]);
        assert!(db.execute("SELECT year(DATE '2020-01-01',DATE '2021-01-01')").is_err());
    }
}


#[cfg(test)]
mod sql_comment_compatibility_tests{
    use super::{lex,Token};
    use crate::database::{Database,ResultSet,Value};

    #[test]
    fn line_comments_and_nested_block_comments_are_whitespace(){
        let plain=lex("SELECT 1 + 2;").unwrap();
        assert_eq!(lex("-- header\r\nSELECT/* outer /* nested */ tail */1 + -- inline\n2; -- eof").unwrap(),plain);
        assert_eq!(lex("SELECT -- comment\r1 + 2;").unwrap(),plain);
        assert!(lex("/* outer /* inner */").is_err());
        assert!(lex("SELECT 1 /*").is_err());
        assert!(lex("-- comment only").unwrap().is_empty());
    }

    #[test]
    fn comment_markers_in_literals_and_operators_are_preserved(){
        assert_eq!(lex("'-- /* */'").unwrap(),vec![Token::Text("-- /* */".into())]);
        assert_eq!(lex("8//2").unwrap(),vec![Token::Int(8),Token::IntSlash,Token::Int(2)]);
        assert_eq!(lex("8/2").unwrap(),vec![Token::Int(8),Token::Slash,Token::Int(2)]);
        assert_eq!(lex("1- -2").unwrap(),vec![Token::Int(1),Token::Minus,Token::Minus,Token::Int(2)]);
        assert_eq!(lex("foo/**/bar").unwrap(),vec![Token::Word("foo".into()),Token::Word("bar".into())]);
    }

    #[test]
    fn comments_work_in_ddl_dml_and_ctes_without_hiding_invalid_trailing_sql(){
        let mut db=Database::default();
        db.execute("/* setup */ CREATE TABLE comment_test (id BIGINT, v VARCHAR); -- tail").unwrap();
        db.execute("INSERT INTO comment_test VALUES (1,'/* literal */'), -- row\n(2,'-- literal')").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("WITH q AS (SELECT id FROM comment_test /* inner */ WHERE id=2) SELECT id FROM q; -- tail").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2)]]);
        assert!(db.execute("SELECT id FROM comment_test; /* closed */ DELETE FROM comment_test").is_err());
        assert!(db.execute("DELETE FROM comment_test /* unclosed").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT id FROM comment_test ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1)],vec![Value::Integer(2)]]);
    }
}


#[cfg(test)]
mod quoted_identifier_compatibility_tests{
    use super::{lex,render_tokens,Token};
    use crate::database::{Database,ResultSet,Value};

    #[test]
    fn quoted_identifiers_do_not_become_keywords_or_literals(){
        let tokens=lex(r#"SELECT "NULL", "Select", 'select' FROM "T";"#).unwrap();
        assert_eq!(tokens[1],Token::QuotedIdent("null".into()));
        assert_eq!(tokens[3],Token::QuotedIdent("select".into()));
        assert_eq!(tokens[5],Token::Text("select".into()));
        assert_eq!(lex(&render_tokens(&tokens)).unwrap(),tokens);
        for bad in [r#""""#,"\"unclosed","\"a\0b\""]{
            assert!(lex(bad).is_err());
        }
    }

    #[test]
    fn quoted_catalog_names_case_fold_and_reserved_columns_bind(){
        let mut db=Database::default();
        db.execute(r#"CREATE TABLE "QuotedTable" ("NULL" BIGINT, "Select" BIGINT)"#).unwrap();
        db.execute(r#"INSERT INTO quotedtable ("null","select") VALUES (4,7)"#).unwrap();
        let ResultSet::Rows{rows,..}=db.execute(r#"SELECT "Q"."NULL", "Q"."Select" FROM "QUOTEDTABLE" "Q" WHERE "Q"."Select"=7"#).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(4),Value::Integer(7)]]);
        assert!(db.execute(r#"CREATE TABLE "quotedtable" (x BIGINT)"#).is_err());
    }

    #[test]
    fn quoted_subquery_identifiers_survive_canonical_capture(){
        let mut db=Database::default();
        db.execute(r#"CREATE TABLE "T" ("ID" BIGINT)"#).unwrap();
        db.execute("INSERT INTO t VALUES (8)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute(r#"SELECT "Q"."ID" FROM (SELECT "ID" FROM "T") "Q""#).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(8)]]);
    }
}


#[cfg(test)]
mod extended_identifier_compatibility_tests{
    use super::{lex,render_tokens};
    use crate::database::{Database,ResultSet,Value};

    #[test]
    fn escaped_quotes_unicode_spaces_and_keyword_names_round_trip(){
        let tokens=lex(r#"SELECT "A""B", "Größe", "9 x", "semi;colon" FROM "My Table""#).unwrap();
        assert_eq!(lex(&render_tokens(&tokens)).unwrap(),tokens);
        let mut db=Database::default();
        db.execute(r#"CREATE TABLE "My Table" ("A""B" BIGINT, "Größe" BIGINT, "9 x" BIGINT)"#).unwrap();
        db.execute(r#"INSERT INTO "my table" VALUES (1,2,3)"#).unwrap();
        let ResultSet::Rows{rows,..}=db.execute(r#"SELECT "A""B","größe","9 x" FROM "MY TABLE""#).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2),Value::Integer(3)]]);
    }

    #[test]
    fn quoted_names_survive_cte_and_ctas(){
        let mut db=Database::default();
        db.execute(r#"CREATE TABLE "source table" ("source value" BIGINT)"#).unwrap();
        db.execute(r#"INSERT INTO "source table" VALUES (9)"#).unwrap();
        db.execute(r#"CREATE TABLE "copy table" AS SELECT "source value" AS "new value" FROM "source table""#).unwrap();
        let ResultSet::Rows{rows,..}=db.execute(r#"WITH "cte name" ("cte column") AS (SELECT "new value" FROM "copy table") SELECT "cte column" FROM "cte name""#).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(9)]]);
        db.execute(r#"CREATE TABLE "recurring.hidden" (x BIGINT)"#).unwrap();
    }
}


#[cfg(test)]
mod identifier_namespace_tests{
    use super::{lex,render_tokens,Token,recurring_name};
    use crate::database::{Database,ResultSet,Value};

    #[test]
    fn unicode_unquoted_names_use_ascii_only_case_folding(){
        let tokens=lex("SELECT Größe, grÖße, 名称, x$1 FROM Daten").unwrap();
        assert_eq!(tokens[1],Token::Word("größe".into()));
        assert_eq!(tokens[3],Token::Word("grÖße".into()));
        assert_eq!(lex(&render_tokens(&tokens)).unwrap(),tokens);
        let mut db=Database::default();
        db.execute("CREATE TABLE Daten (Größe BIGINT, grÖße BIGINT, 名称 BIGINT, x$1 BIGINT)").unwrap();
        db.execute("INSERT INTO daten VALUES (1,2,3,4)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT größe,grÖße,名称,x$1 FROM DATEN").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2),Value::Integer(3),Value::Integer(4)]]);
    }

    #[test]
    fn quoted_dot_names_do_not_collide_with_derived_scopes_or_recurring_names(){
        let mut db=Database::default();
        db.execute(r#"CREATE TABLE ".derived" (".scalar_unit" BIGINT, "a.b" BIGINT)"#).unwrap();
        db.execute(r#"INSERT INTO ".derived" VALUES (5,8)"#).unwrap();
        db.execute(r#"CREATE TABLE "recurring.q" (x BIGINT)"#).unwrap();
        db.execute(r#"INSERT INTO "recurring.q" VALUES (13)"#).unwrap();
        let ResultSet::Rows{rows,..}=db.execute(r#"SELECT d.".scalar_unit",d."a.b" FROM (SELECT * FROM ".derived") AS d"#).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(5),Value::Integer(8)]]);
        let ResultSet::Rows{rows,..}=db.execute(r#"SELECT x FROM "recurring.q""#).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(13)]]);
        assert!(db.execute("SELECT x FROM recurring.q").is_err());
        assert!(lex(&format!("\"{}\"",recurring_name("q"))).is_err());
    }
}


#[cfg(test)]
mod default_schema_mutation_tests{
    use crate::database::{Database,ResultSet,Value};

    #[test]
    fn qualified_mutations_share_the_default_catalog_and_preserve_quoted_dots(){
        let mut db=Database::default();
        db.execute("CREATE TABLE main.t (id BIGINT, v BIGINT)").unwrap();
        db.execute(r#"CREATE TABLE "main.t" (id BIGINT)"#).unwrap();
        db.execute("INSERT INTO main.t VALUES (1,2),(2,3)").unwrap();
        db.execute(r#"INSERT INTO "main.t" VALUES (99)"#).unwrap();
        db.execute("UPDATE main.t SET v=8 WHERE id=1").unwrap();
        db.execute("DELETE FROM main.t WHERE id=2").unwrap();
        db.execute("ALTER TABLE main.t ADD COLUMN z BIGINT DEFAULT 5").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,v,z FROM t").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(8),Value::Integer(5)]]);
        assert!(db.execute("CREATE TABLE t(x BIGINT)").is_err());
        assert!(db.execute("CREATE TABLE other.t(x BIGINT)").is_err());
        assert!(db.execute("INSERT INTO db.main.t VALUES (1,2,3)").is_err());
        db.execute("TRUNCATE TABLE main.t").unwrap();
        db.execute("DROP TABLE main.t").unwrap();
        let ResultSet::Rows{rows,..}=db.execute(r#"SELECT id FROM "main.t""#).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(99)]]);
    }

    #[test]
    fn qualified_named_types_and_foreign_keys_bind_to_the_same_objects(){
        let mut db=Database::default();
        db.execute("CREATE TYPE main.mood AS ENUM('a','b')").unwrap();
        db.execute("CREATE TABLE main.parent(id BIGINT PRIMARY KEY)").unwrap();
        db.execute("CREATE TABLE main.child(id BIGINT REFERENCES main.parent(id), m main.mood)").unwrap();
        db.execute("INSERT INTO main.parent VALUES (1)").unwrap();
        db.execute("INSERT INTO main.child VALUES (1,'a')").unwrap();
        assert!(db.execute("INSERT INTO main.child VALUES (2,'b')").is_err());
        assert!(db.execute("DROP TABLE main.parent").is_err());
        db.execute("DROP TABLE main.child").unwrap();
        db.execute("DROP TABLE main.parent").unwrap();
        db.execute("DROP TYPE main.mood").unwrap();
    }
}


#[cfg(test)]
mod qualified_base_read_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn qualified_reads_bypass_cte_shadowing_and_preserve_dotted_names(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7)").unwrap();
        db.execute(r#"CREATE TABLE "main.t"(id BIGINT)"#).unwrap();
        db.execute(r#"INSERT INTO "main.t" VALUES (19)"#).unwrap();
        assert_eq!(rows(&mut db,"TABLE main.t"),vec![vec![Value::Integer(7)]]);
        assert_eq!(rows(&mut db,"WITH t AS (SELECT CAST(3 AS BIGINT) AS id) SELECT a.id,b.id FROM t a CROSS JOIN main.t b"),
            vec![vec![Value::Integer(3),Value::Integer(7)]]);
        assert_eq!(rows(&mut db,r#"SELECT id FROM "main.t""#),vec![vec![Value::Integer(19)]]);
        assert!(db.execute("WITH missing AS (SELECT 1 AS id) SELECT id FROM main.missing").is_err());
        assert_eq!(rows(&mut db,"SELECT id FROM main.t"),vec![vec![Value::Integer(7)]]);
    }
    #[test]
    fn qualified_sources_survive_nested_queries_and_typed_mutations(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7)").unwrap();
        db.execute("CREATE TABLE main.copied AS WITH t AS (SELECT CAST(3 AS BIGINT) AS id) SELECT d.id FROM (SELECT id FROM main.t) d").unwrap();
        db.execute("INSERT INTO main.copied SELECT id FROM main.t").unwrap();
        assert_eq!(rows(&mut db,"SELECT id FROM main.copied ORDER BY id"),vec![vec![Value::Integer(7)];2]);
        assert!(db.execute("WITH t AS (SELECT 1 AS id) SELECT absent FROM main.t").is_err());
        db.execute("DROP TABLE t").unwrap();
        assert!(db.execute("SELECT id FROM main.t").is_err());
    }
}
||c>=0x80)
        .count();
    let word=&sql.as_bytes()[..first];
    if !word.eq_ignore_ascii_case(b"checkpoint")&&!word.eq_ignore_ascii_case(b"force"){return Ok(None);}
    let mut tokens=lex(sql)?;
    if tokens.last()==Some(&Token::Semi){tokens.pop();}
    match tokens.as_slice(){
        [Token::Word(w)] if w=="checkpoint"=>Ok(Some(false)),
        [Token::Word(a),Token::Word(b)] if a=="force"&&b=="checkpoint"=>Ok(Some(true)),
        _=>Err("expected CHECKPOINT or FORCE CHECKPOINT for the default database".into()),
    }
}

fn lex(sql:&str)->Result<Vec<Token>,String> {
    if sql.len()>1_048_576 {return Err("statement too large".into());}
    let b=sql.as_bytes();let mut i=0;let mut out=Vec::new();
    while i<b.len() {
        let c=b[i];if c.is_ascii_whitespace(){i+=1;continue;}
        // SQL comments are whitespace, not tokens. Recognize them only at
        // token boundaries; quoted string contents are consumed separately.
        if c==b'-' && b.get(i+1)==Some(&b'-'){
            i+=2;
            while i<b.len() && !matches!(b[i],b'\n'|b'\r'){i+=1;}
            continue;
        }
        if c==b'/' && b.get(i+1)==Some(&b'*'){
            let start=i;
            i+=2;
            let mut depth=1usize;
            while i<b.len() && depth!=0{
                match (b[i],b.get(i+1).copied()){
                    (b'/',Some(b'*'))=>{depth+=1;i+=2;}
                    (b'*',Some(b'/'))=>{depth-=1;i+=2;}
                    _=>i+=1,
                }
            }
            if depth!=0{return Err(format!("unterminated SQL block comment at byte {start}"));}
            continue;
        }
        let start=i;i+=1;
        let t=match c {
            b'a'..=b'z'|b'A'..=b'Z'|b'_'|0x80..=0xff=>{
                while i<b.len() && (b[i].is_ascii_alphanumeric()||b[i]==b'_'||b[i]==b'$'||b[i]>=0x80){i+=1;}
                let name=sql[start..i].to_ascii_lowercase();
                if !catalog_identifier(&name){return Err("invalid unquoted identifier".into());}
                Token::Word(name)
            }
            b'0'..=b'9'=>{
                while i<b.len() && b[i].is_ascii_digit(){i+=1;}
                let mut real=false;
                if b.get(i)==Some(&b'.'){
                    real=true;i+=1;
                    while i<b.len()&&b[i].is_ascii_digit(){i+=1;}
                }
                if matches!(b.get(i),Some(b'e'|b'E')){
                    real=true;i+=1;
                    if matches!(b.get(i),Some(b'+'|b'-')){i+=1;}
                    let exp=i;while i<b.len()&&b[i].is_ascii_digit(){i+=1;}
                    if exp==i{return Err("invalid real exponent".into());}
                }
                if real{Token::Real(sql[start..i].to_owned())}
                else{Token::Int(sql[start..i].parse().map_err(|_|"integer literal out of range")?)}
            }
            b'"'=>{
                let mut value=Vec::new();
                loop{
                    let Some(&c)=b.get(i)else{return Err("unterminated quoted identifier".into());};
                    i+=1;
                    if c==b'"'{
                        if b.get(i)==Some(&b'"'){value.push(c);i+=1;}
                        else{break;}
                    }else{value.push(c);}
                }
                let name=String::from_utf8(value).map_err(|_|"invalid identifier UTF-8")?.to_ascii_lowercase();
                if !catalog_identifier(&name){return Err("invalid or reserved quoted identifier".into());}
                Token::QuotedIdent(name)
            }
            b'\''=>{
                let mut value=Vec::new();
                loop{
                    let Some(&c)=b.get(i)else{return Err("unterminated string literal".into());};
                    i+=1;
                    if c==b'\''{
                        if b.get(i)==Some(&b'\''){value.push(c);i+=1;}
                        else{break;}
                    }else{value.push(c);}
                }
                Token::Text(String::from_utf8(value).map_err(|_|"invalid UTF-8 literal")?)
            }
            b'.' if b.get(i).is_some_and(|v|v.is_ascii_digit())=>{
                while i<b.len()&&b[i].is_ascii_digit(){i+=1;}
                if matches!(b.get(i),Some(b'e'|b'E')){
                    i+=1;if matches!(b.get(i),Some(b'+'|b'-')){i+=1;}
                    let exp=i;while i<b.len()&&b[i].is_ascii_digit(){i+=1;}
                    if exp==i{return Err("invalid real exponent".into());}
                }
                Token::Real(sql[start..i].to_owned())
            }
            b'-' if b.get(i)==Some(&b'>')=>{
                i+=1;let text=b.get(i)==Some(&b'>');if text{i+=1;}Token::JsonArrow(text)
            }
            b'+'=>Token::Plus,b'-'=>Token::Minus,
            b'|' if b.get(i)==Some(&b'|')=>{i+=1;Token::Concat},
            b'&'=>Token::BitOp(crate::list::Function::BitwiseAnd),
            b'|'=>Token::BitOp(crate::list::Function::BitwiseOr),
            b'~'=>Token::BitOp(crate::list::Function::BitwiseNot),
            b'<' if b.get(i)==Some(&b'<')=>{i+=1;Token::BitOp(crate::list::Function::BitShiftLeft)},
            b'>' if b.get(i)==Some(&b'>')=>{i+=1;Token::BitOp(crate::list::Function::BitShiftRight)},
            b'('=>Token::L,b')'=>Token::R,b'['=>Token::LB,b']'=>Token::RB,b','=>Token::Comma,b'.'=>Token::Dot,
            b'*' if b.get(i)==Some(&b'*')=>{i+=1;Token::Power},
            b'/' if b.get(i)==Some(&b'/')=>{i+=1;Token::IntSlash},
            b'/'=>Token::Slash,b'%'=>Token::Percent,b'^'=>Token::Power,
            b'*'=>Token::Star,b';'=>Token::Semi,b':'=>Token::Colon,b'='=>Token::Op(Compare::Eq),
            b'<'|b'>'|b'!'=>Token::Op(match(c,b.get(i).copied()){
                (b'<',Some(b'='))=>{i+=1;Compare::Le}
                (b'>',Some(b'='))=>{i+=1;Compare::Ge}
                (b'<',Some(b'>'))|(b'!',Some(b'='))=>{i+=1;Compare::Ne}
                (b'<',_)=>Compare::Lt,(b'>',_)=>Compare::Gt,
                _=>return Err("invalid comparison".into()),
            }),
            _=>return Err(format!("unsupported SQL character at byte {start}")),
        };out.push(t);
        if out.len()>200_000{return Err("too many SQL tokens".into());}
    }Ok(out)
}
pub(crate) const MAX_CHECKS:usize=32;
pub(crate) const MAX_CHECK_BYTES:usize=4096;

// Persist only canonical admitted tokens, never a statement fragment
// that could escape the expression grammar during recovery.
fn render_tokens(tokens:&[Token])->String{
    tokens.iter().map(|t|match t{
        Token::Word(w)=>w.clone(),Token::QuotedIdent(w)=>format!("\"{}\"",w.replace('"',"\"\"")),Token::Text(s)=>format!("'{}'",s.replace('\'',"''")),
        Token::Int(n)=>n.to_string(),Token::Real(n)=>n.clone(),
        Token::Plus=>"+".into(),Token::Minus=>"-".into(),Token::Concat=>"||".into(),Token::JsonArrow(text)=>if *text{"->>".into()}else{"->".into()},Token::BitOp(f)=>f.name().into(),Token::LB=>"[".into(),Token::RB=>"]".into(),Token::L=>"(".into(),Token::R=>")".into(),
        Token::Comma=>",".into(),Token::Dot=>".".into(),Token::Star=>"*".into(),Token::Slash=>"/".into(),Token::IntSlash=>"//".into(),Token::Percent=>"%".into(),Token::Power=>"^".into(),Token::Semi=>";".into(),Token::Colon=>":".into(),
        Token::Op(op)=>match op{Compare::Eq=>"=",Compare::Ne=>"<>",Compare::Lt=>"<",
            Compare::Le=>"<=",Compare::Gt=>">",Compare::Ge=>">="}.into(),
    }).collect::<Vec<_>>().join(" ")
}
pub(crate) fn parse_check(source:&str)->Result<Condition,String>{
    if source.len()>MAX_CHECK_BYTES{return Err("CHECK expression length limit".into());}
    let aliases=std::collections::BTreeMap::new();
    let mut p=Parser{tokens:lex(source)?,at:0,boolean_nodes:0,scalar_nodes:0,values_nodes:0,with_depth:0,aliases:&aliases,having_aggregates:None};
    let c=p.disjunction(0)?;
    if p.peek().is_some(){return Err("unexpected CHECK expression token".into());}
    Ok(c)
}
pub(crate) fn check_columns(c:&Condition,out:&mut std::collections::BTreeSet<String>)->Result<(),String>{
    let n=match c{
        Condition::Compare(n,..)|Condition::RealCompare(n,..)|Condition::TextCompare(n,..)|Condition::IsNull(n)|Condition::Truth(n)=>n,
        Condition::Regex(s)=>&s.column,Condition::Pattern(s)=>&s.column,
        Condition::And(a,b)|Condition::Or(a,b)=>{
            check_columns(a,out)?;return check_columns(b,out);
        }
        Condition::Not(a)=>return check_columns(a,out),
        Condition::SubqueryExists(_)|Condition::SubqueryCompare(..)|Condition::ColumnCompare(..)|Condition::Constant(_)=>return Err("subquery in CHECK unsupported".into()),
    };
    if n.qualifier.is_some(){return Err("qualified CHECK column not supported".into());}
    out.insert(n.column.clone());Ok(())
}
#[derive(Clone,Copy)]
enum QueryHead{Select,Values,Table,Grouped}
struct Parser<'a> {tokens:Vec<Token>,at:usize,boolean_nodes:usize,scalar_nodes:usize,values_nodes:usize,with_depth:usize,aliases:&'a std::collections::BTreeMap<String,LogicalType>,having_aggregates:Option<Vec<(String,Item,bool)>>}
impl Parser<'_> {
    fn peek(&self)->Option<&Token>{self.tokens.get(self.at)}
    fn next(&mut self)->Option<Token>{let t=self.peek()?.clone();self.at+=1;Some(t)}
    fn take(&mut self,t:Token)->bool{if self.peek()==Some(&t){self.at+=1;true}else{false}}
    fn eat(&mut self,w:&str)->bool{
        if matches!(self.peek(),Some(Token::Word(s)) if s==w){self.at+=1;true}else{false}
    }
    fn expect(&mut self,t:Token)->Result<(),String>{
        if self.take(t.clone()){Ok(())}else{Err(format!("expected {t:?} at token {}",self.at))}
    }
    fn word(&mut self,w:&str)->Result<(),String>{
        if self.eat(w){Ok(())}else{Err(format!("expected {w} at token {}",self.at))}
    }
    fn ident(&mut self)->Result<String,String>{
        match self.next(){Some(Token::Word(w)|Token::QuotedIdent(w))=>Ok(w),_=>Err("expected identifier".into())}
    }
    // The persistent catalog currently has one schema, main. Mutation
    // targets never bind to statement-local CTEs. Keep qualified
    // relation reads separate until the lexical binder supports them.
    fn base_object_name(&mut self)->Result<String,String>{
        let first=self.ident()?;
        if !self.take(Token::Dot){return Ok(first);}
        if first!="main"{return Err("unknown or unsupported schema".into());}
        let name=self.ident()?;
        if self.peek()==Some(&Token::Dot){return Err("catalog-qualified object names not yet supported".into());}
        Ok(name)
    }
    fn name(&mut self)->Result<Name,String>{
        let first=self.ident()?;
        if self.take(Token::Dot){Ok(Name{qualifier:Some(first),column:self.ident()?})}
        else{Ok(Name{qualifier:None,column:first})}
    }
    fn literal(&mut self)->Result<Option<Integer>,String>{
        if self.eat("null"){return Ok(None);}
        if self.eat("true"){return Ok(Some(Integer::Signed(1)));}
        if self.eat("false"){return Ok(Some(Integer::Signed(0)));}
        let negative=self.take(Token::Minus);
        if !negative{self.take(Token::Plus);}
        match self.next(){
            Some(Token::Int(n))=>{
                if negative{
                    if n>(1u128<<127){return Err("negative integer literal out of range".into());}
                    Ok(Some(Integer::Signed(if n==(1u128<<127){i128::MIN}else{-(n as i128)})))
                }else{Ok(Some(Integer::Unsigned(n)))}
            }
            _=>Err("expected integer or NULL".into()),
        }
    }
    fn real_literal(&mut self)->Option<String>{
        let saved=self.at;let negative=self.take(Token::Minus);
        if !negative{self.take(Token::Plus);}
        if let Some(Token::Real(n))=self.peek(){
            let n=if negative{format!("-{n}")}else{n.clone()};
            self.at+=1;Some(n)
        }else{self.at=saved;None}
    }
    fn sequence_literal(&mut self)->Result<(String,LogicalType),String>{
        self.expect(Token::LB)?;
        let mut fields=Vec::<String>::new();
        let mut has_int=false;let mut has_real=false;let mut has_text=false;let mut has_bool=false;
        if !self.take(Token::RB){
            loop{
                if fields.len()>=crate::list::MAX_ELEMENTS{return Err("LIST element limit".into());}
                let value=if self.eat("null"){"NULL".into()}
                else if self.eat("true"){has_bool=true;"true".into()}
                else if self.eat("false"){has_bool=true;"false".into()}
                else if matches!(self.peek(),Some(Token::Text(_))){
                    has_text=true;format!("'{}'",self.text_literal()?.replace('\'',"''"))
                }else if let Some(real)=self.real_literal(){has_real=true;real}
                else{
                    if matches!(self.peek(),Some(Token::Word(_))){return Err("unsupported LIST element literal".into());}
                    has_int=true;
                    self.literal()?.ok_or("expected numeric LIST element")?.to_string()
                };
                if u8::from(has_int||has_real)+u8::from(has_text)+u8::from(has_bool)>1{
                    return Err("mixed LIST literal types not yet supported".into());
                }
                fields.push(value);
                if self.take(Token::RB){break;}
                self.expect(Token::Comma)?;
            }
        }
        let ty=if has_real{LogicalType::DoubleList}else if has_text{LogicalType::TextList}
            else if has_bool{LogicalType::BoolList}else{LogicalType::BigIntList};
        Ok((format!("[{}]",fields.join(", ")),ty))
    }
    fn input(&mut self)->Result<Option<Input>,String>{
        if self.peek()==Some(&Token::LB){return Ok(Some(Input::Text(self.sequence_literal()?.0)));}
        if let Some(n)=self.real_literal(){return Ok(Some(Input::Real(n)));}
        if matches!(self.peek(),Some(Token::Text(_))){
            let Some(Token::Text(s))=self.next()else{unreachable!()};
            return Ok(Some(Input::Text(s)));
        }
        Ok(self.literal()?.map(Input::Number))
    }
    // DEFAULT is not NULL: the target binder resolves the current
    // column default only after the explicit target order is known.
    fn conflict_action(&mut self,prefix:ConflictAction)->Result<ConflictAction,String>{
        if !self.eat("on"){return Ok(prefix);}
        if prefix.handles_conflict(){return Err("duplicate INSERT conflict action".into());}
        self.word("conflict")?;
        let columns=if self.peek()==Some(&Token::L){Some(self.key_columns(false)?.columns)}else{None};
        self.word("do")?;
        if self.eat("nothing"){return Ok(ConflictAction::Ignore(columns));}
        self.word("update")?;self.word("set")?;
        let mut assignments=Vec::new();
        loop{
            if assignments.len()>=256{return Err("UPSERT assignment limit".into());}
            let column=self.ident()?;self.expect(Token::Op(Compare::Eq))?;
            let value=if self.eat("excluded"){
                self.expect(Token::Dot)?;UpsertValue::Excluded(self.ident()?)
            }else if self.eat("default"){UpsertValue::Default}
            else{UpsertValue::Literal(self.input()?)};
            assignments.push((column,value));
            if !self.take(Token::Comma){break;}
        }
        Ok(ConflictAction::Update(columns,assignments))
    }
    fn foreign_reference(&mut self,columns:Vec<String>)->Result<ForeignSpec,String>{
        let parent=self.base_object_name()?;
        // Explicit parent columns are required in this admitted subset.
        let referenced=self.key_columns(false)?.columns;
        if columns.len()!=referenced.len(){return Err("foreign key width mismatch".into());}
        Ok(ForeignSpec{columns,parent,referenced})
    }
    fn key_kind(&mut self)->Result<Option<bool>,String>{
        if self.eat("primary"){self.word("key")?;Ok(Some(true))}
        else if self.eat("unique"){Ok(Some(false))}
        else{Ok(None)}
    }
    fn key_columns(&mut self,primary:bool)->Result<KeySpec,String>{
        self.expect(Token::L)?;
        let mut columns=vec![self.ident()?];
        while self.take(Token::Comma){
            if columns.len()>=MAX_KEY_COLUMNS{return Err("key column limit".into());}
            columns.push(self.ident()?);
        }
        self.expect(Token::R)?;Ok(KeySpec{columns,primary})
    }
    fn check_expression(&mut self,checks:&mut Vec<String>)->Result<(),String>{
        if checks.len()>=MAX_CHECKS{return Err("CHECK count limit".into());}
        self.expect(Token::L)?;
        let start=self.at;
        let c=self.disjunction(0)?;
        let end=self.at;
        self.expect(Token::R)?;
        check_columns(&c,&mut std::collections::BTreeSet::new())?;
        let source=render_tokens(&self.tokens[start..end]);
        if source.len()>MAX_CHECK_BYTES{return Err("CHECK expression length limit".into());}
        checks.push(source);Ok(())
    }
    fn insert_input(&mut self)->Result<InsertCell,String>{
        if self.eat("default"){Ok(InsertCell::Default)}else{self.input().map(InsertCell::Value)}
    }
    fn text_literal(&mut self)->Result<String,String>{
        match self.next(){Some(Token::Text(s))=>Ok(s),_=>Err("expected string literal".into())}
    }
    fn regex_function(&mut self)->Result<Option<RegexSpec>,String>{
        let full=self.eat("regexp_full_match");
        if !full&&!self.eat("regexp_matches"){return Ok(None);}
        self.expect(Token::L)?;let column=self.name()?;self.expect(Token::Comma)?;
        let pattern=if self.eat("null"){None}else{Some(self.text_literal()?)};
        let options=if self.take(Token::Comma){self.text_literal()?}else{String::new()};
        self.expect(Token::R)?;Ok(Some(RegexSpec{column,pattern,options,full}))
    }
    fn nullable_text(&mut self)->Result<Option<String>,String>{
        if self.eat("null"){Ok(None)}else{self.text_literal().map(Some)}
    }
    fn pattern_function(&mut self)->Result<Option<PatternSpec>,String>{
        if self.tokens.get(self.at+1)!=Some(&Token::L){return Ok(None);}
        let kind=if self.eat("starts_with")||self.eat("prefix"){PatternKind::Prefix}
            else if self.eat("ends_with")||self.eat("suffix"){PatternKind::Suffix}
            else if self.eat("contains"){PatternKind::Contains}
            else{return Ok(None);};
        self.expect(Token::L)?;let column=self.name()?;self.expect(Token::Comma)?;
        let pattern=self.nullable_text()?;self.expect(Token::R)?;
        Ok(Some(PatternSpec{column,kind,pattern,escape:None,negated:false}))
    }
    // Consume a postfix operator only when it is a supported pattern
    // operator. Restore the cursor otherwise.
    fn pattern_after(&mut self,column:Name)->Result<Option<PatternSpec>,String>{
        let saved=self.at;let negated=self.eat("not");
        let kind=if self.eat("like"){PatternKind::Like}
            else if self.eat("ilike"){PatternKind::ILike}
            else if self.eat("similar"){self.word("to")?;PatternKind::Similar}
            else{self.at=saved;return Ok(None);};
        let mut pattern=self.nullable_text()?;let mut escape=None;
        if self.eat("escape"){
            if kind==PatternKind::Similar{return Err("SIMILAR TO ESCAPE not supported".into());}
            match self.nullable_text()?{
                None=>pattern=None,
                Some(s)=>{
                    let mut chars=s.chars();escape=chars.next();
                    if chars.next().is_some(){return Err("ESCAPE must be empty or one character".into());}
                }
            }
        }
        Ok(Some(PatternSpec{column,kind,pattern,escape,negated}))
    }
    fn text_transform(&mut self)->Result<Option<TextSpec>,String>{
        let kind=if self.eat("regexp_extract"){0}
            else if self.eat("regexp_extract_all"){1}
            else if self.eat("regexp_replace"){2}
            else if self.eat("regexp_split_to_array")||self.eat("string_split_regex"){3}
            else{return Ok(None);};
        self.expect(Token::L)?;let column=self.name()?;self.expect(Token::Comma)?;
        let pattern=if self.eat("null"){None}else{Some(self.text_literal()?)};
        let mut options=String::new();
        let op=match kind{
            0|1=>{
                let mut group=0;
                if self.take(Token::Comma){
                    if matches!(self.peek(),Some(Token::Text(_))){options=self.text_literal()?;}
                    else{
                        group=self.nonnegative()?;
                        if group>9{return Err("capture group must be 0 through 9".into());}
                        if self.take(Token::Comma){options=self.text_literal()?;}
                    }
                }
                if kind==0{TextOp::Extract(group)}else{TextOp::ExtractAll(group)}
            }
            2=>{
                self.expect(Token::Comma)?;
                let replacement=if self.eat("null"){None}else{Some(self.text_literal()?)};
                if self.take(Token::Comma){options=self.text_literal()?;}
                TextOp::Replace(replacement)
            }
            _=>{
                if self.take(Token::Comma){options=self.text_literal()?;}
                TextOp::Split
            }
        };
        self.expect(Token::R)?;Ok(Some(TextSpec{column,pattern,options,op}))
    }
    fn logical_type(&mut self)->Result<LogicalType,String>{
        self.logical_type_at(1)
    }
    fn logical_type_at(&mut self,depth:usize)->Result<LogicalType,String>{
        if depth>crate::nested::MAX_DEPTH{return Err("nested type depth limit".into());}
        let name=self.ident()?;
        if self.take(Token::Dot){
            if name!="main"{return Err("unknown or unsupported type schema".into());}
            let name=self.ident()?;
            let ty=self.aliases.get(&name).copied().ok_or_else(||format!("unknown named type main.{name}"))?;
            return self.sequence_type_suffix(ty);
        }
        if name=="json"{
            let ty=crate::nested::catalog_type(&crate::nested::NestedType::Json).map_err(|_|"invalid JSON type")?;
            return self.sequence_type_suffix(ty);
        }
        if name=="enum"{
            self.expect(Token::L)?;
            let mut labels=Vec::new();
            loop{
                if labels.len()>=crate::nested::MAX_ELEMENTS{return Err("ENUM label limit".into());}
                labels.push(self.text_literal()?);
                if !self.take(Token::Comma){break;}
            }
            self.expect(Token::R)?;
            let t=crate::nested::catalog_type(&crate::nested::NestedType::Enum(labels)).map_err(|e|format!("ENUM type: {e:?}"))?;
            return self.sequence_type_suffix(t);
        }
        if name=="tuple"{
            let mut children=Vec::new();
            if self.take(Token::L)&&!self.take(Token::R){
                loop{
                    if children.len()>=crate::nested::MAX_FIELDS{return Err("TUPLE field limit".into());}
                    let ty=crate::nested::catalog_schema(self.logical_type_at(depth+1)?).map_err(|e|format!("TUPLE child: {e:?}"))?;
                    children.push(ty);
                    if !self.take(Token::Comma){break;}
                }
                self.expect(Token::R)?;
            }
            let mut schema=crate::nested::NestedType::Tuple(children);
            while self.take(Token::LB){
                if self.take(Token::RB){schema=crate::nested::NestedType::List(Box::new(schema));}
                else{
                    let n=self.nonnegative()?;
                    if n==0||n>crate::list::MAX_ELEMENTS{return Err("ARRAY dimension limit".into());}
                    self.expect(Token::RB)?;
                    schema=crate::nested::NestedType::Array(Box::new(schema),n as u32);
                }
                schema.validate().map_err(|e|format!("TUPLE schema: {e:?}"))?;
            }
            return crate::nested::intern_catalog_schema(&schema).map_err(|e|format!("TUPLE schema: {e:?}"));
        }
        if name=="struct"||name=="union"{
            self.expect(Token::L)?;
            let mut fields=Vec::new();
            loop{
                if fields.len()>=crate::nested::MAX_FIELDS{return Err("STRUCT field limit".into());}
                let name=self.ident()?;
                let ty=crate::nested::catalog_schema(self.logical_type_at(depth+1)?).map_err(|e|format!("STRUCT field: {e:?}"))?;
                fields.push(crate::nested::Field{name,ty});
                if !self.take(Token::Comma){break;}
            }
            self.expect(Token::R)?;
            let mut schema=if name=="union"{crate::nested::NestedType::Union(fields)}else{crate::nested::NestedType::Struct(fields)};
            while self.take(Token::LB){
                if self.take(Token::RB){schema=crate::nested::NestedType::List(Box::new(schema));}
                else{
                    let n=self.nonnegative()?;
                    if n==0||n>crate::list::MAX_ELEMENTS{return Err("ARRAY dimension limit".into());}
                    self.expect(Token::RB)?;
                    schema=crate::nested::NestedType::Array(Box::new(schema),n as u32);
                }
                schema.validate().map_err(|e|format!("nested type: {e:?}"))?;
            }
            return crate::nested::intern_catalog_schema(&schema).map_err(|e|format!("STRUCT type: {e:?}"));
        }
        if name=="map"{
            self.expect(Token::L)?;
            let key=self.logical_type_at(depth+1)?;
            self.expect(Token::Comma)?;
            let value=self.logical_type_at(depth+1)?;
            self.expect(Token::R)?;
            let key=crate::nested::catalog_schema(key).map_err(|e|format!("MAP key schema: {e:?}"))?;
            let value=crate::nested::catalog_schema(value).map_err(|e|format!("MAP value schema: {e:?}"))?;
            let mut schema=crate::nested::NestedType::Map(Box::new(key),Box::new(value));
            while self.take(Token::LB){
                if self.take(Token::RB){schema=crate::nested::NestedType::List(Box::new(schema));}
                else{
                    let n=self.nonnegative()?;
                    if n==0||n>crate::list::MAX_ELEMENTS{return Err("ARRAY dimension limit".into());}
                    self.expect(Token::RB)?;
                    schema=crate::nested::NestedType::Array(Box::new(schema),n as u32);
                }
                schema.validate().map_err(|e|format!("MAP schema: {e:?}"))?;
            }
            return crate::nested::catalog_type(&schema).map_err(|e|format!("MAP schema: {e:?}"));
        }
        if name=="decimal"||name=="numeric"{
            let t=if self.take(Token::L){
                let w=self.nonnegative()?;
                let s=if self.take(Token::Comma){self.nonnegative()?}else{0};
                self.expect(Token::R)?;
                let w=u8::try_from(w).map_err(|_|"DECIMAL precision out of range")?;
                let s=u8::try_from(s).map_err(|_|"DECIMAL scale out of range")?;
                crate::numeric::DecimalType::new(w,s).map_err(|_|"invalid DECIMAL precision or scale")?
            }else{crate::numeric::DecimalType::default()};
            return self.sequence_type_suffix(LogicalType::Decimal(t));
        }
        if name=="time"&&self.eat("with"){self.word("time")?;self.word("zone")?;return Ok(LogicalType::TimeTz);}
        if name=="time"&&self.eat("without"){self.word("time")?;self.word("zone")?;return Ok(LogicalType::Time);}
        if name=="timestamp"&&self.eat("with"){self.word("time")?;self.word("zone")?;return Ok(LogicalType::TimestampTz);}
        if name=="timestamp"&&self.eat("without"){self.word("time")?;self.word("zone")?;return Ok(LogicalType::Timestamp);}
        if name=="double"{self.eat("precision");}
        let t=LogicalType::parse(&name).or_else(||self.aliases.get(&name).copied()).ok_or_else(||format!("unsupported SQL type {name}"))?;
        self.sequence_type_suffix(t)
    }
    fn sequence_type_suffix(&mut self,mut t:LogicalType)->Result<LogicalType,String>{
        while self.take(Token::LB){
            let dim=if self.take(Token::RB){None}else{
                let n=self.nonnegative()?;
                if n==0||n>crate::list::MAX_ELEMENTS{return Err("ARRAY dimension limit".into());}
                self.expect(Token::RB)?;
                Some(n as u32)
            };
            let child=crate::nested::catalog_schema(t).map_err(|e|format!("sequence child: {e:?}"))?;
            let schema=if let Some(n)=dim{crate::nested::NestedType::Array(Box::new(child),n)}else{crate::nested::NestedType::List(Box::new(child))};
            t=crate::nested::catalog_type(&schema).map_err(|e|format!("sequence schema: {e:?}"))?;
        }
        Ok(t)
    }
    fn scalar_node(&mut self)->Result<(),String>{
        self.scalar_nodes+=1;
        if self.scalar_nodes>256{Err("scalar expression too large".into())}else{Ok(())}
    }
    // Capture one parenthesized SELECT as canonical admitted tokens.
    // Reparse in the current catalog/type scope during statement
    // preparation. Round-trip equality prevents token reinterpretation.
    fn subquery_start(&self)->bool{
        matches!(self.peek(),Some(Token::Word(w)) if w=="select"||w=="with"||w=="values"||w=="table")
    }
    fn subquery_source(&mut self)->Result<Scalar,String>{
        if !self.subquery_start(){return Err("expected SELECT subquery".into());}
        self.capture_query_tokens()
    }
    fn capture_query_tokens(&mut self)->Result<Scalar,String>{
        let start=self.at;let mut nesting=0usize;
        while let Some(t)=self.peek(){
            match t{
                Token::L=>{nesting+=1;if nesting>64{return Err("subquery nesting limit".into());}},
                Token::R if nesting==0=>{
                    let tokens=&self.tokens[start..self.at];
                    let source=render_tokens(tokens);
                    if lex(&source)?.as_slice()!=tokens{return Err("subquery token round trip unsupported".into());}
                    self.at+=1;
                    return Ok(Scalar::TextLiteral(source));
                }
                Token::R=>nesting-=1,
                Token::Semi=>return Err("statement separator inside subquery".into()),
                _=>{},
            }
            self.at+=1;
        }
        Err("unterminated subquery".into())
    }
    fn primary(&mut self,depth:usize)->Result<Scalar,String>{
        if depth>64{return Err("scalar nesting too deep".into());}
        self.scalar_node()?;
        if self.peek()==Some(&Token::LB){
            // Preserve the existing fast literal codec, including its large
            // flat-list limit. Fall back to the expression grammar for nested
            // lists or computed elements.
            let start=self.at;
            if let Ok((text,ty))=self.sequence_literal(){return Ok(Scalar::Cast(Box::new(Scalar::TextLiteral(text)),ty,false));}
            self.at=start;
            self.expect(Token::LB)?;
            let mut args=Vec::new();
            if !self.take(Token::RB){
                loop{
                    if args.len()>=64{return Err("recursive LIST constructor argument limit".into());}
                    args.push(self.scalar(depth+1)?);
                    if self.take(Token::RB){break;}
                    self.expect(Token::Comma)?;
                }
            }
            return Ok(Scalar::ListCall(crate::list::Function::ListValue,args));
        }
        if self.eat("exists"){
            self.expect(Token::L)?;
            return Ok(Scalar::BinaryCall(crate::blob::Function::SubqueryExists,vec![self.subquery_source()?]));
        }
        if self.take(Token::L){
            if self.subquery_start(){
                return Ok(Scalar::BinaryCall(crate::blob::Function::SubqueryScalar,vec![self.subquery_source()?]));
            }
            if self.take(Token::R){return Ok(Scalar::ListCall(crate::list::Function::Row,Vec::new()));}
            let e=self.scalar(depth+1)?;
            if !self.take(Token::Comma){self.expect(Token::R)?;return Ok(e);}
            let mut args=vec![e];
            while !self.take(Token::R){
                if args.len()>=64{return Err("TUPLE argument limit".into());}
                args.push(self.scalar(depth+1)?);
                if !self.take(Token::Comma){self.expect(Token::R)?;break;}
            }
            return Ok(Scalar::ListCall(crate::list::Function::Row,args));
        }
        if let Some(v)=self.real_literal(){return Ok(Scalar::RealLiteral(v));}
        if matches!(self.peek(),Some(Token::Text(_))){return Ok(Scalar::TextLiteral(self.text_literal()?));}
        if matches!(self.tokens.get(self.at+1),Some(Token::Text(_))){
            let ty=match self.peek(){Some(Token::Word(w))=>LogicalType::parse(w).filter(|t|t.is_temporal()||matches!(t,LogicalType::Uuid|LogicalType::Blob|LogicalType::BitString)),_=>None};
            if let Some(ty)=ty{
                self.next();
                return Ok(Scalar::Cast(Box::new(Scalar::TextLiteral(self.text_literal()?)),ty,false));
            }
        }
        if self.eat("case"){
            let simple=!matches!(self.peek(),Some(Token::Word(w)) if w=="when");
            let mut args=if simple{vec![self.scalar(depth+1)?]}else{Vec::new()};
            let start=args.len();
            while self.eat("when"){
                if args.len()>=62+start{return Err("CASE arm limit".into());}
                args.push(self.scalar(depth+1)?);
                self.word("then")?;
                args.push(self.scalar(depth+1)?);
            }
            if args.len()==start{return Err("CASE requires WHEN".into());}
            args.push(if self.eat("else"){self.scalar(depth+1)?}else{Scalar::Literal(None)});
            self.word("end")?;
            return Ok(Scalar::BinaryCall(if simple{crate::blob::Function::CaseValue}else{crate::blob::Function::CaseWhen},args));
        }
        // SQL clock keywords need no parentheses. Function aliases
        // continue through the ordinary temporal call parser.
        let clock=match self.peek(){
            Some(Token::Word(w)) if matches!(w.as_str(),"current_date"|"current_timestamp"|"current_time"|"localtimestamp"|"localtime")
                &&self.tokens.get(self.at+1)!=Some(&Token::L)&&self.tokens.get(self.at+1)!=Some(&Token::Dot)
                =>crate::temporal::CalendarCall::parse(w),
            _=>None,
        };
        if let Some(clock)=clock{
            self.next();
            return Ok(Scalar::TemporalCall(clock,Vec::new()));
        }
        // DuckDB supports both POSITION(needle IN haystack) and the
        // comma form POSITION(haystack, needle). Lower to the existing
        // character-aware INSTR kernel; IN is a delimiter, not a predicate.
        if matches!(self.peek(),Some(Token::Word(w)) if w=="position") &&
            self.tokens.get(self.at+1)==Some(&Token::L){
            self.next();self.expect(Token::L)?;
            let first=self.scalar_concat(depth+1)?;
            let in_form=self.eat("in");
            if !in_form{self.expect(Token::Comma)?;}
            let second=self.scalar(depth+1)?;
            self.expect(Token::R)?;
            let args=if in_form{vec![second,first]}else{vec![first,second]};
            return Ok(Scalar::BinaryCall(crate::blob::Function::Instr,args));
        }
        if self.eat("extract"){
            self.expect(Token::L)?;let part=self.ident()?;self.word("from")?;
            let e=self.scalar(depth+1)?;self.expect(Token::R)?;
            return Ok(Scalar::TemporalPart(part,Box::new(e),false));
        }
        // Named calendar-part functions use the same expression
        // representation as DATE_PART and EXTRACT.
        if self.tokens.get(self.at+1)==Some(&Token::L){
            let part=match self.peek(){
                Some(Token::Word(w))=>crate::temporal::Part::named_function(w),
                _=>None,
            };
            if let Some(part)=part{
                self.next();self.expect(Token::L)?;
                let input=self.scalar(depth+1)?;
                if part=="timezone"&&self.take(Token::Comma){
                    let timestamp=self.scalar(depth+1)?;self.expect(Token::R)?;
                    return Ok(Scalar::TemporalCall(crate::temporal::CalendarCall::TimezoneConvert,vec![input,timestamp]));
                }
                self.expect(Token::R)?;
                return Ok(Scalar::TemporalPart(part.into(),Box::new(input),false));
            }
        }
        // Named arithmetic operators are the same typed expression
        // as their infix spelling, including overflow and NULL behavior.
        if self.tokens.get(self.at+1)==Some(&Token::L){
            let op=match self.peek(){
                Some(Token::Word(w))=>match w.as_str(){
                    "add"=>Some(Arithmetic::Add),
                    "subtract"=>Some(Arithmetic::Subtract),
                    "multiply"=>Some(Arithmetic::Multiply),
                    _=>None,
                },
                _=>None,
            };
            if let Some(op)=op{
                self.next();self.expect(Token::L)?;
                let a=self.scalar(depth+1)?;self.expect(Token::Comma)?;
                let b=self.scalar(depth+1)?;self.expect(Token::R)?;
                return Ok(Scalar::Binary(op,Box::new(a),Box::new(b)));
            }
        }
        if self.tokens.get(self.at+1)==Some(&Token::L){
            let list=match self.peek(){Some(Token::Word(w))=>crate::list::Function::parse(w),_=>None};
            if let Some(function)=list{
                let push_front=matches!(self.peek(),Some(Token::Word(w)) if w=="array_push_front");
                self.next();self.expect(Token::L)?;
                if matches!(function,crate::list::Function::UnionValue|crate::list::Function::StructPack|crate::list::Function::StructInsert|crate::list::Function::StructUpdate){
                    let mut args=Vec::new();
                    if !matches!(function,crate::list::Function::StructPack|crate::list::Function::UnionValue){
                        args.push(self.scalar(depth+1)?);
                        self.expect(Token::Comma)?;
                    }
                    loop{
                        if args.len()>=128{return Err("STRUCT named argument limit".into());}
                        let field=self.ident()?;
                        self.expect(Token::Colon)?;self.expect(Token::Op(Compare::Eq))?;
                        args.push(Scalar::TextLiteral(field));
                        args.push(self.scalar(depth+1)?);
                        if !self.take(Token::Comma){break;}
                    }
                    self.expect(Token::R)?;
                    if !function.accepts_arity(args.len()){return Err("invalid named function arity".into());}
                    return Ok(Scalar::ListCall(function,args));
                }
                if function==crate::list::Function::Unnest{
                    let expr=self.scalar(depth+1)?;
                    let mut args=vec![expr];
                    if self.take(Token::Comma){
                        let name=self.ident()?;
                        self.expect(Token::Colon)?;self.expect(Token::Op(Compare::Eq))?;
                        let depth=match name.as_str(){
                            "recursive"=>if self.eat("true"){crate::nested::MAX_DEPTH as i64}else if self.eat("false"){1}else{return Err("UNNEST recursive requires boolean constant".into());},
                            "max_depth"=>match self.next(){Some(Token::Int(n)) if n>0&&n<=crate::nested::MAX_DEPTH as u128=>n as i64,_=>return Err("UNNEST max_depth out of range".into())},
                            _=>return Err("unsupported UNNEST option".into()),
                        };
                        args.push(Scalar::Literal(Some(depth)));
                    }
                    self.expect(Token::R)?;
                    return Ok(Scalar::ListCall(function,args));
                }
                if function==crate::list::Function::Reduce{
                    let list=self.scalar(depth+1)?;
                    self.expect(Token::Comma)?;self.word("lambda")?;
                    let acc=self.ident()?;self.expect(Token::Comma)?;
                    let elem=self.ident()?;
                    let index=if self.take(Token::Comma){self.ident()?}else{String::new()};
                    if acc==elem||acc==index||elem==index{return Err("duplicate lambda parameter".into());}
                    self.expect(Token::Colon)?;
                    let body=self.scalar(depth+1)?;
                    let mut args=vec![list,Scalar::TextLiteral(acc),Scalar::TextLiteral(elem),Scalar::TextLiteral(index),body];
                    if self.take(Token::Comma){args.push(self.scalar(depth+1)?);}
                    self.expect(Token::R)?;
                    return Ok(Scalar::ListCall(function,args));
                }
                if matches!(function,crate::list::Function::Transform|crate::list::Function::Filter){
                    let list=self.scalar(depth+1)?;
                    self.expect(Token::Comma)?;self.word("lambda")?;
                    let param=self.ident()?;
                    let index=if self.take(Token::Comma){self.ident()?}else{String::new()};
                    if param==index{return Err("duplicate lambda parameter".into());}
                    self.expect(Token::Colon)?;
                    let body=self.scalar(depth+1)?;
                    self.expect(Token::R)?;
                    return Ok(Scalar::ListCall(function,vec![list,Scalar::TextLiteral(param),Scalar::TextLiteral(index),body]));
                }
                if self.take(Token::R){
                    if !function.accepts_arity(0){return Err("invalid LIST function arity".into());}
                    return Ok(Scalar::ListCall(function,Vec::new()));
                }
                let mut args=vec![self.scalar(depth+1)?];
                while self.take(Token::Comma){
                    if args.len()>=64{return Err("LIST function argument limit".into());}
                    args.push(self.scalar(depth+1)?);
                }
                self.expect(Token::R)?;
                if !function.accepts_arity(args.len()){return Err("invalid LIST function arity".into());}
                if push_front{args.swap(0,1);}
                return Ok(Scalar::ListCall(function,args));
            }
            let binary=match self.peek(){Some(Token::Word(w))=>crate::blob::Function::parse(w),_=>None};
            if let Some(function)=binary{
                self.next();self.expect(Token::L)?;
                use crate::blob::Function as F;
                // Lower SQL-standard text syntax to the same native
                // functions as the existing comma-delimited calls.
                if function==F::Substring{
                    let input=self.scalar(depth+1)?;
                    let mut args=vec![input];
                    if self.eat("from"){
                        args.push(self.scalar(depth+1)?);
                        if self.eat("for"){args.push(self.scalar(depth+1)?);}
                    }else if self.eat("for"){
                        args.push(Scalar::Literal(Some(1)));
                        args.push(self.scalar(depth+1)?);
                    }else{
                        while self.take(Token::Comma){
                            if args.len()>=3{return Err("invalid SUBSTRING arity".into());}
                            args.push(self.scalar(depth+1)?);
                        }
                    }
                    self.expect(Token::R)?;
                    if !function.accepts_arity(args.len()){return Err("invalid SUBSTRING arity".into());}
                    return Ok(Scalar::BinaryCall(function,args));
                }
                if function==F::Trim{
                    let directional=!matches!(self.tokens.get(self.at+1),Some(Token::Comma|Token::R|Token::Dot));
                    let trim=if directional&&self.eat("leading"){F::LTrim}
                        else if directional&&self.eat("trailing"){F::RTrim}
                        else {if directional{self.eat("both");} F::Trim};
                    let args=if self.eat("from"){
                        vec![self.scalar(depth+1)?]
                    }else{
                        let first=self.scalar(depth+1)?;
                        if self.eat("from"){
                            vec![self.scalar(depth+1)?,first]
                        }else if self.take(Token::Comma){
                            vec![first,self.scalar(depth+1)?]
                        }else{vec![first]}
                    };
                    self.expect(Token::R)?;
                    return Ok(Scalar::BinaryCall(trim,args));
                }
                let mut args=Vec::new();
                if !self.take(Token::R){
                    loop{
                        if args.len()>=32{return Err("binary function argument limit".into());}
                        args.push(self.scalar(depth+1)?);
                        if self.take(Token::R){break;}
                        self.expect(Token::Comma)?;
                    }
                }
                if matches!(function,F::LikeMatch(..))&&args.len()!=3{
                    return Err("LIKE escape function requires three arguments".into());
                }
                if !function.accepts_arity(args.len()){return Err("invalid binary function arity".into());}
                return Ok(Scalar::BinaryCall(function,args));
            }
            let function=match self.peek(){Some(Token::Word(w))=>crate::temporal::CalendarCall::parse(w),_=>None};
            if let Some(function)=function{
                self.next();self.expect(Token::L)?;
                let mut args=Vec::new();
                if !self.take(Token::R){
                    loop{
                        if args.len()>=7{return Err("temporal argument limit".into());}
                        args.push(self.scalar(depth+1)?);
                        if self.take(Token::R){break;}
                        self.expect(Token::Comma)?;
                    }
                }
                if !function.accepts_arity(args.len()){return Err("invalid temporal function arity".into());}
                if function==crate::temporal::CalendarCall::MakeTimestampTz&&args.len()==7{
                    let zone=args.pop().ok_or("missing time zone")?;
                    let local=Scalar::TemporalCall(crate::temporal::CalendarCall::MakeTimestamp,args);
                    return Ok(Scalar::TemporalCall(crate::temporal::CalendarCall::TimezoneConvert,vec![zone,local]));
                }
                return Ok(Scalar::TemporalCall(function,args));
            }
        }
        let complete=self.eat("date_sub")||self.eat("datesub");
        if complete||self.eat("date_diff")||self.eat("datediff"){
            use crate::temporal::CalendarCall as C;
            self.expect(Token::L)?;let unit=self.scalar(depth+1)?;self.expect(Token::Comma)?;
            let a=self.scalar(depth+1)?;self.expect(Token::Comma)?;
            let b=self.scalar(depth+1)?;self.expect(Token::R)?;
            return Ok(match unit{
                Scalar::TextLiteral(part)=>Scalar::TemporalDiff(part,Box::new(a),Box::new(b),complete),
                unit=>Scalar::TemporalCall(if complete{C::DynamicSub}else{C::DynamicDiff},vec![unit,a,b]),
            });
        }
        let truncate=self.eat("date_trunc")||self.eat("datetrunc");
        if truncate||self.eat("date_part")||self.eat("datepart"){
            use crate::temporal::CalendarCall as C;
            self.expect(Token::L)?;let unit=self.scalar(depth+1)?;self.expect(Token::Comma)?;
            let e=self.scalar(depth+1)?;self.expect(Token::R)?;
            return Ok(match unit{
                Scalar::TextLiteral(part) if !truncate&&part.eq_ignore_ascii_case("epoch")=>Scalar::TemporalCall(C::Epoch,vec![e]),
                Scalar::TextLiteral(part) if !truncate&&part.eq_ignore_ascii_case("julian")=>Scalar::TemporalCall(C::Julian,vec![e]),
                Scalar::TextLiteral(part)=>Scalar::TemporalPart(part,Box::new(e),truncate),
                unit=>Scalar::TemporalCall(if truncate{C::DynamicTrunc}else{C::DynamicPart},vec![unit,e]),
            });
        }
        // Fold a signed numeric literal before range checking, admitting
        // i64::MIN without first trying to represent its positive magnitude.
        if matches!(self.peek(),Some(Token::Int(_))) ||
            matches!(self.peek(),Some(Token::Plus|Token::Minus)) &&
            matches!(self.tokens.get(self.at+1),Some(Token::Int(_)))
        {
            let v=self.literal()?;
            return Ok(match v{
                Some(v)=>match v.as_i128().and_then(|n|i64::try_from(n).ok()){
                    Some(v)=>Scalar::Literal(Some(v)),None=>Scalar::WideLiteral(v)},
                None=>Scalar::Literal(None),
            });
        }
        if self.eat("null"){return Ok(Scalar::Literal(None));}
        if self.eat("true"){return Ok(Scalar::Boolean(true));}
        if self.eat("false"){return Ok(Scalar::Boolean(false));}
        let try_cast=self.eat("try_cast");
        if try_cast||self.eat("cast"){
            self.expect(Token::L)?;
            let e=self.scalar(depth+1)?;self.word("as")?;
            let ty=self.logical_type()?;self.expect(Token::R)?;
            return Ok(Scalar::Cast(Box::new(e),ty,try_cast));
        }
        if self.take(Token::BitOp(crate::list::Function::BitwiseNot)){
            self.scalar_node()?;
            return Ok(Scalar::ListCall(crate::list::Function::BitwiseNot,vec![self.primary(depth+1)?]));
        }
        if self.take(Token::Plus){return self.primary(depth+1);}
        if self.take(Token::Minus){
            return Ok(Scalar::Binary(Arithmetic::Subtract,Box::new(Scalar::Literal(Some(0))),
                Box::new(self.primary(depth+1)?)));
        }
        Ok(Scalar::Column(self.name()?))
    }
    fn indexed_primary(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.primary(depth)?;
        loop{
            if self.take(Token::LB){
                self.scalar_node()?;
                let index=self.scalar(depth+1)?;self.expect(Token::RB)?;
                e=Scalar::ListCall(crate::list::Function::Subscript,vec![e,index]);
            }else if self.take(Token::Dot){
                self.scalar_node()?;
                let field=self.ident()?;
                e=Scalar::ListCall(crate::list::Function::StructExtract,vec![e,Scalar::TextLiteral(field)]);
            }else if matches!(self.peek(),Some(Token::Word(w)) if w=="at")&&
                matches!(self.tokens.get(self.at+1),Some(Token::Word(w)) if w=="time")&&
                matches!(self.tokens.get(self.at+2),Some(Token::Word(w)) if w=="zone"){
                self.next();self.next();self.next();self.scalar_node()?;
                let zone=self.primary(depth+1)?;
                e=Scalar::TemporalCall(crate::temporal::CalendarCall::TimezoneConvert,vec![zone,e]);
            }else{break;}
        }
        Ok(e)
    }
    fn power(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.indexed_primary(depth)?;
        while self.take(Token::Power){
            self.scalar_node()?;
            e=Scalar::BinaryCall(crate::blob::Function::Math(crate::numeric::MathFunction::Pow),
                vec![e,self.indexed_primary(depth)?]);
        }
        Ok(e)
    }
    fn product(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.power(depth)?;
        loop{
            if self.take(Token::Star){
                self.scalar_node()?;
                e=Scalar::Binary(Arithmetic::Multiply,Box::new(e),Box::new(self.power(depth)?));
                continue;
            }
            use crate::numeric::MathFunction as M;
            let f=if self.take(Token::Slash){M::Divide}
                else if self.take(Token::IntSlash){M::IntDivide}
                else if self.take(Token::Percent){M::Mod}
                else{break;};
            self.scalar_node()?;
            e=Scalar::BinaryCall(crate::blob::Function::Math(f),vec![e,self.power(depth)?]);
        }
        Ok(e)
    }
    fn sum(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.product(depth)?;
        loop{
            let op=if self.take(Token::Plus){Arithmetic::Add}
                else if self.take(Token::Minus){Arithmetic::Subtract}else{break;};
            self.scalar_node()?;
            e=Scalar::Binary(op,Box::new(e),Box::new(self.product(depth)?));
        }
        Ok(e)
    }
    fn scalar_not(&mut self,depth:usize)->Result<Scalar,String>{
        if depth>64{return Err("scalar nesting too deep".into());}
        if self.eat("not"){
            self.scalar_node()?;return Ok(Scalar::Not(Box::new(self.scalar_not(depth+1)?)));
        }
        let mut e=self.scalar_concat(depth)?;
        if let Some(Token::Op(op))=self.peek().cloned(){
            self.next();self.scalar_node()?;
            let all=self.eat("all");
            if all||self.eat("any")||self.eat("some"){
                self.expect(Token::L)?;
                e=Scalar::BinaryCall(crate::blob::Function::SubqueryQuantified(op,all),vec![e,self.subquery_source()?]);
            }else{
                e=Scalar::ListCall(crate::list::Function::Comparison(op),vec![e,self.scalar_concat(depth)?]);
            }
        }else if self.eat("is"){
            let not=self.eat("not");self.scalar_node()?;
            if self.eat("distinct"){
                self.word("from")?;
                e=Scalar::BinaryCall(crate::blob::Function::DistinctFrom(not),vec![e,self.scalar_concat(depth)?]);
            }else{
                self.word("null")?;
                e=Scalar::ListCall(crate::list::Function::IsNull(not),vec![e]);
            }
        }else{
            let saved=self.at;let neg=self.eat("not");
            use crate::blob::Function as F;
            if self.eat("between"){
                self.scalar_node()?;
                let lo=self.scalar_concat(depth)?;self.word("and")?;
                let hi=self.scalar_concat(depth)?;
                e=Scalar::BinaryCall(F::Between(neg),vec![e,lo,hi]);
            }else if self.eat("in"){
                self.scalar_node()?;self.expect(Token::L)?;
                if self.subquery_start(){
                    return Ok(Scalar::BinaryCall(F::SubqueryQuantified(if neg{Compare::Ne}else{Compare::Eq},neg),vec![e,self.subquery_source()?]));
                }
                let mut args=vec![e];
                loop{
                    if args.len()>=65{return Err("IN tuple limit".into());}
                    args.push(self.scalar(depth+1)?);
                    if !self.take(Token::Comma){break;}
                }
                self.expect(Token::R)?;e=Scalar::BinaryCall(F::TupleIn(neg),args);
            }else{
                let insensitive=self.eat("ilike");
                if insensitive||self.eat("like"){
                    self.scalar_node()?;
                    let mut args=vec![e,self.scalar_concat(depth)?];
                    if self.eat("escape"){args.push(self.scalar_concat(depth)?);}
                    e=Scalar::BinaryCall(F::LikeMatch(insensitive,neg),args);
                }else{self.at=saved;}
            }
        }
        Ok(e)
    }
    fn scalar_concat(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.sum(depth)?;
        loop{
            if self.take(Token::Concat){
                self.scalar_node()?;
                e=Scalar::BinaryCall(crate::blob::Function::Concat,vec![e,self.sum(depth)?]);
            }else if let Some(Token::BitOp(op))=self.peek().cloned(){
                if op==crate::list::Function::BitwiseNot{break;}
                self.next();self.scalar_node()?;
                e=Scalar::ListCall(op,vec![e,self.sum(depth)?]);
            }else{break;}
        }
        Ok(e)
    }
    fn scalar_json_arrow(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.scalar_not(depth)?;
        while let Some(Token::JsonArrow(text))=self.peek().cloned(){
            self.next();self.scalar_node()?;
            let path=self.scalar_not(depth)?;
            let f=if text{crate::list::Function::JsonArrowText}else{crate::list::Function::JsonArrow};
            e=Scalar::ListCall(f,vec![e,path]);
        }
        Ok(e)
    }
    fn scalar_and(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.scalar_json_arrow(depth)?;
        while self.eat("and"){
            self.scalar_node()?;e=Scalar::Logic(true,Box::new(e),Box::new(self.scalar_json_arrow(depth)?));
        }
        Ok(e)
    }
    fn scalar(&mut self,depth:usize)->Result<Scalar,String>{
        let mut e=self.scalar_and(depth)?;
        while self.eat("or"){
            self.scalar_node()?;e=Scalar::Logic(false,Box::new(e),Box::new(self.scalar_and(depth)?));
        }
        Ok(e)
    }
    fn json_argument(&mut self)->Result<JsonArgument,String>{
        if self.eat("null"){return Ok(JsonArgument::Literal(None));}
        if matches!(self.peek(),Some(Token::Text(_))){return Ok(JsonArgument::Literal(Some(self.text_literal()?)));}
        Ok(JsonArgument::Column(self.name()?))
    }
    fn series_timestamp(&mut self)->Result<Option<i64>,String>{
        if self.eat("null"){return Ok(None);}
        let date=if self.eat("date"){true}else{self.word("timestamp")?;false};
        let s=self.text_literal()?;
        let n=if date{crate::temporal::date_to_timestamp(crate::temporal::parse_date(&s)?)?}else{crate::temporal::parse_timestamp(&s)?};
        if n==i64::MIN||n==i64::MAX{return Err("series bounds must be finite".into());}
        Ok(Some(n))
    }
    fn ppr_name(&mut self)->Result<String,String>{
        let name=self.text_literal()?;
        let mut bytes=name.bytes();
        if !bytes.next().is_some_and(|b|b.is_ascii_alphabetic()||b==b'_')||
            !bytes.all(|b|b.is_ascii_alphanumeric()||b==b'_'){return Err("PPR requires an ordinary table or column identifier".into());}
        Ok(name.to_ascii_lowercase())
    }
    fn ppr_weight_name(&mut self)->Result<Option<String>,String>{
        if self.eat("null"){Ok(None)}else{self.ppr_name().map(Some)}
    }
    fn ppr_size(&mut self)->Result<usize,String>{
        match self.next(){Some(Token::Int(n))=>usize::try_from(n).map_err(|_|"PPR integer argument overflow".into()),_=>Err("PPR requires a nonnegative integer literal".into())}
    }
    fn ppr_real(&mut self)->Result<f64,String>{
        match self.next(){
            Some(Token::Int(n))=>Ok(n as f64),
            Some(Token::Real(s))=>s.parse().map_err(|_|"invalid PPR numeric argument".into()),
            _=>Err("PPR requires a nonnegative numeric literal".into()),
        }
    }
    fn relation(&mut self)->Result<Relation,String>{
        if self.take(Token::L){
            let Scalar::TextLiteral(query)=self.subquery_source()?else{return Err("invalid derived query".into());};
            // Explicit aliases are supported with or without AS.
            let alias=if self.eat("as"){self.ident()?}
                else if matches!(self.peek(),Some(Token::QuotedIdent(_))) || matches!(self.peek(),Some(Token::Word(w)) if !matches!(w.as_str(),"where"|"join"|"inner"|"left"|"right"|"full"|"semi"|"anti"|"cross"|"asof"|"positional"|"natural"|"using"|"group"|"window"|"qualify"|"order"|"limit"|"offset"|"union"|"intersect"|"except"|"on")){self.ident()?}
                else{"\0.derived".into()};
            let columns=if self.take(Token::L){
                let mut names=vec![self.ident()?];
                while self.take(Token::Comma){if names.len()>=256{return Err("derived alias width limit".into());}names.push(self.ident()?);}
                self.expect(Token::R)?;Some(names)
            }else{None};
            return Ok(Relation{table:"\0.derived".into(),alias,json_source:None,series_source:None,unnest_source:None,ppr_source:None,
                derived:Some(DerivedSource{query,columns,lateral:false})});
        }
        let first=self.ident()?;
        if first=="personalized_pagerank"&&self.take(Token::L){
            let nodes=self.ppr_name()?;self.expect(Token::Comma)?;
            let node_id=self.ppr_name()?;self.expect(Token::Comma)?;
            let edges=self.ppr_name()?;self.expect(Token::Comma)?;
            let source=self.ppr_name()?;self.expect(Token::Comma)?;
            let target=self.ppr_name()?;self.expect(Token::Comma)?;
            let edge_weight=self.ppr_weight_name()?;self.expect(Token::Comma)?;
            let seeds=self.ppr_name()?;self.expect(Token::Comma)?;
            let seed_id=self.ppr_name()?;self.expect(Token::Comma)?;
            let seed_weight=self.ppr_weight_name()?;self.expect(Token::Comma)?;
            let top_k=self.ppr_size()?;
            let mut options=crate::graph::PprOptions::default();
            if self.take(Token::Comma){
                options.damping=self.ppr_real()?;
                if self.take(Token::Comma){
                    options.tolerance=self.ppr_real()?;
                    if self.take(Token::Comma){options.max_iterations=self.ppr_size()?;}
                }
            }
            self.expect(Token::R)?;
            let alias=if self.eat("as"){self.ident()?}else{first.clone()};
            let ppr_source=Some(PprSource{nodes,node_id,edges,source,target,edge_weight,seeds,seed_id,seed_weight,top_k,options});
            return Ok(Relation{table:first,alias,json_source:None,series_source:None,unnest_source:None,ppr_source,derived:None});
        }
        if first=="unnest"&&self.take(Token::L){
            let input=self.scalar(0)?;
            self.expect(Token::R)?;
            let ordinality=if self.eat("with"){self.word("ordinality")?;true}else{false};
            let alias=if self.eat("as"){self.ident()?}else{first.clone()};
            let columns=if self.take(Token::L){
                let mut names=vec![self.ident()?];
                while self.take(Token::Comma){
                    if names.len()>=2{return Err("UNNEST column alias width".into());}
                    names.push(self.ident()?);
                }
                self.expect(Token::R)?;Some(names)
            }else{None};
            return Ok(Relation{table:first,alias,json_source:None,series_source:None,unnest_source:Some(UnnestSource{input,ordinality,columns}),ppr_source:None,derived:None});
        }
        if matches!(first.as_str(),"range"|"generate_series")&&self.take(Token::L){
            let mut args=Vec::new();
            let mut input_columns=Vec::new();
            let temporal=if matches!(self.peek(),Some(Token::Word(w)) if w=="date"||w=="timestamp")||
                (matches!(self.peek(),Some(Token::Word(w)) if w=="null")&&self.tokens.get(self.at+1)==Some(&Token::Comma)&&matches!(self.tokens.get(self.at+2),Some(Token::Word(w)) if w=="date"||w=="timestamp")){
                let start=self.series_timestamp()?;self.expect(Token::Comma)?;
                let stop=self.series_timestamp()?;self.expect(Token::Comma)?;
                let step=if self.eat("null"){None}else{self.word("interval")?;Some(crate::temporal::Interval::parse(&self.text_literal()?)?)};
                Some(TemporalSeries{start,stop,step})
            }else{
            loop{
                if args.len()>=3{return Err("series accepts at most three arguments".into());}
                if matches!(self.peek(),Some(Token::Word(w)) if !matches!(w.as_str(),"null"|"true"|"false")){
                    input_columns.push(Some(self.name()?));args.push(None);
                }else{
                    let value=self.literal()?.map(|n|match n{
                        Integer::Signed(v)=>i64::try_from(v).map_err(|_|"series BIGINT argument overflow"),
                        Integer::Unsigned(v)=>i64::try_from(v).map_err(|_|"series BIGINT argument overflow"),
                    }).transpose()?;
                    args.push(value);input_columns.push(None);
                }
                if !self.take(Token::Comma){break;}
            }
            None};
            self.expect(Token::R)?;
            let ordinality=if self.eat("with"){self.word("ordinality")?;true}else{false};
            let alias=if self.eat("as"){self.ident()?}else{first.clone()};
            let columns=if self.take(Token::L){
                let mut names=vec![self.ident()?];
                while self.take(Token::Comma){
                    if names.len()>=2{return Err("series column alias width".into());}
                    names.push(self.ident()?);
                }
                self.expect(Token::R)?;
                Some(names)
            }else{None};
            let inclusive=first=="generate_series";
            return Ok(Relation{table:first,alias,json_source:None,series_source:Some(SeriesSource{args,input_columns,temporal,inclusive,ordinality,columns}),unnest_source:None,ppr_source:None,derived:None});
        }
        if matches!(first.as_str(),"json_each"|"json_tree")&&self.take(Token::L){
            let document=self.json_argument()?;
            let path=if self.take(Token::Comma){self.json_argument()?}else{JsonArgument::Literal(Some("$".into()))};
            self.expect(Token::R)?;
            let alias=if self.eat("as"){self.ident()?}else{first.clone()};
            let tree=first=="json_tree";
            return Ok(Relation{table:first,alias,json_source:Some(JsonSource{document,path,tree}),series_source:None,unnest_source:None,ppr_source:None,derived:None});
        }
        let (table,default_alias)=if self.take(Token::Dot){
            let name=self.ident()?;
            let key=match first.as_str(){
                "main"=>main_relation_name(&name),
                "recurring"=>recurring_name(&name),
                _=>return Err("unknown or unsupported relation schema".into()),
            };
            (key,name)
        }else{(first.clone(),first)};
        let alias=if self.eat("as"){self.ident()?}
            else if matches!(self.peek(),Some(Token::QuotedIdent(_))) || matches!(self.peek(),Some(Token::Word(w)) if !matches!(w.as_str(),
                "where"|"join"|"inner"|"left"|"right"|"full"|"outer"|"semi"|"anti"|"cross"|"asof"|
                "positional"|"natural"|"using"|"on"|"group"|"having"|"window"|"qualify"|"order"|"limit"|"offset"|
                "union"|"intersect"|"except"|"fetch"|"sample"|"tablesample"|"pivot"|"unpivot"|"with"|"returning"
            )){self.ident()?}else{default_alias};
        Ok(Relation{table,alias,json_source:None,series_source:None,unnest_source:None,ppr_source:None,derived:None})
    }
    fn window_bound(&mut self,unit:FrameUnit)->Result<FrameBound,String>{
        use FrameBound::*;
        if self.eat("unbounded"){
            if self.eat("preceding"){return Ok(UnboundedPreceding);}
            self.word("following")?;return Ok(UnboundedFollowing);
        }
        if self.eat("current"){self.word("row")?;return Ok(Current);}
        if self.eat("interval"){
            if unit!=FrameUnit::Range{return Err("INTERVAL offset requires RANGE".into());}
            let raw=if matches!(self.peek(),Some(Token::Text(_))){
                let raw=self.text_literal()?;
                // Also support the standard INTERVAL '3' DAY spelling.
                if raw.parse::<i128>().is_ok(){format!("{raw} {}",self.ident()?)}else{raw}
            }else{
                let n=self.nonnegative()?;
                format!("{n} {}",self.ident()?)
            };
            let i=crate::temporal::Interval::parse(&raw)?;
            if i.months<0||i.days<0||i.micros<0{return Err("negative or mixed-sign window interval".into());}
            if self.eat("preceding"){return Ok(IntervalPreceding(i.months,i.days,i.micros));}
            self.word("following")?;return Ok(IntervalFollowing(i.months,i.days,i.micros));
        }
        self.take(Token::Plus);
        if unit==FrameUnit::Range{
            if let Some(Token::Real(raw))=self.peek().cloned(){
                self.next();
                let (whole,frac)=raw.split_once('.').ok_or("RANGE decimal offset requires fixed-point notation")?;
                if frac.is_empty()||frac.len()>38||!whole.bytes().chain(frac.bytes()).all(|b|b.is_ascii_digit()){
                    return Err("invalid RANGE decimal offset".into());
                }
                let n=format!("{whole}{frac}").parse::<u128>().map_err(|_|"RANGE decimal offset overflow")?;
                if n>=10u128.pow(38){return Err("RANGE decimal offset exceeds 38 digits".into());}
                let scale=frac.len() as u8;
                if self.eat("preceding"){return Ok(DecimalPreceding(n,scale));}
                self.word("following")?;return Ok(DecimalFollowing(n,scale));
            }
        }
        let n=match self.next(){Some(Token::Int(n))=>usize::try_from(n).map_err(|_|"window offset overflow")?,
            _=>return Err("expected nonnegative window offset".into())};
        if self.eat("preceding"){Ok(Preceding(n))}
        else{self.word("following")?;Ok(Following(n))}
    }
    fn window_probability(&mut self)->Result<(i64,u64),String>{
        let neg=self.take(Token::Minus);if !neg{self.take(Token::Plus);}
        let raw=match self.next(){
            Some(Token::Int(n))=>n.to_string(),Some(Token::Real(s))=>s,
            _=>return Err("window quantile requires a constant decimal probability".into()),
        };
        let (whole,frac)=raw.split_once('.').unwrap_or((&raw,""));
        if frac.len()>18||!whole.bytes().chain(frac.bytes()).all(|b|b.is_ascii_digit()){
            return Err("window quantile requires fixed-point probability with <=18 fractional digits".into());
        }
        let den=10u64.pow(frac.len() as u32);
        let num=format!("{whole}{frac}").parse::<u64>().map_err(|_|"invalid window quantile probability")?;
        if num>den{return Err("quantile probability must be between -1 and 1".into());}
        Ok((if neg{-(num as i64)}else{num as i64},den))
    }
    fn window_item(&mut self)->Result<Option<Item>,String>{
        use WindowKind::*;
        let kind=match self.peek(){
            Some(Token::Word(w))=>match w.as_str(){
                "row_number"=>RowNumber,"rank"=>Rank,"dense_rank"=>DenseRank,
                "percent_rank"=>PercentRank,"cume_dist"=>CumeDist,"ntile"=>Ntile(0),
                "lag"=>Lag(1),"lead"=>Lead(1),"first_value"=>FirstValue,"last_value"=>LastValue,"nth_value"=>NthValue(0),
                "count"=>Count,"sum"=>Sum,"avg"=>Avg,"min"=>Min,"max"=>Max,"median"=>Median,"mode"=>Mode,
                "quantile_cont"=>QuantileCont(0,1),"quantile_disc"|"quantile"=>QuantileDisc(0,1),
                _=>match crate::statistics::Statistic::parse(w){Some(s)=>Stat(s),None=>return Ok(None)},
            },
            _=>return Ok(None),
        };
        if self.tokens.get(self.at+1)!=Some(&Token::L){return Ok(None);}
        // Ordinary aggregate calls must remain with the aggregate parser.
        if kind.aggregate(){
            let mut depth=0usize;let mut over=false;
            for (i,t) in self.tokens.iter().enumerate().skip(self.at+1){
                match t{
                    Token::L=>depth+=1,
                    Token::R=>{depth-=1;if depth==0{
                        over=matches!(self.tokens.get(i+1),Some(Token::Word(w)) if w=="over"||w=="filter");break;
                    }},
                    _=>{},
                }
            }
            if !over{return Ok(None);}
        }
        self.ident()?;self.expect(Token::L)?;
        let distinct=self.eat("distinct");
        if distinct&&!matches!(kind,Count|Sum|Avg|Min|Max){return Err("DISTINCT not yet supported for this window function".into());}
        let mut args=Vec::new();
        let mut offset_arg=false;let mut default_arg=false;
        let kind=match kind{
            Ntile(_)=>{let n=self.nonnegative()?;if n==0{return Err("NTILE requires a positive bucket count".into());}Ntile(n)},
            Lag(_)|Lead(_)=>{
                args.push(Scalar::Column(self.name()?));
                if self.take(Token::Comma){
                    offset_arg=true;args.push(self.scalar(0)?);
                    if self.take(Token::Comma){default_arg=true;args.push(self.scalar(0)?);}
                }
                kind
            }
            NthValue(_)=>{
                args.push(Scalar::Column(self.name()?));self.expect(Token::Comma)?;
                let n=self.nonnegative()?;if n==0{return Err("NTH_VALUE requires a positive index".into());}NthValue(n)
            }
            Count if self.take(Token::Star)=>CountStar,
            QuantileCont(..)|QuantileDisc(..)=>{
                args.push(Scalar::Column(self.name()?));self.expect(Token::Comma)?;
                let (n,d)=self.window_probability()?;
                if matches!(kind,QuantileCont(..)){QuantileCont(n,d)}else{QuantileDisc(n,d)}
            }
            Stat(s)=>{
                args.push(Scalar::Column(self.name()?));
                if s.arity()==2{self.expect(Token::Comma)?;args.push(Scalar::Column(self.name()?));}
                Stat(s)
            }
            k if k.has_value()=>{args.push(Scalar::Column(self.name()?));k}
            _=>kind,
        };
        let ignore_nulls=if self.eat("ignore"){self.word("nulls")?;true}
            else{if self.eat("respect"){self.word("nulls")?;}false};
        if ignore_nulls&&!matches!(kind,Lag(_)|Lead(_)|FirstValue|LastValue|NthValue(_)){
            return Err("IGNORE NULLS unsupported for this window function".into());
        }
        self.expect(Token::R)?;
        if distinct&&kind==CountStar{return Err("COUNT(DISTINCT *) is invalid".into());}
        let filtered=self.eat("filter");
        if filtered{
            if !kind.aggregate(){return Err("FILTER requires a window aggregate".into());}
            self.expect(Token::L)?;self.eat("where");
            args.push(self.scalar(0)?);self.expect(Token::R)?;
        }
        self.word("over")?;
        let (parent,mut spec,keys,copying)=if self.take(Token::L){
            let (parent,spec,keys)=self.window_definition()?;
            (parent,spec,keys,true)
        }else{
            (Some(self.ident()?),WindowSpec{kind,partitions:0,descending:0,nulls_first:0,frame:None,
                ignore_nulls,exclude:FrameExclude::None,named:false,distinct,filtered,offset_arg,default_arg},
                Vec::new(),false)
        };
        spec.kind=kind;spec.ignore_nulls=ignore_nulls;spec.distinct=distinct;spec.filtered=filtered;
        spec.offset_arg=offset_arg;spec.default_arg=default_arg;
        args.extend(keys);
        if let Some(name)=parent{
            // Parser-local markers are stripped before the AST is
            // returned. Direct reference and copying have distinct
            // frame semantics in DuckDB.
            spec.named=true;args.push(Scalar::TextLiteral(name));args.push(Scalar::Boolean(copying));
        }else{Self::validate_window(spec)?;}
        Ok(Some(Item::Expression(Scalar::BinaryCall(crate::blob::Function::Window(spec),args))))
    }
    fn window_definition(&mut self)->Result<(Option<String>,WindowSpec,Vec<Scalar>),String>{
        let parent=if matches!(self.peek(),Some(Token::QuotedIdent(_))) || matches!(self.peek(),Some(Token::Word(w)) if !matches!(w.as_str(),"partition"|"order"|"rows"|"range"|"groups"|"exclude")){
            Some(self.ident()?)
        }else{None};
        let mut args=Vec::new();
        let mut partitions=0u8;let mut descending=0u32;let mut nulls_first=0u32;
        if self.eat("partition"){
            self.word("by")?;
            loop{
                if partitions>=32{return Err("window partition key limit".into());}
                args.push(Scalar::Column(self.name()?));partitions+=1;
                if !self.take(Token::Comma){break;}
            }
        }
        if self.eat("order"){
            self.word("by")?;let mut n=0u32;
            loop{
                if n>=32{return Err("window ordering key limit".into());}
                args.push(Scalar::Column(self.name()?));
                if self.eat("desc"){descending|=1u32<<n;}else{self.eat("asc");}
                if self.eat("nulls"){
                    if self.eat("first"){nulls_first|=1u32<<n;}else{self.word("last")?;}
                }
                n+=1;if !self.take(Token::Comma){break;}
            }
        }
        let unit=if self.eat("rows"){Some(FrameUnit::Rows)}
            else if self.eat("groups"){Some(FrameUnit::Groups)}
            else if self.eat("range"){Some(FrameUnit::Range)}else{None};
        let frame=if let Some(unit)=unit{
            let between=self.eat("between");
            let start=self.window_bound(unit)?;
            let end=if between{self.word("and")?;self.window_bound(unit)?}else{FrameBound::Current};
            use FrameBound::*;
            if start==UnboundedFollowing||end==UnboundedPreceding||start.coordinate()>end.coordinate(){
                return Err("invalid window frame bounds".into());
            }
            let interval=[start,end].iter().any(|b|b.interval_offset().is_some());
            if interval&&[start,end].iter().any(|b|b.offset().is_some()){
                return Err("cannot mix numeric and INTERVAL RANGE offsets".into());
            }
            Some(WindowFrame{unit,start,end})
        }else{None};
        let exclude=if self.eat("exclude"){
            if frame.is_none(){return Err("EXCLUDE requires an explicit frame".into());}
            if self.eat("current"){self.word("row")?;FrameExclude::Current}
            else if self.eat("group"){FrameExclude::Group}
            else if self.eat("ties"){FrameExclude::Ties}
            else{self.word("no")?;self.word("others")?;FrameExclude::None}
        }else{FrameExclude::None};
        self.expect(Token::R)?;
        let spec=WindowSpec{kind:WindowKind::RowNumber,partitions,descending,nulls_first,frame,ignore_nulls:false,exclude,named:false,distinct:false,filtered:false,offset_arg:false,default_arg:false};
        if parent.is_none(){Self::validate_window_layout(spec,args.len())?;}
        Ok((parent,spec,args))
    }
    fn validate_window_layout(spec:WindowSpec,keys:usize)->Result<(),String>{
        let order=keys.checked_sub(usize::from(spec.partitions)).ok_or("invalid window layout")?;
        if order>32{return Err("window ordering key limit".into());}
        if let Some(f)=spec.frame{
            if f.unit==FrameUnit::Range&&[f.start,f.end].iter().any(|b|b.is_offset())&&order!=1{
                return Err("RANGE offset requires exactly one ORDER BY column".into());
            }
            if f.unit==FrameUnit::Groups&&order==0{return Err("GROUPS requires ORDER BY".into());}
        }
        Ok(())
    }
    fn inherit_window(name:&str,base:&(WindowSpec,Vec<Scalar>),mut child:WindowSpec,
        local:Vec<Scalar>,copying:bool)->Result<(WindowSpec,Vec<Scalar>),String>{
        let (parent,keys)=base;
        if copying&&parent.frame.is_some(){return Err(format!("cannot copy frame clause of window {name}"));}
        let pp=usize::from(parent.partitions);let cp=usize::from(child.partitions);
        let inherited_order=keys.len().checked_sub(pp).ok_or("invalid inherited window")?;
        let local_order=local.len().checked_sub(cp).ok_or("invalid local window")?;
        if pp!=0&&cp!=0{return Err(format!("cannot override PARTITION BY clause of window {name}"));}
        if inherited_order!=0&&local_order!=0{return Err(format!("cannot override ORDER BY clause of window {name}"));}
        let mut merged=Vec::with_capacity(keys.len()+local.len());
        if cp!=0{merged.extend_from_slice(&local[..cp]);}else{merged.extend_from_slice(&keys[..pp]);child.partitions=parent.partitions;}
        if local_order!=0{merged.extend_from_slice(&local[cp..]);}else{
            merged.extend_from_slice(&keys[pp..]);child.descending=parent.descending;child.nulls_first=parent.nulls_first;
        }
        if !copying{child.frame=parent.frame;child.exclude=parent.exclude;}
        child.named=false;
        Self::validate_window_layout(child,merged.len())?;
        Ok((child,merged))
    }
    fn validate_window(spec:WindowSpec)->Result<(),String>{
        if spec.frame.is_some()&&matches!(spec.kind,WindowKind::Lag(_)|WindowKind::Lead(_)){
            return Err("explicit frames for LAG/LEAD not yet supported".into());
        }
        if spec.exclude!=FrameExclude::None&&!spec.kind.framed(){
            return Err("EXCLUDE requires a frame-sensitive window function".into());
        }
        Ok(())
    }

    fn item(&mut self)->Result<Item,String>{
        if let Some(window)=self.window_item()?{return Ok(window);}
        if self.take(Token::Star){return Ok(Item::Star);}
        if let Some(spec)=self.regex_function()?{return Ok(Item::Regex(spec));}
        if let Some(spec)=self.text_transform()?{return Ok(Item::TextTransform(spec));}
        // Keep the dictionary fast path for standalone column/literal
        // predicates. Other arguments and composed expressions use Scalar.
        let pattern_start=self.at;
        if let Ok(Some(spec))=self.pattern_function(){
            if matches!(self.peek(),None|Some(Token::Comma|Token::R|Token::Semi))||
                matches!(self.peek(),Some(Token::Word(w)) if matches!(w.as_str(),"as"|"from"|"where"|"group"|"having"|"qualify"|"order"|"limit"|"offset"|"union"|"intersect"|"except")){
                return Ok(Item::Pattern(spec));
            }
        }
        self.at=pattern_start;
        // Simple named-column pattern projections use the same binder
        // as WHERE. Leave every other scalar expression untouched.
        let saved=self.at;
        if matches!(self.peek(),Some(Token::Word(_)|Token::QuotedIdent(_))){
            if let Ok(name)=self.name(){
                if let Ok(Some(spec))=self.pattern_after(name){
                    // Preserve the dictionary fast path for a standalone
                    // literal pattern; otherwise use the scalar grammar.
                    if !matches!(self.peek(),Some(Token::Word(w)) if w=="and"||w=="or"||w=="is"){
                        return Ok(Item::Pattern(spec));
                    }
                }
            }
        }
        self.at=saved;
        if matches!(self.peek(),Some(Token::Word(w)) if !matches!(w.as_str(),"cast"|"try_cast"|"not"|"exists"|"extract"|"position"|"add"|"subtract"|"multiply"|"date_part"|"datepart"|"date_trunc"|"datetrunc"|"date_diff"|"datediff"|"date_sub"|"datesub") && crate::temporal::Part::named_function(w).is_none() && crate::temporal::CalendarCall::parse(w).is_none() && crate::blob::Function::parse(w).is_none() && crate::list::Function::parse(w).is_none()) &&
            self.tokens.get(self.at+1)==Some(&Token::L){
            let word=self.ident()?;self.expect(Token::L)?;
            if let Some(stat)=crate::statistics::Statistic::parse(&word){
                let mut args=vec![Scalar::Column(self.name()?)];
                if stat.arity()==2{self.expect(Token::Comma)?;args.push(Scalar::Column(self.name()?));}
                self.expect(Token::R)?;
                return Ok(Item::Expression(Scalar::ListCall(crate::list::Function::Statistical(stat),args)));
            }
            let agg=match word.as_str(){"count"=>Agg::Count,"sum"=>Agg::Sum,
                "min"=>Agg::Min,"max"=>Agg::Max,"avg"=>Agg::Avg,_=>return Err("unsupported aggregate or function".into())};
            if self.eat("distinct"){
                let e=self.scalar(0)?;self.expect(Token::R)?;
                return Ok(match e{
                    Scalar::Column(n)=>Item::Aggregate(agg,Some(n)),
                    e=>Item::AggregateExpression(agg,e),
                });
            }
            if self.take(Token::Star){
                if agg!=Agg::Count{return Err("only COUNT accepts *".into());}
                self.expect(Token::R)?;return Ok(Item::Aggregate(agg,None));
            }
            let e=self.scalar(0)?;self.expect(Token::R)?;
            return Ok(match e{
                Scalar::Column(n)=>Item::Aggregate(agg,Some(n)),
                e=>Item::AggregateExpression(agg,e),
            });
        }
        Ok(match self.scalar(0)?{
            Scalar::Column(n)=>Item::Column(n),
            e=>Item::Expression(e),
        })
    }
    fn node(&mut self)->Result<(),String>{
        self.boolean_nodes+=1;
        if self.boolean_nodes>256{Err("Boolean expression too large".into())}else{Ok(())}
    }
    fn atom(&mut self,depth:usize)->Result<Condition,String>{
        if depth>64{return Err("Boolean nesting too deep".into());}
        self.node()?;
        if self.eat("not"){return Ok(Condition::Not(Box::new(self.atom(depth+1)?)));}
        if self.take(Token::L){let c=self.disjunction(depth+1)?;self.expect(Token::R)?;return Ok(c);}
        if self.eat("exists"){
            self.expect(Token::L)?;
            let Scalar::TextLiteral(source)=self.subquery_source()?else{return Err("invalid EXISTS source".into());};
            return Ok(Condition::SubqueryExists(source));
        }
        if let Some(spec)=self.regex_function()?{return Ok(Condition::Regex(spec));}
        if let Some(spec)=self.pattern_function()?{return Ok(Condition::Pattern(spec));}
        let n=if self.having_aggregates.is_some()&&matches!(self.peek(),Some(Token::Word(w)) if matches!(w.as_str(),"count"|"sum"|"min"|"max"|"avg"))&&self.tokens.get(self.at+1)==Some(&Token::L){
            let distinct=matches!(self.tokens.get(self.at+2),Some(Token::Word(w)) if w=="distinct");
            let item=self.item()?;
            if !matches!(&item,Item::Aggregate(..)|Item::AggregateExpression(..)){return Err("HAVING requires aggregate reference".into());}
            let aggregates=self.having_aggregates.as_mut().expect("HAVING scope");
            if aggregates.len()>=32{return Err("HAVING aggregate limit".into());}
            let name=format!("\0.having_{}",aggregates.len());
            aggregates.push((name.clone(),item,distinct));
            Name{qualifier:None,column:name}
        }else{self.name()?};
        if let Some(spec)=self.pattern_after(n.clone())?{return Ok(Condition::Pattern(spec));}
        if self.eat("is"){
            let not=self.eat("not");
            if self.eat("distinct"){
                self.word("from")?;
                // Lower to a two-valued expression using existing
                // exact literal comparison and null-mask operators.
                // For a non-NULL RHS: NOT NULL AND equality.
                let eq=self.comparison_literal(n.clone(),Compare::Eq)?;
                let same=if matches!(&eq,Condition::Compare(_,_,None)){
                    Condition::IsNull(n)
                }else{
                    self.node()?;self.node()?;self.node()?;
                    Condition::And(Box::new(Condition::Not(Box::new(Condition::IsNull(n)))),Box::new(eq))
                };
                return Ok(if not{same}else{self.node()?;Condition::Not(Box::new(same))});
            }
            self.word("null")?;
            let c=Condition::IsNull(n);
            return Ok(if not{Condition::Not(Box::new(c))}else{c});
        }
        // Lower literal range and tuple membership to the existing exact
        // three-valued comparison DAG, before binding physical coordinates.
        // NOT must wrap the entire predicate; NULL is never a match.
        let saved=self.at;let negated=self.eat("not");
        let range=if self.eat("between"){
            let lower=self.comparison_literal(n.clone(),Compare::Ge)?;
            self.word("and")?;
            let upper=self.comparison_literal(n.clone(),Compare::Le)?;
            self.node()?;self.node()?;
            Some(Condition::And(Box::new(lower),Box::new(upper)))
        }else if self.eat("in"){
            self.expect(Token::L)?;
            if self.subquery_start(){
                let Scalar::TextLiteral(source)=self.subquery_source()?else{return Err("invalid IN source".into());};
                return Ok(Condition::SubqueryCompare(n,if negated{Compare::Ne}else{Compare::Eq},negated,source));
            }
            let mut terms=vec![self.comparison_literal(n.clone(),Compare::Eq)?];
            while self.take(Token::Comma){
                // Charge both the additional leaf and its OR node.
                self.node()?;self.node()?;
                terms.push(self.comparison_literal(n.clone(),Compare::Eq)?);
            }
            self.expect(Token::R)?;
            Some(Self::membership_tree(terms))
        }else{None};
        if let Some(c)=range{
            return if negated{self.node()?;Ok(Condition::Not(Box::new(c)))}else{Ok(c)};
        }
        self.at=saved;
        if !matches!(self.peek(),Some(Token::Op(_))){return Ok(Condition::Truth(n));}
        let Some(Token::Op(op))=self.next()else{unreachable!()};
        let all=self.eat("all");
        if all||self.eat("any")||self.eat("some"){
            self.expect(Token::L)?;
            let Scalar::TextLiteral(source)=self.subquery_source()?else{return Err("invalid quantified source".into());};
            return Ok(Condition::SubqueryCompare(n,op,all,source));
        }
        // Qualified RHS columns permit an explicit correlation edge.
        // Ordinary literals, including NULL/TRUE/FALSE, keep their
        // original grammar. General column predicates still require
        // a dedicated binder and are not lowered as literals.
        if matches!(self.peek(),Some(Token::Word(_)|Token::QuotedIdent(_)))&&self.tokens.get(self.at+1)==Some(&Token::Dot){
            return Ok(Condition::ColumnCompare(n,op,self.name()?));
        }
        self.comparison_literal(n,op)
    }
    fn comparison_literal(&mut self,n:Name,op:Compare)->Result<Condition,String>{
        if self.peek()==Some(&Token::LB){return Ok(Condition::TextCompare(n,op,self.sequence_literal()?.0));}
        if matches!(self.peek(),Some(Token::Text(_))){
            return Ok(Condition::TextCompare(n,op,self.text_literal()?));
        }
        if let Some(v)=self.real_literal(){return Ok(Condition::RealCompare(n,op,v));}
        Ok(Condition::Compare(n,op,self.literal()?))
    }
    // A balanced OR tree avoids linear recursion depth for long tuples.
    // The parser charges all leaves/internal nodes before constructing it.
    fn membership_tree(mut terms:Vec<Condition>)->Condition{
        if terms.len()==1{return terms.pop().expect("nonempty IN tuple");}
        let right=terms.split_off(terms.len()/2);
        Condition::Or(Box::new(Self::membership_tree(terms)),Box::new(Self::membership_tree(right)))
    }
    fn conjunction(&mut self,depth:usize)->Result<Condition,String>{
        let mut c=self.atom(depth)?;
        while self.eat("and"){self.node()?;c=Condition::And(Box::new(c),Box::new(self.atom(depth)?));}
        Ok(c)
    }
    fn disjunction(&mut self,depth:usize)->Result<Condition,String>{
        let mut c=self.conjunction(depth)?;
        while self.eat("or"){self.node()?;c=Condition::Or(Box::new(c),Box::new(self.conjunction(depth)?));}
        Ok(c)
    }
    fn nonnegative(&mut self)->Result<usize,String>{
        self.take(Token::Plus);
        match self.next(){Some(Token::Int(n))=>usize::try_from(n).map_err(|_|"expected nonnegative integer".into()),_=>Err("expected nonnegative integer".into())}
    }
    // INTERSECT binds more tightly than UNION and EXCEPT. Each
    // level is left associative; a single final tail applies to the
    // whole compound, not the last operand.
    // WITH is a query-local prefix, not a catalog mutation.
    fn query(&mut self)->Result<Select,String>{
        if self.eat("with"){self.with_select()}
        else{let head=self.query_head()?;self.select_compound(head)}
    }
    fn query_head(&mut self)->Result<QueryHead,String>{
        if self.take(Token::L){Ok(QueryHead::Grouped)}
        else if self.eat("values"){Ok(QueryHead::Values)}
        else if self.eat("table"){Ok(QueryHead::Table)}
        else{self.word("select")?;Ok(QueryHead::Select)}
    }
    fn with_select(&mut self)->Result<Select,String>{
        if self.with_depth>=16{return Err("nested WITH depth limit".into());}
        self.with_depth+=1;
        let result=self.with_select_inner();
        self.with_depth-=1;
        result
    }
    fn with_select_inner(&mut self)->Result<Select,String>{
        let recursive=self.eat("recursive");
        let mut ctes=Vec::new();
        let mut names=std::collections::BTreeSet::new();
        loop{
            if ctes.len()>=32{return Err("CTE count limit".into());}
            let name=self.ident()?;
            if !names.insert(name.clone()){return Err("duplicate CTE name".into());}
            let columns=if self.take(Token::L){
                let mut columns=vec![self.ident()?];
                while self.take(Token::Comma){
                    if columns.len()>=256{return Err("CTE column limit".into());}
                    columns.push(self.ident()?);
                }
                self.expect(Token::R)?;Some(columns)
            }else{None};
            let mut payload=Vec::new();
            let key=if self.eat("using"){
                if !recursive{return Err("USING KEY requires WITH RECURSIVE".into());}
                self.word("key")?;self.expect(Token::L)?;
                let mut key=Vec::new();
                loop{
                    let n=self.ident()?;
                    if self.take(Token::L){
                        let kind=match n.as_str(){
                            "min"=>Agg::Min,"max"=>Agg::Max,"sum"=>Agg::Sum,"count"=>Agg::Count,
                            _=>return Err("recursive payload aggregate currently supports MIN, MAX, SUM and COUNT".into()),
                        };
                        if payload.len()>=256{return Err("recursive payload width limit".into());}
                        let column=self.ident()?;self.expect(Token::R)?;
                        payload.push((column,kind));
                    }else{
                        if key.len()>=MAX_KEY_COLUMNS{return Err("recursive key width limit".into());}
                        key.push(n);
                    }
                    if !self.take(Token::Comma){break;}
                }
                self.expect(Token::R)?;
                if key.is_empty(){return Err("USING KEY requires a key column".into());}
                Some(key)
            }else{None};
            self.word("as")?;
            // NOT MATERIALIZED is a planning hint. The bounded engine
            // still shares a query-local relation when inlining is
            // unavailable; do not duplicate volatile expressions.
            if self.eat("not"){self.word("materialized")?;}else{self.eat("materialized");}
            self.expect(Token::L)?;
            let source=self.query()?;
            self.expect(Token::R)?;
            ctes.push(Cte{name,columns,source,recursive,key,payload});
            if !self.take(Token::Comma){break;}
        }
        let head=self.query_head()?;
        let mut query=self.select_compound(head)?;query.ctes=ctes;Ok(query)
    }
    fn select(&mut self)->Result<Select,String>{self.select_compound(QueryHead::Select)}
    fn select_compound(&mut self,head:QueryHead)->Result<Select,String>{
        let mut budget=32;
        let mut select=self.set_term(&mut budget,head)?;
        loop{
            let kind=if self.eat("union"){SetKind::Union}
                else if self.eat("except"){SetKind::Except}else{break;};
            budget=budget.checked_sub(1).ok_or("set operation limit")?;
            let all=self.eat("all");if !all{self.eat("distinct");}
            let by_name=if kind==SetKind::Union&&self.eat("by"){self.word("name")?;true}else{false};
            let head=self.query_head()?;
            select.set_ops.push((SetOp{kind,all,by_name},self.set_term(&mut budget,head)?));
        }
        let (order,limit,offset)=self.select_tail()?;
        select.order=order;select.limit=limit;select.offset=offset;
        Ok(select)
    }
    fn set_term(&mut self,budget:&mut usize,head:QueryHead)->Result<Select,String>{
        let mut select=self.query_core(head)?;
        while self.eat("intersect"){
            *budget=budget.checked_sub(1).ok_or("set operation limit")?;
            let all=self.eat("all");if !all{self.eat("distinct");}
            let head=self.query_head()?;
            let rhs=self.query_core(head)?;
            select.set_ops.push((SetOp{kind:SetKind::Intersect,all,by_name:false},rhs));
        }
        Ok(select)
    }
    fn query_core(&mut self,head:QueryHead)->Result<Select,String>{
        match head{
            QueryHead::Select=>self.select_core(),
            QueryHead::Values=>self.values_core(),
            QueryHead::Table|QueryHead::Grouped=>{
                // Parentheses define a separate query scope, including
                // its ORDER/LIMIT/OFFSET and WITH definitions. Keep it
                // as one operand rather than flattening its bag.
                let relation=if matches!(head,QueryHead::Grouped){
                    let mut i=self.at;
                    while self.tokens.get(i)==Some(&Token::L){i+=1;}
                    if !matches!(self.tokens.get(i),Some(Token::Word(w)) if matches!(w.as_str(),"select"|"values"|"table"|"with")){
                        return Err("expected query inside set operand parentheses".into());
                    }
                    let Scalar::TextLiteral(query)=self.capture_query_tokens()?else{return Err("invalid grouped query".into());};
                    Relation{table:"\0.derived".into(),alias:"\0.set_operand".into(),json_source:None,
                        series_source:None,unnest_source:None,ppr_source:None,
                        derived:Some(DerivedSource{query,columns:None,lateral:false})}
                }else{self.relation()?};
                Ok(Select{main_tables:Vec::new(),ctes:Vec::new(),set_ops:Vec::new(),distinct:None,distinct_args:vec![false],
                    items:vec![Item::Star],relations:vec![relation],equalities:Vec::new(),range_comparisons:Vec::new(),
                    join_expressions:Vec::new(),join_predicates:Vec::new(),asof:false,positional:false,
                    using_join:None,using_columns:Vec::new(),joins:Vec::new(),filter:None,groups:Vec::new(),
                    grouping_sets:None,having:None,qualify:None,aliases:vec![None],
                    order:Vec::new(),limit:None,offset:0})
            }
        }
    }
    // VALUES is a bag of scalar rows. Reuse scalar projection and
    // positional UNION ALL type alignment. A multirow right operand
    // remains nested, so EXCEPT/INTERSECT see the whole input bag.
    fn values_core(&mut self)->Result<Select,String>{
        fn unit(items:Vec<Item>)->Select{
            let width=items.len();
            Select{main_tables:Vec::new(),ctes:Vec::new(),set_ops:Vec::new(),distinct:None,distinct_args:vec![false;width],
                items,relations:vec![Relation{table:"range".into(),alias:"\0.scalar_unit".into(),json_source:None,
                    series_source:Some(SeriesSource{args:vec![Some(1)],input_columns:vec![None],
                        temporal:None,inclusive:false,ordinality:false,columns:Some(vec!["_scalar_unit".into()])}),
                    unnest_source:None,ppr_source:None,derived:None}],
                equalities:Vec::new(),range_comparisons:Vec::new(),join_expressions:Vec::new(),
                join_predicates:Vec::new(),asof:false,positional:false,using_join:None,using_columns:Vec::new(),
                joins:Vec::new(),filter:None,groups:Vec::new(),grouping_sets:None,having:None,qualify:None,
                aliases:(0..width).map(|i|Some(format!("col{i}"))).collect(),
                order:Vec::new(),limit:None,offset:0}
        }
        let mut first:Option<Select>=None;
        let outside_nodes=self.scalar_nodes;
        loop{
            // Each row has its own expression budget. The statement
            // also has a separately metered total VALUES node budget.
            self.scalar_nodes=0;
            self.expect(Token::L)?;
            let mut items=Vec::new();
            loop{
                if items.len()>=256{return Err("VALUES column limit".into());}
                items.push(Item::Expression(self.scalar(0)?));
                if !self.take(Token::Comma){break;}
            }
            self.expect(Token::R)?;
            self.values_nodes=self.values_nodes.checked_add(self.scalar_nodes).ok_or("VALUES expression count overflow")?;
            if self.values_nodes>65_536{return Err("VALUES statement expression limit".into());}
            self.scalar_nodes=outside_nodes;
            let row=unit(items);
            if let Some(q)=&mut first{
                if q.items.len()!=row.items.len(){return Err("VALUES row width mismatch".into());}
                if q.set_ops.len()>=1023{return Err("VALUES row limit".into());}
                q.set_ops.push((SetOp{kind:SetKind::Union,all:true,by_name:false},row));
            }else{first=Some(row);}
            if !self.take(Token::Comma){break;}
        }
        Ok(first.expect("at least one VALUES row"))
    }
    fn select_core(&mut self)->Result<Select,String>{
        let distinct=if self.eat("distinct"){
            let mut columns=Vec::new();
            if self.eat("on"){
                self.expect(Token::L)?;
                columns.push(self.name()?);
                while self.take(Token::Comma){
                    if columns.len()>=256{return Err("DISTINCT ON column limit".into());}
                    columns.push(self.name()?);
                }
                self.expect(Token::R)?;
            }
            Some(columns)
        }else{self.eat("all");None};
        let mut items=Vec::new();let mut aliases=Vec::new();let mut distinct_args=Vec::new();
        loop{
            // The aggregate grammar admits DISTINCT only directly
            // after a recognized aggregate's opening parenthesis.
            let distinct_arg=matches!(self.peek(),Some(Token::Word(w)) if matches!(w.as_str(),"count"|"sum"|"min"|"max"|"avg"))
                &&self.tokens.get(self.at+1)==Some(&Token::L)
                &&matches!(self.tokens.get(self.at+2),Some(Token::Word(w)) if w=="distinct");
            let item=self.item()?;
            let alias=if self.eat("as"){
                if matches!(&item,Item::Star){return Err("cannot alias star".into());}
                Some(self.ident()?)
            }else{None};
            let window=matches!(&item,Item::Expression(Scalar::BinaryCall(crate::blob::Function::Window(_),_)));
            items.push(item);aliases.push(alias);distinct_args.push(distinct_arg&&!window);
            if !self.take(Token::Comma){break;}
        }
        let first=if self.eat("from"){self.relation()?}
        else if items.iter().any(|i|matches!(i,Item::Expression(Scalar::ListCall(crate::list::Function::Unnest,_)))){
            Relation{table:"\0.unnest_unit".into(),alias:"\0.unnest_unit".into(),json_source:None,series_source:None,unnest_source:None,ppr_source:None,derived:None}
        }else{
            // A SELECT of scalar expressions has one implicit row.
            // Reuse the native series source, with an internal alias
            // and column that cannot be named by the SQL lexer.
            if items.iter().any(|i|matches!(i,Item::Star|Item::Aggregate(..)|Item::AggregateExpression(..))||
                matches!(i,Item::Column(n) if n.qualifier.is_none())){
                return Err("FROM required for column or aggregate projection".into());
            }
            Relation{table:"range".into(),alias:"\0.scalar_unit".into(),json_source:None,
                series_source:Some(SeriesSource{args:vec![Some(1)],input_columns:vec![None],
                    temporal:None,inclusive:false,ordinality:false,columns:Some(vec!["_scalar_unit".into()])}),
                unnest_source:None,ppr_source:None,derived:None}
        };
        let mut relations=vec![first];let mut equalities=Vec::new();let mut range_comparisons=Vec::new();let mut joins=Vec::new();
        let mut join_expressions=Vec::new();let mut join_predicates=Vec::new();let mut asof=false;let mut positional=false;let mut using_join=None;
        loop{
            let comma=self.take(Token::Comma);
            let cross=if !comma&&self.eat("cross"){self.word("join")?;true}else{false};
            if comma||cross{
                let lateral=self.eat("lateral");
                let mut relation=self.relation()?;
                if lateral&&relation.derived.is_some(){
                    relation.derived.as_mut().expect("derived input").lateral=true;
                    relations.push(relation);joins.push(JoinType::Inner);
                    if relations.len()>16{return Err("derived LATERAL chain input limit".into());}
                    continue;
                }
                let expansion=relation.json_source.is_some()||relation.unnest_source.is_some()||relation.series_source.is_some();
                if lateral||expansion{
                    if relations.len()!=1||!expansion{return Err("lateral expansion requires one preceding table and a supported table function".into());}
                    relations.push(relation);joins.push(JoinType::Inner);break;
                }
                relations.push(relation);joins.push(JoinType::Inner);
                if relations.len()>16{return Err("too many relations".into());}
                continue;
            }
            if self.eat("positional"){
                if !joins.is_empty(){return Err("POSITIONAL currently requires exactly two inputs".into());}
                self.word("join")?;relations.push(self.relation()?);
                joins.push(JoinType::Full);positional=true;continue;
            }
            let natural=self.eat("natural");
            let this_asof=self.eat("asof");
            if natural&&this_asof{return Err("NATURAL ASOF is not supported".into());}
            let explicit=if self.eat("inner"){Some(JoinType::Inner)}
                else if self.eat("left"){Some(JoinType::Left)}
                else if self.eat("right"){Some(JoinType::Right)}
                else if self.eat("full"){Some(JoinType::Full)}
                else if self.eat("semi"){Some(JoinType::Semi)}
                else if self.eat("anti"){Some(JoinType::Anti)}
                else{None};
            if explicit.is_some_and(JoinType::outer){self.eat("outer");}
            if !self.eat("join"){if explicit.is_some()||this_asof||natural{return Err("expected JOIN".into());}break;}
            if this_asof{
                if !joins.is_empty(){
                    return Err("ASOF currently supports two inputs".into());
                }
                asof=true;
            }
            joins.push(explicit.unwrap_or(JoinType::Inner));
            let lateral=self.eat("lateral");
            relations.push(self.relation()?);
            if relations.len()>16{return Err("too many relations".into());}
            if natural||self.eat("using"){
                if lateral{return Err("LATERAL USING/NATURAL is not supported".into());}
                let stage=relations.len()-1;
                let keys=if natural{Vec::new()}else{
                    self.expect(Token::L)?;
                    let mut keys=vec![self.ident()?];
                    while self.take(Token::Comma){
                        if keys.len()>=64{return Err("USING key limit".into());}
                        let k=self.ident()?;
                        if keys.contains(&k){return Err("duplicate USING column".into());}
                        keys.push(k);
                    }
                    self.expect(Token::R)?;keys
                };
                using_join.get_or_insert_with(Vec::new).push((stage,keys));
                continue;
            }
            self.word("on")?;
            if lateral{
                if !this_asof&&matches!(joins.last(),Some(JoinType::Inner|JoinType::Left))&&relations.last().is_some_and(|r|r.derived.is_some()){
                    relations.last_mut().expect("right input").derived.as_mut().expect("derived input").lateral=true;
                    // The ordinary ON parser below binds the right
                    // output, not the inner SELECT's private columns.
                }else{
                    if relations.len()!=2||(relations[1].json_source.is_none()&&relations[1].unnest_source.is_none()&&relations[1].series_source.is_none())||!matches!(joins[0],JoinType::Inner|JoinType::Left){
                        return Err("unsupported LATERAL join shape".into());
                    }
                    self.word("true")?;break;
                }
            }
            let stage=relations.len()-1;
            // Parse the full Boolean expression, but extract only
            // top-level conjuncts; never push a leaf through OR or NOT.
            let predicate=self.scalar(0)?;
            let mut pending=vec![predicate];
            while let Some(p)=pending.pop(){
                match p{
                    Scalar::Logic(true,a,b)=>{pending.push(*b);pending.push(*a);}
                    Scalar::ListCall(crate::list::Function::Comparison(op),args) if args.len()==2=>{
                        let mut args=args.into_iter();let a=args.next().unwrap();let b=args.next().unwrap();
                        let la=join_operand_alias(&a);let ra=join_operand_alias(&b);
                        if let (Ok(la),Ok(ra))=(la,ra){
                            // A qualified reference outside the local FROM
                            // scope may be an enclosing LATERAL parameter.
                            // Keep it in its original stage predicate; the
                            // ordinary binder still rejects unknown aliases.
                            let local=[la,ra].into_iter().flatten().all(|alias|relations.iter().any(|r|r.alias==alias));
                            let separable=local&&match (la,ra){
                                (Some(l),Some(r))=>l!=r&&(relations[stage].alias==l||relations[stage].alias==r),
                                _=>true,
                            };
                            if separable{
                                if let (Scalar::Column(a),Scalar::Column(b))=(&a,&b){
                                    if op==Compare::Eq{equalities.push((a.clone(),b.clone()));}
                                    else{range_comparisons.push((a.clone(),op,b.clone()));}
                                }else{
                                    if join_expressions.len()>=32{return Err("computed JOIN condition limit".into());}
                                    join_expressions.push((stage,a,op,b));
                                }
                                continue;
                            }
                        }
                        join_predicates.push((stage,Scalar::ListCall(crate::list::Function::Comparison(op),vec![a,b])));
                    }
                    Scalar::Boolean(true) if joins.last()==Some(&JoinType::Inner)||
                        relations[stage].derived.as_ref().is_some_and(|d|d.lateral)=>{},
                    Scalar::Boolean(v)=>join_expressions.push((stage,Scalar::Boolean(true),Compare::Eq,Scalar::Boolean(v))),
                    Scalar::Literal(None)=>join_expressions.push((stage,Scalar::Boolean(true),Compare::Eq,Scalar::Boolean(false))),
                    p=>join_predicates.push((stage,p)),
                }
                if join_predicates.len()>32||join_expressions.len()>32{return Err("JOIN condition limit".into());}
            }
        }
        if relations.len()>2&&relations.iter().any(|r|r.derived.as_ref().is_some_and(|d|d.lateral))&&
            (relations.len()>16||asof||positional||using_join.is_some()||
             relations.iter().any(|r|r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some())){
            return Err("derived LATERAL chains require up to sixteen ordinary or derived inputs with ON or CROSS".into());
        }
        if relations.len()>2&&joins.iter().any(|j|*j!=JoinType::Inner){
            if relations.len()>16||asof||positional||
                relations.iter().any(|r|r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some()){
                return Err("non-INNER JOIN chains require up to sixteen ordinary or derived inputs with separable ON comparisons".into());
            }
        }
        if positional&&(relations.len()!=2||relations.iter().any(|r|r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some())){
            return Err("POSITIONAL requires two ordinary or derived inputs".into());
        }
        if using_join.is_some()&&(relations.len()>16||positional||(asof&&relations.len()!=2)||relations.iter().any(|r|r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some())){
            return Err("USING/NATURAL requires two to sixteen ordinary or derived inputs".into());
        }
        if asof&&(relations.len()!=2||relations.iter().any(|r|r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some())){
            return Err("ASOF requires two ordinary or derived inputs".into());
        }
        if !join_predicates.is_empty()&&(relations.len()>16||relations.iter().any(|r|r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some())){
            return Err("general Boolean JOIN requires two to sixteen ordinary or derived inputs".into());
        }
        if (!range_comparisons.is_empty()||!join_expressions.is_empty())&&(relations.len()>16||relations.iter().any(|r|r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some())){
            return Err("comparison JOIN requires two to sixteen ordinary or derived inputs".into());
        }
        let filter=if self.eat("where"){Some(self.disjunction(0)?)}else{None};
        let mut groups=Vec::new();let mut grouping_sets=None;
        if self.eat("group"){
            self.word("by")?;
            if self.eat("all"){
                let mut expand=false;
                for item in &items{
                    match item{
                        Item::Column(n)=>{if !groups.contains(n){groups.push(n.clone());}},
                        Item::Aggregate(..)|Item::AggregateExpression(..)=>{},
                        Item::Expression(Scalar::ListCall(crate::list::Function::Statistical(_),_))=>{},
                        Item::Expression(Scalar::BinaryCall(crate::blob::Function::Window(_),_))=>
                            return Err("GROUP BY ALL does not accept a window grouping key".into()),
                        Item::Expression(_)|Item::Star=>expand=true,
                        _=>return Err("unsupported specialized GROUP BY ALL expression".into()),
                    }
                }
                if expand{
                    if relations.len()>1&&(asof||using_join.is_some()||
                        relations.iter().any(|r|r.derived.as_ref().is_some_and(|d|d.lateral)||
                            r.json_source.is_some()||r.unnest_source.is_some()||r.series_source.is_some()||r.ppr_source.is_some())){
                        return Err("computed or star GROUP BY ALL currently requires ordinary ON, CROSS or POSITIONAL inputs".into());
                    }
                    groups.push(Name{qualifier:None,column:GROUP_ALL_EXPANSION.into()});
                }
            }else if self.eat("grouping"){
                self.word("sets")?;self.expect(Token::L)?;
                let mut sets=Vec::new();
                loop{
                    if sets.len()>=MAX_GROUPING_SETS{return Err("grouping set limit".into());}
                    let set=if self.take(Token::L){
                        let mut keys=Vec::new();
                        if !self.take(Token::R){
                            loop{keys.push(self.name()?);if keys.len()>64{return Err("group key limit".into());}if !self.take(Token::Comma){break;}}
                            self.expect(Token::R)?;
                        }
                        keys
                    }else{vec![self.name()?]};
                    for key in &set{if !groups.contains(key){groups.push(key.clone());}}
                    sets.push(set);
                    if !self.take(Token::Comma){break;}
                }
                self.expect(Token::R)?;grouping_sets=Some(sets);
            }else{
                let rollup=self.eat("rollup");let cube=!rollup&&self.eat("cube");
                if rollup||cube{
                    self.expect(Token::L)?;
                    if !self.take(Token::R){
                        loop{
                            if groups.len()>=64{return Err("group key limit".into());}
                            groups.push(self.name()?);if !self.take(Token::Comma){break;}
                        }
                        self.expect(Token::R)?;
                    }
                    if groups.iter().enumerate().any(|(i,k)|groups[..i].contains(k)){return Err("duplicate ROLLUP/CUBE key".into());}
                    let sets=if rollup{
                        if groups.len()+1>MAX_GROUPING_SETS{return Err("ROLLUP set limit".into());}
                        (0..=groups.len()).rev().map(|n|groups[..n].to_vec()).collect()
                    }else{
                        if groups.len()>6{return Err("CUBE set limit".into());}
                        (0..(1usize<<groups.len())).rev().map(|mask|groups.iter().enumerate()
                            .filter_map(|(i,k)|((mask>>i)&1!=0).then(||k.clone())).collect()).collect()
                    };
                    grouping_sets=Some(sets);
                }else{
                    groups.push(self.name()?);
                    while self.take(Token::Comma){groups.push(self.name()?);}
                }
            }
        }
        let having=if self.eat("having"){
            self.having_aggregates=Some(Vec::new());
            let predicate=self.disjunction(0)?;
            Some(HavingSpec{predicate,aggregates:self.having_aggregates.take().expect("HAVING scope")})
        }else{None};
        let mut windows=std::collections::BTreeMap::new();
        if self.eat("window"){
            loop{
                if windows.len()>=64{return Err("named window limit".into());}
                let name=self.ident()?;self.word("as")?;self.expect(Token::L)?;
                let (parent,spec,keys)=self.window_definition()?;
                let definition=if let Some(parent)=parent{
                    let base=windows.get(&parent).ok_or_else(||format!("window {parent} does not exist"))?;
                    Self::inherit_window(&parent,base,spec,keys,true)?
                }else{(spec,keys)};
                if windows.insert(name,definition).is_some(){return Err("duplicate window name".into());}
                if !self.take(Token::Comma){break;}
            }
        }
        for item in &mut items{
            if let Item::Expression(Scalar::BinaryCall(crate::blob::Function::Window(spec),args))=item{
                if spec.named{
                    let Some(Scalar::Boolean(copying))=args.pop()else{return Err("invalid window reference mode".into());};
                    let Some(Scalar::TextLiteral(name))=args.pop()else{return Err("invalid window reference".into());};
                    let base=windows.get(&name).ok_or_else(||format!("unknown window {name}"))?;
                    let payload=spec.kind.payload_count()+usize::from(spec.offset_arg)+usize::from(spec.default_arg)+usize::from(spec.filtered);
                    if args.len()<payload{return Err("invalid window argument layout".into());}
                    let local=args.split_off(payload);
                    let (resolved,keys)=Self::inherit_window(&name,base,*spec,local,copying)?;
                    Self::validate_window(resolved)?;*spec=resolved;
                    args.extend(keys);
                }
            }
        }
        let qualify=if self.eat("qualify"){Some(self.disjunction(0)?)}else{None};
        if qualify.is_some()&&!items.iter().any(|i|matches!(i,Item::Expression(Scalar::BinaryCall(crate::blob::Function::Window(_),_)))){
            return Err("QUALIFY requires a projected window function".into());
        }
        Ok(Select{main_tables:Vec::new(),ctes:Vec::new(),set_ops:Vec::new(),distinct,distinct_args,items,relations,equalities,range_comparisons,join_expressions,join_predicates,asof,positional,using_join,using_columns:Vec::new(),joins,filter,groups,grouping_sets,having,qualify,aliases,
            order:Vec::new(),limit:None,offset:0})
    }
    fn select_tail(&mut self)->Result<(Vec<Order>,Option<usize>,usize),String>{
        let mut order=Vec::new();
        if self.eat("order"){
            self.word("by")?;
            loop{
                let key=if self.eat("all"){OrderKey::All}
                else if matches!(self.peek(),Some(Token::Int(_))){
                    let pos=self.nonnegative()?;
                    if pos==0{return Err("ORDER BY position starts at 1".into());}
                    OrderKey::Position(pos-1)
                }else{OrderKey::Column(self.name()?)};
                let descending=self.eat("desc");
                if !descending{self.eat("asc");}
                let nulls_first=if self.eat("nulls"){
                    if self.eat("first"){true}else{self.word("last")?;false}
                }else{false};
                order.push(Order{key,descending,nulls_first});
                if !self.take(Token::Comma){break;}
            }
            if order.len()>1 && order.iter().any(|o|matches!(&o.key,OrderKey::All)){
                return Err("ORDER BY ALL must be used alone".into());
            }
        }
        let mut limit=None;let mut offset=0;let mut seen_limit=false;let mut seen_offset=false;
        loop{
            if !seen_limit && self.eat("limit"){
                seen_limit=true;
                if !self.eat("all"){limit=Some(self.nonnegative()?);}
            }else if !seen_offset && self.eat("offset"){
                seen_offset=true;offset=self.nonnegative()?;
                if !self.eat("rows"){self.eat("row");}
            }else{break;}
        }
        Ok((order,limit,offset))
    }
    fn statement(&mut self)->Result<Statement,String>{
        if self.eat("begin"){
            if !self.eat("transaction"){self.eat("work");}
            Ok(Statement::Begin)
        }else if self.eat("start"){
            self.word("transaction")?;Ok(Statement::Begin)
        }else if self.eat("commit"){
            if !self.eat("transaction"){self.eat("work");}Ok(Statement::Commit)
        }else if self.eat("rollback")||self.eat("abort"){
            if !self.eat("transaction"){self.eat("work");}Ok(Statement::Rollback)
        }else if self.eat("create"){
            if self.eat("type"){
                let name=self.base_object_name()?;
                self.word("as")?;
                let ty=self.logical_type()?;
                return Ok(Statement::CreateType(name,ty));
            }
            self.word("table")?;
            let conditional=if self.eat("if"){self.word("not")?;self.word("exists")?;true}else{false};
            let name=self.base_object_name()?;
            if self.eat("as"){
                let wrapped=self.take(Token::L);
                let source=self.query()?;
                if wrapped{self.expect(Token::R)?;}
                let stmt=Statement::CreateAs(name,source);
                return Ok(if conditional{Statement::ConditionalDdl(Box::new(stmt))}else{stmt});
            }
            self.expect(Token::L)?;
            let mut columns=Vec::new();let mut checks=Vec::new();let mut keys=Vec::new();let mut foreign=Vec::new();
            loop{
                if self.eat("foreign"){
                    if foreign.len()>=MAX_KEYS{return Err("foreign key count limit".into());}
                    self.word("key")?;
                    let columns=self.key_columns(false)?.columns;
                    self.word("references")?;
                    foreign.push(self.foreign_reference(columns)?);
                    if !self.take(Token::Comma){break;}
                    continue;
                }
                if self.eat("check"){
                    self.check_expression(&mut checks)?;
                    if !self.take(Token::Comma){break;}
                    continue;
                }
                if let Some(primary)=self.key_kind()?{
                    if keys.len()>=MAX_KEYS{return Err("key constraint limit".into());}
                    keys.push(self.key_columns(primary)?);
                    if !self.take(Token::Comma){break;}
                    continue;
                }
                let column=self.ident()?;let ty=self.logical_type()?;
                let mut default=None;let mut seen_default=false;
                let mut not_null=false;let mut seen_nullability=false;
                loop{
                    if self.eat("default"){
                        if seen_default{return Err("duplicate DEFAULT".into());}
                        seen_default=true;default=self.input()?;
                    }else if self.eat("references"){
                        if foreign.len()>=MAX_KEYS{return Err("foreign key count limit".into());}
                        foreign.push(self.foreign_reference(vec![column.clone()])?);
                    }else if self.eat("check"){
                        self.check_expression(&mut checks)?;
                    }else if let Some(primary)=self.key_kind()?{
                        if keys.len()>=MAX_KEYS{return Err("key constraint limit".into());}
                        keys.push(KeySpec{columns:vec![column.clone()],primary});
                    }else if self.eat("not"){
                        if seen_nullability{return Err("duplicate nullability".into());}
                        self.word("null")?;seen_nullability=true;not_null=true;
                    }else if self.eat("null"){
                        if seen_nullability{return Err("duplicate nullability".into());}
                        seen_nullability=true;
                    }else{break;}
                }
                columns.push((column,ty,default,not_null));
                if !self.take(Token::Comma){break;}
            }self.expect(Token::R)?;
            if columns.is_empty(){return Err("empty schema".into());}
            let stmt=Statement::Create(name,columns,checks,keys,foreign);
            Ok(if conditional{Statement::ConditionalDdl(Box::new(stmt))}else{stmt})
        }else if self.eat("insert"){
            let prefix=if self.eat("or"){
                if self.eat("ignore"){ConflictAction::Ignore(None)}
                else{self.word("replace")?;ConflictAction::Replace}
            }else{ConflictAction::Error};
            self.word("into")?;let name=self.base_object_name()?;
            let by_name=if self.eat("by"){
                if self.eat("name"){true}else{self.word("position")?;false}
            }else{false};
            // Parenthesized SELECT is not an explicit target list.
            let query_paren=self.peek()==Some(&Token::L)&&matches!(
                self.tokens.get(self.at+1),Some(Token::Word(w)) if w=="select"||w=="with"||w=="table");
            let columns=if !query_paren&&self.take(Token::L){
                let mut columns=vec![self.ident()?];
                while self.take(Token::Comma){
                    if columns.len()>=256{return Err("INSERT target column limit".into());}
                    columns.push(self.ident()?);
                }
                self.expect(Token::R)?;Some(columns)
            }else{None};
            if by_name&&columns.is_some(){return Err("BY NAME cannot use an explicit target list".into());}
            let wrapped=self.take(Token::L);
            if matches!(self.peek(),Some(Token::Word(w)) if w=="select"||w=="with"||w=="table"){
                let source=self.query()?;
                if wrapped{self.expect(Token::R)?;}
                let conflict=self.conflict_action(prefix)?;
                return Ok(Statement::InsertSelect(name,columns,by_name,source,conflict));
            }
            if wrapped||by_name{return Err("expected SELECT for query INSERT".into());}
            if self.eat("default"){
                if columns.is_some(){return Err("DEFAULT VALUES requires no target list".into());}
                self.word("values")?;
                let conflict=self.conflict_action(prefix)?;
                return Ok(Statement::Insert(name,Some(Vec::new()),vec![Vec::new()],conflict));
            }
            self.word("values")?;
            let mut rows=Vec::new();
            loop{
                self.expect(Token::L)?;let mut row=vec![self.insert_input()?];
                while self.take(Token::Comma){row.push(self.insert_input()?);}
                self.expect(Token::R)?;rows.push(row);
                if !self.take(Token::Comma){break;}
            }let conflict=self.conflict_action(prefix)?;
            Ok(Statement::Insert(name,columns,rows,conflict))
        }else if self.eat("update"){
            let name=self.base_object_name()?;self.word("set")?;
            let mut assignments=Vec::new();
            loop {
                let col=self.ident()?;self.expect(Token::Op(Compare::Eq))?;
                assignments.push((col,self.input()?));
                if !self.take(Token::Comma){break;}
            }
            let filter=if self.eat("where"){Some(self.disjunction(0)?)}else{None};
            Ok(Statement::Update(name,assignments,filter))
        }else if self.eat("truncate"){
            self.eat("table");
            let name=self.base_object_name()?;
            if !matches!(self.peek(),None|Some(Token::Semi)){
                return Err("unsupported TRUNCATE syntax".into());
            }
            // DuckDB TRUNCATE is an unfiltered DELETE, including transaction semantics.
            Ok(Statement::Delete(name,None))
        }else if self.eat("delete"){
            self.word("from")?;let name=self.base_object_name()?;
            let filter=if self.eat("where"){Some(self.disjunction(0)?)}else{None};
            Ok(Statement::Delete(name,filter))
        }else if self.eat("alter"){
            self.word("table")?;let table=self.base_object_name()?;
            let action=if self.eat("add"){
                if let Some(primary)=self.key_kind()?{AlterAction::AddKey(self.key_columns(primary)?)}
                else{
                    self.eat("column");let name=self.ident()?;let ty=self.logical_type()?;
                    let default=if self.eat("default"){self.input()?}else{None};
                    AlterAction::Add(name,ty,default)
                }
            }else if self.eat("alter"){
                self.eat("column");let name=self.ident()?;
                if self.eat("drop"){
                    if self.eat("not"){self.word("null")?;AlterAction::SetNotNull(name,false)}
                    else{self.word("default")?;AlterAction::SetDefault(name,None)}
                }else if self.eat("set"){
                    if self.eat("default"){AlterAction::SetDefault(name,self.input()?)}
                    else if self.eat("not"){self.word("null")?;AlterAction::SetNotNull(name,true)}
                    else{self.eat("data");self.word("type")?;AlterAction::Type(name,self.logical_type()?)}
                }else{
                    self.word("type")?;AlterAction::Type(name,self.logical_type()?)
                }
            }else if self.eat("drop"){
                self.eat("column");AlterAction::Drop(self.ident()?)
            }else if self.eat("rename"){
                if self.eat("to"){AlterAction::RenameTable(self.ident()?)}
                else{
                    self.eat("column");let from=self.ident()?;
                    self.word("to")?;AlterAction::RenameColumn(from,self.ident()?)
                }
            }else{return Err("unsupported ALTER TABLE action".into());};
            Ok(Statement::Alter(table,action))
        }else if self.eat("drop"){
            if self.eat("type"){
                let conditional=if self.eat("if"){self.word("exists")?;true}else{false};
                let stmt=Statement::DropType(self.base_object_name()?);
                return Ok(if conditional{Statement::ConditionalDdl(Box::new(stmt))}else{stmt});
            }
            self.word("table")?;
            let conditional=if self.eat("if"){self.word("exists")?;true}else{false};
            let stmt=Statement::Drop(self.base_object_name()?);
            Ok(if conditional{Statement::ConditionalDdl(Box::new(stmt))}else{stmt})
        }else if self.eat("select"){Ok(Statement::Select(self.select()?))}
        else if self.eat("values"){Ok(Statement::Select(self.select_compound(QueryHead::Values)?))}
        else if self.eat("table"){Ok(Statement::Select(self.select_compound(QueryHead::Table)?))}
        else if self.take(Token::L){Ok(Statement::Select(self.select_compound(QueryHead::Grouped)?))}
        else if self.eat("with"){Ok(Statement::Select(self.with_select()?))}
        else{Err("unsupported SQL statement".into())}
    }
}
pub(crate) fn parse(sql:&str)->Result<Statement,String>{
    parse_with_types(sql,&std::collections::BTreeMap::new())
}
pub(crate) fn parse_with_types(sql:&str,aliases:&std::collections::BTreeMap<String,LogicalType>)->Result<Statement,String>{
    let mut p=Parser{tokens:lex(sql)?,at:0,boolean_nodes:0,scalar_nodes:0,values_nodes:0,with_depth:0,aliases,having_aggregates:None};
    let mut s=p.statement()?;
    if p.eat("returning"){
        if !matches!(&s,Statement::Insert(..)|Statement::InsertSelect(..)|Statement::Update(..)|Statement::Delete(..)){
            return Err("RETURNING requires INSERT, UPDATE or DELETE".into());
        }
        let mut items=Vec::new();
        loop{
            if items.len()>=256{return Err("RETURNING projection limit".into());}
            let item=if p.take(Token::Star){ReturnItem::Star}else{
                let name=p.name()?;
                let alias=if p.eat("as"){Some(p.ident()?)}else{None};
                ReturnItem::Column(name,alias)
            };
            items.push(item);
            if !p.take(Token::Comma){break;}
        }
        s=Statement::Returning(Box::new(s),items);
    }
    p.take(Token::Semi);
    if p.peek().is_some(){return Err(format!("unsupported trailing syntax at token {}",p.at));}
    // Include captured subqueries, whose canonical token strings are
    // parsed again only after entering the statement's lexical scopes.
    // A column qualification may over-admit a name here, but cannot
    // affect binding: only a qualified FROM source uses the private key.
    let mut names=std::collections::BTreeSet::new();
    for window in p.tokens.windows(3){
        if let [Token::Word(schema)|Token::QuotedIdent(schema),Token::Dot,
                Token::Word(name)|Token::QuotedIdent(name)]=window{
            if schema=="main"{names.insert(name.clone());}
        }
    }
    fn attach(s:&mut Statement,names:Vec<String>){
        match s{
            Statement::Select(q)|Statement::CreateAs(_,q)|Statement::InsertSelect(_,_,_,q,_)=>q.main_tables=names,
            Statement::ConditionalDdl(inner)|Statement::Returning(inner,_)=>attach(inner,names),
            _=>{},
        }
    }
    if !names.is_empty(){attach(&mut s,names.into_iter().collect());}
    Ok(s)
}


#[cfg(test)]
mod literal_predicate_tests{
    use crate::database::{Database,Limits,ResultSet,Value};
    fn count(db:&mut Database,sql:&str,expected:u128){
        match db.execute(sql).unwrap(){
            ResultSet::Rows{rows,..}=>assert_eq!(rows,vec![vec![Value::Count(expected)]],"{sql}"),
            _=>panic!("expected rows: {sql}"),
        }
    }
    #[test]
    fn inclusive_ranges_and_tuple_membership(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1),(2),(3),(4),(NULL),(2)").unwrap();
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x BETWEEN 2 AND 3",3);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x NOT BETWEEN 2 AND 3",2);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x BETWEEN 3 AND 2",0);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x NOT BETWEEN 3 AND 2",5);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x BETWEEN 2 AND 3 AND x <> 2",1);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x BETWEEN NULL AND 2",0);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x NOT BETWEEN NULL AND 2",2);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x IN (2,2,4,NULL)",3);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x NOT IN (2,NULL)",0);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x NOT IN (2,4)",2);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE NOT (x IN (1,3))",3);
        assert!(db.execute("SELECT COUNT(*) FROM t WHERE x IN ()").is_err());
        assert!(db.execute("SELECT COUNT(*) FROM t WHERE x BETWEEN 1 OR 3").is_err());
        let long=(0..200).map(|i|i.to_string()).collect::<Vec<_>>().join(",");
        assert!(db.execute(&format!("SELECT COUNT(*) FROM t WHERE x IN ({long})")).is_err());
    }
    #[test]
    fn text_ranges_and_mutation_share_predicate_binding(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE t (x VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES ('a'),('b'),('c'),('d'),(NULL),('b')").unwrap();
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x BETWEEN 'b' AND 'c'",3);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x NOT IN ('a',NULL)",0);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x IN ('b','d','b')",3);
        db.execute("DELETE FROM t WHERE x NOT BETWEEN 'b' AND 'c'").unwrap();
        count(&mut db,"SELECT COUNT(*) FROM t",4);
        count(&mut db,"SELECT COUNT(*) FROM t WHERE x IS NULL",1);
    }
}


#[cfg(test)]
mod insert_target_tests{
    use crate::database::{Database,Limits,ResultSet,Value};
    #[test]
    fn named_insert_reorders_and_fills_native_null_lanes(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE t (id BIGINT, name VARCHAR, wide HUGEINT, flag BOOLEAN)").unwrap();
        assert!(matches!(db.execute("INSERT INTO t (name,id) VALUES ('alpha',1),('beta',2)").unwrap(),ResultSet::Affected(2)));
        db.execute("INSERT INTO t BY POSITION (wide,id,flag) VALUES (170141183460469231731687303715884105727,3,TRUE)").unwrap();
        db.execute("INSERT INTO t (id,name,wide,flag) VALUES (4,DEFAULT,DEFAULT,DEFAULT)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,name,wide,flag FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![
            vec![Value::Integer(1),Value::Text("alpha".into()),Value::Null,Value::Null],
            vec![Value::Integer(2),Value::Text("beta".into()),Value::Null,Value::Null],
            vec![Value::Integer(3),Value::Null,Value::Integer(i128::MAX),Value::Boolean(true)],
            vec![Value::Integer(4),Value::Null,Value::Null,Value::Null],
        ]);
    }

    #[test]
    fn invalid_insert_targets_do_not_publish_any_rows(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE t (id TINYINT, name VARCHAR)").unwrap();
        db.execute("INSERT INTO t BY POSITION VALUES (1,'old')").unwrap();
        for q in [
            "INSERT INTO t (id,id) VALUES (2,3)",
            "INSERT INTO t (missing) VALUES (1)",
            "INSERT INTO t (id) VALUES (2,3)",
            "INSERT INTO t (id,name) VALUES (2,'new'),(128,'overflow')",
            "INSERT INTO t () VALUES (1)",
            "INSERT INTO t BY NAME VALUES (2,'new')",
        ]{assert!(db.execute(q).is_err(),"{q}");}
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,name FROM t").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("old".into())]]);
    }
}


#[cfg(test)]
mod insert_select_tests{
    use crate::database::{Database,Limits,ResultSet,Value};
    #[test]
    fn insert_select_by_position_by_name_and_self_import(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE source (id BIGINT, name VARCHAR)").unwrap();
        db.execute("CREATE TABLE target (id BIGINT, name VARCHAR, active BOOLEAN)").unwrap();
        db.execute("INSERT INTO source VALUES (1,'O''Brien'),(2,NULL),(3,'third')").unwrap();
        assert!(matches!(db.execute("INSERT INTO target (name,id) SELECT name,id FROM source WHERE id<=2").unwrap(),ResultSet::Affected(2)));
        db.execute("INSERT INTO target BY NAME (SELECT id,name FROM source WHERE id=3)").unwrap();
        assert!(matches!(db.execute("INSERT INTO target (id,name) SELECT id,name FROM target WHERE id=1").unwrap(),ResultSet::Affected(1)));
        assert!(matches!(db.execute("INSERT INTO target BY NAME SELECT id FROM source WHERE id=99").unwrap(),ResultSet::Affected(0)));
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,name,active FROM target ORDER BY id").unwrap()else{panic!("expected rows")};
        let first=vec![Value::Integer(1),Value::Text("O'Brien".into()),Value::Null];
        assert_eq!(rows,vec![first.clone(),first,vec![Value::Integer(2),Value::Null,Value::Null],vec![Value::Integer(3),Value::Text("third".into()),Value::Null]]);
    }
    #[test]
    fn insert_select_types_and_atomic_errors(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE s (id BIGINT, wide UHUGEINT)").unwrap();
        db.execute("CREATE TABLE t (id TINYINT, wide UHUGEINT)").unwrap();
        db.execute("INSERT INTO s VALUES (1,340282366920938463463374607431768211455),(128,NULL)").unwrap();
        for q in ["INSERT INTO t SELECT id,wide FROM s","INSERT INTO t BY NAME SELECT id AS missing FROM s WHERE id=99",
            "INSERT INTO t BY NAME SELECT id,id FROM s","INSERT INTO t SELECT id FROM s WHERE id=99"]{
            assert!(db.execute(q).is_err(),"{q}");
        }
        db.execute("INSERT INTO t BY NAME SELECT wide,id FROM s WHERE id=1").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,wide FROM t").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Unsigned(u128::MAX)]]);
    }
}


#[cfg(test)]
mod ctas_tests{
    use crate::database::{Database,Limits,LogicalType,ResultSet,Value};
    #[test]
    fn ctas_preserves_types_and_empty_schema(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE s (id TINYINT,name VARCHAR,wide UHUGEINT,flag BOOLEAN)").unwrap();
        db.execute("INSERT INTO s VALUES (1,'one',340282366920938463463374607431768211455,TRUE),(2,NULL,NULL,NULL)").unwrap();
        assert!(matches!(db.execute("CREATE TABLE t AS SELECT name,id,wide,flag FROM s ORDER BY id").unwrap(),ResultSet::Affected(2)));
        assert_eq!(db.column_types("t"),Some([LogicalType::Varchar,LogicalType::TinyInt,LogicalType::UHugeInt,LogicalType::Boolean].as_slice()));
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,name,wide,flag FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("one".into()),Value::Unsigned(u128::MAX),Value::Boolean(true)],
            vec![Value::Integer(2),Value::Null,Value::Null,Value::Null]]);
        db.execute("CREATE TABLE empty AS (SELECT * FROM s LIMIT 0)").unwrap();
        assert_eq!(db.column_types("empty"),db.column_types("s"));
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM empty").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Count(0)]]);
    }
    #[test]
    fn ctas_aggregates_and_failed_creation_are_atomic(){
        let mut db=Database::default();
        db.execute("CREATE TABLE s (x BIGINT)").unwrap();
        db.execute("INSERT INTO s VALUES (9223372036854775807),(9223372036854775807)").unwrap();
        db.execute("CREATE TABLE totals AS SELECT SUM(x) AS total, COUNT(*) AS n FROM s").unwrap();
        assert_eq!(db.column_types("totals"),Some([LogicalType::HugeInt,LogicalType::BigInt].as_slice()));
        let ResultSet::Rows{rows,..}=db.execute("SELECT * FROM totals").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(18446744073709551614),Value::Integer(2)]]);
        for q in ["CREATE TABLE bad AS SELECT x,x FROM s","CREATE TABLE bad AS SELECT missing FROM s",
            "CREATE TABLE bad AS SELECT x+1 AS overflow FROM s"]{
            assert!(db.execute(q).is_err(),"{q}");assert!(db.column_types("bad").is_none());
        }
        assert!(db.execute("CREATE TABLE totals AS SELECT x FROM s").is_err());
    }
}


#[cfg(test)]
mod alter_table_tests{
    use crate::database::{Database,Limits,LogicalType,ResultSet,Value};
    #[test]
    fn alter_native_schema_preserves_values_and_nulls(){
        let mut db=Database::new(Limits::default());
        db.execute("CREATE TABLE t (id BIGINT, name VARCHAR, wide UHUGEINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'one',340282366920938463463374607431768211455),(2,NULL,NULL)").unwrap();
        db.execute("ALTER TABLE t ADD COLUMN extra HUGEINT DEFAULT NULL").unwrap();
        db.execute("ALTER TABLE t ADD flag BOOLEAN").unwrap();
        db.execute("ALTER TABLE t DROP COLUMN wide").unwrap();
        db.execute("ALTER TABLE t RENAME COLUMN name TO label").unwrap();
        db.execute("ALTER TABLE t RENAME TO new_t").unwrap();
        assert!(db.column_types("t").is_none());
        assert_eq!(db.column_types("new_t"),Some([LogicalType::BigInt,LogicalType::Varchar,LogicalType::HugeInt,LogicalType::Boolean].as_slice()));
        db.execute("INSERT INTO new_t (id,extra,flag) VALUES (3,170141183460469231731687303715884105727,TRUE)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,label,extra,flag FROM new_t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![
            vec![Value::Integer(1),Value::Text("one".into()),Value::Null,Value::Null],
            vec![Value::Integer(2),Value::Null,Value::Null,Value::Null],
            vec![Value::Integer(3),Value::Null,Value::Integer(i128::MAX),Value::Boolean(true)],
        ]);
    }

    #[test]
    fn invalid_alter_and_rollback_preserve_schema(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7)").unwrap();
        for q in ["ALTER TABLE t DROP COLUMN x","ALTER TABLE t DROP COLUMN missing",
            "ALTER TABLE t ADD x BIGINT","ALTER TABLE t ADD y TINYINT DEFAULT 500",
            "ALTER TABLE t RENAME COLUMN missing TO y","ALTER TABLE t ALTER x TYPE VARCHAR USING x"]{
            assert!(db.execute(q).is_err(),"{q}");
        }
        db.execute("BEGIN").unwrap();
        db.execute("ALTER TABLE t ADD y VARCHAR").unwrap();
        db.execute("ALTER TABLE t RENAME TO other").unwrap();
        db.execute("ROLLBACK").unwrap();
        assert!(db.column_types("other").is_none());
        assert_eq!(db.column_types("t"),Some([LogicalType::BigInt].as_slice()));
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(7)]]);
    }
}


#[cfg(test)]
mod alter_type_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    #[test]
    fn exact_alter_type_preserves_wide_unsigned_and_null_values(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT,x UBIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,0),(2,18446744073709551615)").unwrap();
        db.execute("INSERT INTO t VALUES (3,NULL)").unwrap();
        db.execute("ALTER TABLE t ALTER COLUMN x SET DATA TYPE UHUGEINT").unwrap();
        assert_eq!(db.column_types("t"),Some([LogicalType::BigInt,LogicalType::UHugeInt].as_slice()));
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Unsigned(0)],vec![Value::Unsigned(u64::MAX as u128)],vec![Value::Null]]);
        db.execute("ALTER TABLE t ALTER x SET TYPE HUGEINT").unwrap();
        db.execute("ALTER TABLE t ALTER x TYPE VARCHAR").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Text("0".into())],vec![Value::Text("18446744073709551615".into())],vec![Value::Null]]);
    }

    #[test]
    fn exact_alter_type_rejects_late_overflow_without_publishing(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x BIGINT, flag BOOLEAN)").unwrap();
        db.execute("INSERT INTO t VALUES (127,TRUE),(NULL,NULL)").unwrap();
        db.execute("INSERT INTO t VALUES (128,FALSE)").unwrap();
        assert!(db.execute("ALTER TABLE t ALTER COLUMN x TYPE TINYINT").is_err());
        assert_eq!(db.column_types("t"),Some([LogicalType::BigInt,LogicalType::Boolean].as_slice()));
        db.execute("ALTER TABLE t ALTER x TYPE SMALLINT").unwrap();
        db.execute("ALTER TABLE t ALTER flag TYPE VARCHAR").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x,flag FROM t ORDER BY x").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(127),Value::Text("true".into())],
            vec![Value::Integer(128),Value::Text("false".into())],vec![Value::Null,Value::Null]]);
        db.execute("BEGIN").unwrap();
        db.execute("ALTER TABLE t ALTER x TYPE BOOLEAN").unwrap();
        db.execute("ROLLBACK").unwrap();
        assert_eq!(db.column_types("t"),Some([LogicalType::SmallInt,LogicalType::Varchar].as_slice()));
    }
}


#[cfg(test)]
mod column_default_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn omitted_default_and_explicit_null_are_distinct(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT DEFAULT 7, name VARCHAR DEFAULT 'O''Brien', wide UHUGEINT DEFAULT 340282366920938463463374607431768211455)").unwrap();
        db.execute("INSERT INTO t (id,name) VALUES (1,NULL),(2,DEFAULT)").unwrap();
        db.execute("INSERT INTO t DEFAULT VALUES").unwrap();
        db.execute("ALTER TABLE t ALTER COLUMN name SET DEFAULT 'new'").unwrap();
        db.execute("INSERT INTO t (id) VALUES (3)").unwrap();
        db.execute("ALTER TABLE t ALTER name DROP DEFAULT").unwrap();
        db.execute("INSERT INTO t (id) VALUES (4)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,name,wide FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        let u=Value::Unsigned(u128::MAX);
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Null,u.clone()],
            vec![Value::Integer(2),Value::Text("O'Brien".into()),u.clone()],
            vec![Value::Integer(3),Value::Text("new".into()),u.clone()],
            vec![Value::Integer(4),Value::Null,u.clone()],
            vec![Value::Integer(7),Value::Text("O'Brien".into()),u]]);
    }
    #[test]
    fn add_default_type_change_query_insert_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1),(2)").unwrap();
        db.execute("ALTER TABLE t ADD x TINYINT DEFAULT 6").unwrap();
        db.execute("ALTER TABLE t ALTER x TYPE VARCHAR").unwrap();
        db.execute("INSERT INTO t BY NAME SELECT id FROM t WHERE id=1").unwrap();
        db.execute("CREATE TABLE c AS SELECT * FROM t LIMIT 0").unwrap();
        db.execute("INSERT INTO c (id) VALUES (5)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Text("6".into())];3]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM c").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Null]]);
        db.execute("BEGIN").unwrap();
        db.execute("ALTER TABLE t ALTER x SET DEFAULT 'changed'").unwrap();
        db.execute("ROLLBACK").unwrap();
        db.execute("INSERT INTO t (id) VALUES (9)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t WHERE id=9").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Text("6".into())]]);
    }
}


#[cfg(test)]
mod not_null_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn not_null_enforces_insert_update_and_explicit_null(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT NOT NULL, x UHUGEINT DEFAULT 7 NOT NULL, name VARCHAR)").unwrap();
        db.execute("INSERT INTO t (id) VALUES (1),(2)").unwrap();
        for q in ["INSERT INTO t (id) VALUES (3),(NULL)",
            "INSERT INTO t (id,x) VALUES (3,NULL)",
            "INSERT INTO t DEFAULT VALUES",
            "UPDATE t SET x=NULL WHERE id=2",
            "INSERT INTO t (id,x) SELECT id,NULL FROM t"]{
            assert!(db.execute(q).is_err(),"{q}");
        }
        assert!(matches!(db.execute("UPDATE t SET x=NULL WHERE id=99").unwrap(),ResultSet::Affected(0)));
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,x FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Unsigned(7)],vec![Value::Integer(2),Value::Unsigned(7)]]);
        db.execute("ALTER TABLE t ALTER x DROP NOT NULL").unwrap();
        db.execute("UPDATE t SET x=NULL WHERE id=2").unwrap();
        assert!(db.execute("ALTER TABLE t ALTER x SET NOT NULL").is_err());
        db.execute("DELETE FROM t WHERE id=2").unwrap();
        db.execute("ALTER TABLE t ALTER x SET NOT NULL").unwrap();
        db.execute("ALTER TABLE t ALTER x TYPE HUGEINT").unwrap();
        assert!(db.execute("INSERT INTO t (id,x) VALUES (3,NULL)").is_err());
    }
    #[test]
    fn not_null_survives_schema_edits_and_rollback_but_not_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (a BIGINT, b BIGINT NOT NULL)").unwrap();
        db.execute("INSERT INTO t VALUES (NULL,7)").unwrap();
        db.execute("ALTER TABLE t DROP a").unwrap();
        db.execute("ALTER TABLE t RENAME b TO x").unwrap();
        db.execute("ALTER TABLE t ADD y BIGINT").unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("ALTER TABLE t ALTER x DROP NOT NULL").unwrap();
        db.execute("ROLLBACK").unwrap();
        assert!(db.execute("INSERT INTO t (y) VALUES (1)").is_err());
        db.execute("CREATE TABLE c AS SELECT * FROM t LIMIT 0").unwrap();
        db.execute("INSERT INTO c DEFAULT VALUES").unwrap();
        db.execute("ALTER TABLE t ALTER x DROP DEFAULT").unwrap();
        assert!(db.execute("INSERT INTO t DEFAULT VALUES").is_err());
    }
}


#[cfg(test)]
mod certified_check_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn checks_reject_false_accept_unknown_and_stage_atomically(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT, x INTEGER CHECK (x >= 0), y INTEGER, CHECK (x <= 100 OR y = 1))").unwrap();
        db.execute("INSERT INTO t VALUES (1,0,0),(2,NULL,0),(3,150,1)").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (4,1,0),(5,-1,1)").is_err());
        assert!(db.execute("UPDATE t SET y=0 WHERE id=3").is_err());
        assert!(db.execute("UPDATE t SET x=-1 WHERE id=1").is_err());
        db.execute("UPDATE t SET id=9 WHERE id=1").unwrap();
        db.execute("DELETE FROM t WHERE id=2").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,x,y FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(3),Value::Integer(150),Value::Integer(1)],
            vec![Value::Integer(9),Value::Integer(0),Value::Integer(0)]]);
        assert!(db.execute("ALTER TABLE t DROP x").is_err());
        db.execute("ALTER TABLE t ADD note VARCHAR").unwrap();
        db.execute("ALTER TABLE t RENAME id TO key").unwrap();
        db.execute("ALTER TABLE t RENAME TO new_t").unwrap();
        assert!(db.execute("INSERT INTO new_t (key,x) VALUES (10,-2)").is_err());
        db.execute("CREATE TABLE c AS SELECT * FROM new_t LIMIT 0").unwrap();
        db.execute("INSERT INTO c (key,x) VALUES (11,-2)").unwrap();
    }
    #[test]
    fn text_checks_rebind_staged_dictionary_and_survive_rollback(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT, name VARCHAR CHECK (name <> 'bad'))").unwrap();
        db.execute("INSERT INTO t VALUES (1,'good'),(2,NULL)").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (3,'new'),(4,'bad')").is_err());
        assert!(db.execute("UPDATE t SET name='bad' WHERE id=1").is_err());
        db.execute("BEGIN").unwrap();
        db.execute("UPDATE t SET name='fine' WHERE id=1").unwrap();
        db.execute("ROLLBACK").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT name FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Text("good".into())],vec![Value::Null]]);
        assert!(db.execute("CREATE TABLE bad (x BIGINT CHECK (missing > 0))").is_err());
        assert!(db.column_types("bad").is_none());
    }
}


#[cfg(test)]
mod key_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn primary_and_unique_are_atomic_and_null_aware(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY, a VARCHAR, b HUGEINT, UNIQUE(a,b))").unwrap();
        db.execute("INSERT INTO t VALUES (1,'x',7),(2,'x',NULL),(3,'x',NULL),(4,NULL,7)").unwrap();
        for q in ["INSERT INTO t VALUES (5,'x',8),(6,'x',7)","INSERT INTO t VALUES (1,'y',8)",
            "INSERT INTO t VALUES (NULL,'y',8)","UPDATE t SET id=1 WHERE id=2",
            "UPDATE t SET b=7 WHERE id=2","ALTER TABLE t ALTER id DROP NOT NULL"]{
            assert!(db.execute(q).is_err(),"{q}");
        }
        db.execute("UPDATE t SET b=8 WHERE id=2").unwrap();
        db.execute("DELETE FROM t WHERE id=1").unwrap();
        db.execute("INSERT INTO t VALUES (1,'x',7)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM t").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Count(4)]]);
    }
    #[test]
    fn add_keys_checks_existing_values_and_schema(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (payload BIGINT, a BIGINT,b BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (0,1,1),(0,1,2),(0,NULL,1)").unwrap();
        assert!(db.execute("ALTER TABLE t ADD PRIMARY KEY (a,b)").is_err());
        assert!(db.execute("ALTER TABLE t ADD UNIQUE (a)").is_err());
        db.execute("DELETE FROM t WHERE a IS NULL").unwrap();
        db.execute("ALTER TABLE t ADD PRIMARY KEY (a,b)").unwrap();
        db.execute("ALTER TABLE t DROP payload").unwrap();
        db.execute("ALTER TABLE t RENAME a TO x").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (1,1)").is_err());
        assert!(db.execute("ALTER TABLE t ADD PRIMARY KEY (b)").is_err());
        db.execute("BEGIN").unwrap();
        db.execute("ALTER TABLE t ADD UNIQUE (b)").unwrap();
        db.execute("ROLLBACK").unwrap();
        db.execute("INSERT INTO t VALUES (2,1)").unwrap();
        db.execute("CREATE TABLE c AS SELECT * FROM t LIMIT 0").unwrap();
        db.execute("INSERT INTO c DEFAULT VALUES").unwrap();
    }
}


#[cfg(test)]
mod foreign_key_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn foreign_keys_composite_text_nulls_and_statement_atomicity(){
        let mut db=Database::default();
        db.execute("CREATE TABLE p (id BIGINT, code VARCHAR, PRIMARY KEY(id,code))").unwrap();
        db.execute("CREATE TABLE c (id BIGINT, code VARCHAR, FOREIGN KEY(id,code) REFERENCES p(id,code))").unwrap();
        db.execute("INSERT INTO p VALUES (1,'a'),(2,'b')").unwrap();
        db.execute("INSERT INTO c VALUES (2,'b'),(1,'a'),(NULL,'missing')").unwrap();
        assert!(db.execute("INSERT INTO c VALUES (2,'b'),(1,'b')").is_err());
        assert!(db.execute("UPDATE c SET code='a' WHERE id=2").is_err());
        assert!(db.execute("DELETE FROM p WHERE id=1").is_err());
        assert!(db.execute("UPDATE p SET id=3 WHERE id=2").is_err());
        assert!(db.execute("DROP TABLE p").is_err());
        db.execute("DELETE FROM c WHERE id=1").unwrap();
        db.execute("DELETE FROM p WHERE id=1").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM c").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Count(2)]]);
        db.execute("BEGIN").unwrap();
        db.execute("INSERT INTO p VALUES (3,'c')").unwrap();
        db.execute("INSERT INTO c VALUES (3,'c')").unwrap();
        db.execute("ROLLBACK").unwrap();
        assert!(db.execute("INSERT INTO c VALUES (3,'c')").is_err());
    }
    #[test]
    fn foreign_schema_checks_and_unique_target(){
        let mut db=Database::default();
        db.execute("CREATE TABLE p (x HUGEINT UNIQUE, payload BIGINT)").unwrap();
        assert!(db.execute("CREATE TABLE bad (x BIGINT REFERENCES p(x))").is_err());
        assert!(db.execute("CREATE TABLE bad (x BIGINT REFERENCES p(payload))").is_err());
        db.execute("CREATE TABLE c (x HUGEINT REFERENCES p(x))").unwrap();
        db.execute("INSERT INTO p VALUES (170141183460469231731687303715884105727,1)").unwrap();
        db.execute("INSERT INTO c VALUES (170141183460469231731687303715884105727),(NULL)").unwrap();
        db.execute("UPDATE p SET payload=2").unwrap();
        assert!(db.execute("ALTER TABLE p DROP x").is_err());
        assert!(db.execute("ALTER TABLE c RENAME x TO y").is_err());
        db.execute("CREATE TABLE clone AS SELECT * FROM c LIMIT 0").unwrap();
        db.execute("INSERT INTO clone VALUES (0)").unwrap();
        db.execute("DROP TABLE c").unwrap();db.execute("DROP TABLE p").unwrap();
    }
}


#[cfg(test)]
mod conflict_ignore_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn ignore_exact_keys_and_only_accepted_rows_create_conflicts(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY, code VARCHAR UNIQUE, n BIGINT DEFAULT 7)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'a',1)").unwrap();
        assert!(matches!(db.execute("INSERT OR IGNORE INTO t (id,code) VALUES (1,'b'),(2,'b'),(3,'b'),(4,NULL),(5,NULL)").unwrap(),ResultSet::Affected(3)));
        assert!(db.execute("INSERT INTO t (id,code) VALUES (6,'a') ON CONFLICT (id) DO NOTHING").is_err());
        assert!(db.execute("INSERT INTO t (id,code) VALUES (6,'z') ON CONFLICT (n) DO NOTHING").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,code,n FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("a".into()),Value::Integer(1)],
            vec![Value::Integer(2),Value::Text("b".into()),Value::Integer(7)],
            vec![Value::Integer(4),Value::Null,Value::Integer(7)],
            vec![Value::Integer(5),Value::Null,Value::Integer(7)]]);
    }
    #[test]
    fn ignore_select_composite_and_atomic_other_constraints(){
        let mut db=Database::default();
        db.execute("CREATE TABLE p (id BIGINT PRIMARY KEY)").unwrap();
        db.execute("INSERT INTO p VALUES (1)").unwrap();
        db.execute("CREATE TABLE t (id BIGINT,pid BIGINT REFERENCES p(id),n BIGINT CHECK(n>=0),PRIMARY KEY(id,pid))").unwrap();
        db.execute("INSERT INTO t VALUES (1,1,1)").unwrap();
        db.execute("CREATE TABLE s AS SELECT * FROM t").unwrap();
        db.execute("INSERT INTO s VALUES (2,1,2)").unwrap();
        assert!(matches!(db.execute("INSERT INTO t SELECT * FROM s ORDER BY id ON CONFLICT (pid,id) DO NOTHING").unwrap(),ResultSet::Affected(1)));
        assert!(db.execute("INSERT INTO t VALUES (3,1,3),(4,9,4) ON CONFLICT DO NOTHING").is_err());
        assert!(db.execute("INSERT INTO t VALUES (3,1,-1) ON CONFLICT DO NOTHING").is_err());
        assert!(db.execute("INSERT INTO t VALUES (NULL,1,0) ON CONFLICT DO NOTHING").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM t").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Count(2)]]);
    }
}


#[cfg(test)]
mod native_upsert_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn upsert_copies_excluded_and_replaces_only_conflicting_rows(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY, label VARCHAR DEFAULT 'base', n BIGINT DEFAULT 7 CHECK(n>=0))").unwrap();
        db.execute("INSERT INTO t VALUES (1,'old',2),(2,'keep',3)").unwrap();
        assert!(matches!(db.execute("INSERT INTO t (id,n) VALUES (1,9),(3,4),(1,10) ON CONFLICT(id) DO UPDATE SET n=EXCLUDED.n").unwrap(),ResultSet::Affected(2)));
        db.execute("INSERT OR REPLACE INTO t VALUES (2,'new',5)").unwrap();
        db.execute("INSERT INTO t (id,n) VALUES (3,1) ON CONFLICT DO UPDATE SET label='O''Brien', n=DEFAULT").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,label,n FROM t ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("old".into()),Value::Integer(9)],
            vec![Value::Integer(2),Value::Text("new".into()),Value::Integer(5)],
            vec![Value::Integer(3),Value::Text("O'Brien".into()),Value::Integer(7)]]);
        assert!(db.execute("INSERT INTO t VALUES (1,'changed',0),(4,'new',0) ON CONFLICT DO UPDATE SET n=-1").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT COUNT(*) FROM t").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Count(3)]]);
    }
    #[test]
    fn empty_query_still_binds_upsert_assignments(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY, s VARCHAR)").unwrap();
        assert!(db.execute("INSERT INTO t SELECT * FROM t ON CONFLICT DO UPDATE SET absent=1").is_err());
        assert!(db.execute("INSERT INTO t SELECT * FROM t ON CONFLICT DO UPDATE SET s=EXCLUDED.id").is_err());
        assert!(matches!(db.execute("INSERT INTO t SELECT * FROM t ON CONFLICT DO UPDATE SET s=EXCLUDED.s").unwrap(),ResultSet::Affected(0)));
    }
    #[test]
    fn upsert_foreign_and_nonarbiter_collisions_are_atomic(){
        let mut db=Database::default();
        db.execute("CREATE TABLE p (id BIGINT PRIMARY KEY, code VARCHAR UNIQUE)").unwrap();
        db.execute("CREATE TABLE c (id BIGINT REFERENCES p(id))").unwrap();
        db.execute("INSERT INTO p VALUES (1,'a'),(2,'b')").unwrap();
        db.execute("INSERT INTO c VALUES (1)").unwrap();
        assert!(db.execute("INSERT INTO p VALUES (1,'z') ON CONFLICT(id) DO UPDATE SET id=3").is_err());
        assert!(db.execute("INSERT INTO p VALUES (1,'b') ON CONFLICT(id) DO UPDATE SET code=EXCLUDED.code").is_err());
        db.execute("INSERT INTO p VALUES (1,'z') ON CONFLICT(id) DO UPDATE SET code=EXCLUDED.code").unwrap();
        assert!(db.execute("INSERT INTO p VALUES (1,'z') ON CONFLICT DO UPDATE SET code='x'").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,code FROM p ORDER BY id").unwrap()else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Text("z".into())],vec![Value::Integer(2),Value::Text("b".into())]]);
    }
}


#[cfg(test)]
mod mutation_returning_tests{
    use crate::database::{Database,Limits,ResultSet,Value};
    fn rows(r:ResultSet)->(Vec<String>,Vec<Vec<Value>>){
        match r{ResultSet::Rows{columns,rows}=>(columns,rows),_=>panic!("expected RETURNING rows")}
    }
    #[test]
    fn returning_typed_values_and_aliases(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY,s VARCHAR DEFAULT 'base',b BOOLEAN,w UHUGEINT)").unwrap();
        let (names,out)=rows(db.execute("INSERT INTO t (id,b,w) VALUES (1,TRUE,340282366920938463463374607431768211455) RETURNING t.id AS key,s,b,w").unwrap());
        assert_eq!(names,vec!["key","s","b","w"]);
        assert_eq!(out,vec![vec![Value::Integer(1),Value::Text("base".into()),Value::Boolean(true),Value::Unsigned(u128::MAX)]]);
        assert_eq!(rows(db.execute("UPDATE t SET s='new' WHERE id=1 RETURNING s").unwrap()).1,vec![vec![Value::Text("new".into())]]);
        assert_eq!(rows(db.execute("UPDATE t SET s='new' WHERE id=1 RETURNING s").unwrap()).1,vec![vec![Value::Text("new".into())]]);
        assert_eq!(rows(db.execute("DELETE FROM t WHERE id=1 RETURNING id,s").unwrap()).1,vec![vec![Value::Integer(1),Value::Text("new".into())]]);
        assert!(rows(db.execute("DELETE FROM t RETURNING *").unwrap()).1.is_empty());
    }
    #[test]
    fn returning_ignores_conflicts_and_projects_final_upsert_rows(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY,s VARCHAR,n BIGINT DEFAULT 7)").unwrap();
        db.execute("INSERT INTO t VALUES (1,'old',2)").unwrap();
        assert_eq!(rows(db.execute("INSERT OR IGNORE INTO t (id,s) VALUES (1,'ignored'),(2,'new') RETURNING id,n").unwrap()).1,vec![vec![Value::Integer(2),Value::Integer(7)]]);
        assert_eq!(rows(db.execute("INSERT INTO t VALUES (1,'unused',9) ON CONFLICT(id) DO UPDATE SET n=EXCLUDED.n RETURNING *").unwrap()).1,vec![vec![Value::Integer(1),Value::Text("old".into()),Value::Integer(9)]]);
        assert_eq!(rows(db.execute("INSERT OR REPLACE INTO t VALUES (1,'replaced',4) RETURNING s,n").unwrap()).1,vec![vec![Value::Text("replaced".into()),Value::Integer(4)]]);
    }
    #[test]
    fn returning_limit_and_failed_constraints_are_atomic(){
        let mut limits=Limits::default();limits.max_result_rows=1;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY,n BIGINT CHECK(n>=0))").unwrap();
        db.execute("INSERT INTO t VALUES (1,1),(2,2)").unwrap();
        for q in ["INSERT INTO t VALUES (3,3),(4,4) RETURNING id",
            "UPDATE t SET n=7 RETURNING *","DELETE FROM t RETURNING id",
            "UPDATE t SET n=-1 WHERE id=1 RETURNING id","DELETE FROM t WHERE id=9 RETURNING absent"]{
            assert!(db.execute(q).is_err(),"{q}");
        }
        assert_eq!(rows(db.execute("SELECT COUNT(*) FROM t").unwrap()).1,vec![vec![Value::Count(2)]]);
        assert_eq!(rows(db.execute("SELECT n FROM t WHERE id=1").unwrap()).1,vec![vec![Value::Integer(1)]]);
    }
}


#[cfg(test)]
mod native_distinct_tests{
    use crate::database::{Database,Limits,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn native_distinct_nulls_wide_values_and_slice(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x VARCHAR,w UHUGEINT)").unwrap();
        db.execute("INSERT INTO t VALUES ('z',340282366920938463463374607431768211455),('z',340282366920938463463374607431768211455),('a',1),(NULL,NULL),(NULL,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT DISTINCT x,w FROM t ORDER BY x LIMIT 2 OFFSET 1").unwrap()),vec![
            vec![Value::Text("z".into()),Value::Unsigned(u128::MAX)],vec![Value::Null,Value::Null]]);
        assert_eq!(rows(db.execute("SELECT DISTINCT x AS label FROM t ORDER BY label").unwrap()),vec![
            vec![Value::Text("a".into())],vec![Value::Text("z".into())],vec![Value::Null]]);
        assert_eq!(rows(db.execute("SELECT DISTINCT x FROM t WHERE x IS NULL").unwrap()),vec![vec![Value::Null]]);
    }
    #[test]
    fn distinct_on_selects_best_with_hidden_order_and_null_key(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (g BIGINT,x BIGINT,label VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (1,1,'old'),(2,7,'other'),(NULL,2,'null-old')").unwrap();
        db.execute("INSERT INTO t VALUES (1,9,'winner'),(NULL,5,'null-winner'),(2,NULL,'missing')").unwrap();
        assert_eq!(rows(db.execute("SELECT DISTINCT ON(g) label FROM t ORDER BY x DESC NULLS LAST").unwrap()),vec![
            vec![Value::Text("winner".into())],vec![Value::Text("other".into())],vec![Value::Text("null-winner".into())]]);
        assert_eq!(rows(db.execute("SELECT DISTINCT ON(g) g,x FROM t ORDER BY x DESC LIMIT 1 OFFSET 1").unwrap()),vec![vec![Value::Integer(2),Value::Integer(7)]]);
    }
    #[test]
    fn constant_group_affine_endpoint_respects_filter(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (g BIGINT,x BIGINT,id BIGINT)").unwrap();
        for g in [1,2]{
            let values=(0..64).map(|i|format!("({g},{},{i})",100-2*i))
                .collect::<Vec<_>>().join(",");
            db.execute(&format!("INSERT INTO t VALUES {values}")).unwrap();
        }
        let result=rows(db.execute("SELECT DISTINCT ON(g) g,id FROM t WHERE id BETWEEN 10 AND 50 ORDER BY x ASC,g").unwrap());
        assert_eq!(result,vec![vec![Value::Integer(1),Value::Integer(50)],vec![Value::Integer(2),Value::Integer(50)]]);
        let result=rows(db.execute("SELECT DISTINCT ON(g) g,id FROM t WHERE id BETWEEN 10 AND 50 ORDER BY x DESC,g").unwrap());
        assert_eq!(result,vec![vec![Value::Integer(1),Value::Integer(10)],vec![Value::Integer(2),Value::Integer(10)]]);
    }
    #[test]
    fn unique_key_identity_and_nonunique_nullable_key(){
        let mut limits=Limits::default();limits.max_result_rows=1;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY,x BIGINT UNIQUE)").unwrap();
        db.execute("INSERT INTO t VALUES (1,NULL),(2,NULL),(3,4)").unwrap();
        assert_eq!(rows(db.execute("SELECT DISTINCT id FROM t LIMIT 1 OFFSET 1").unwrap()),vec![vec![Value::Integer(2)]]);
        assert_eq!(rows(db.execute("SELECT DISTINCT x FROM t WHERE x IS NULL").unwrap()),vec![vec![Value::Null]]);
        assert!(db.execute("SELECT DISTINCT x FROM t").is_err());
    }
    #[test]
    fn materialized_distinct_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,2),(2,1),(3,1)").unwrap();
        assert_eq!(rows(db.execute("SELECT DISTINCT x+y AS total FROM t ORDER BY total").unwrap()),vec![vec![Value::Integer(3)],vec![Value::Integer(4)]]);
        db.execute("CREATE TABLE d AS SELECT DISTINCT y FROM t").unwrap();
        assert_eq!(rows(db.execute("SELECT y FROM d ORDER BY y").unwrap()),vec![vec![Value::Integer(1)],vec![Value::Integer(2)]]);
    }
}


#[cfg(test)]
mod distinct_aggregate_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn grouped_distinct_and_ordinary_aggregates_share_null_semantics(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (g BIGINT,x BIGINT,s VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (1,1,'a'),(1,1,'b'),(1,2,'a'),(1,NULL,NULL),(2,NULL,NULL)").unwrap();
        let out=rows(db.execute("SELECT g,COUNT(DISTINCT x),SUM(DISTINCT x),COUNT(DISTINCT s),COUNT(*),SUM(x),MIN(DISTINCT x) FROM t GROUP BY g ORDER BY g").unwrap());
        assert_eq!(out,vec![vec![Value::Integer(1),Value::Count(2),Value::Integer(3),Value::Count(2),Value::Count(4),Value::Integer(4),Value::Integer(1)],
            vec![Value::Integer(2),Value::Count(0),Value::Null,Value::Count(0),Value::Count(1),Value::Null,Value::Null]]);
        assert_eq!(rows(db.execute("SELECT COUNT(DISTINCT x),SUM(DISTINCT x) FROM t WHERE g=99").unwrap()),vec![vec![Value::Count(0),Value::Null]]);
    }
    #[test]
    fn overlapping_affine_blocks_and_filtered_intervals(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x BIGINT)").unwrap();
        for (a,b) in [(0,63),(32,95)]{
            let v=(a..=b).rev().map(|n|format!("({n})")).collect::<Vec<_>>().join(",");
            db.execute(&format!("INSERT INTO t VALUES {v}")).unwrap();
        }
        assert_eq!(rows(db.execute("SELECT COUNT(DISTINCT x),SUM(DISTINCT x) FROM t WHERE x BETWEEN 20 AND 80").unwrap()),vec![vec![Value::Count(61),Value::Integer(3050)]]);
        assert_eq!(rows(db.execute("SELECT COUNT(DISTINCT x),SUM(DISTINCT x) FROM t WHERE x IN (0,32,95)").unwrap()),vec![vec![Value::Count(3),Value::Integer(127)]]);
    }
    #[test]
    fn wide_pairs_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x HUGEINT,u UHUGEINT)").unwrap();
        db.execute("INSERT INTO t VALUES (18446744073709551616,0),(18446744073709551617,340282366920938463463374607431768211455),(18446744073709551616,0),(NULL,NULL)").unwrap();
        db.execute("CREATE TABLE d AS SELECT COUNT(DISTINCT u) AS n,SUM(DISTINCT x) AS s FROM t").unwrap();
        assert_eq!(rows(db.execute("SELECT n,s FROM d").unwrap()),vec![vec![Value::Integer(2),Value::Integer(36893488147419103233)]]);
        assert!(db.execute("SELECT COUNT(DISTINCT *) FROM t").is_err());
    }
}


#[cfg(test)]
mod set_operation_tests{
    use crate::database::{Database,Limits,LogicalType,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    fn values(xs:&[Option<i128>])->Vec<Vec<Value>>{
        xs.iter().map(|v|vec![v.map_or(Value::Null,Value::Integer)]).collect()
    }
    #[test]
    fn all_six_set_operations_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a (x BIGINT)").unwrap();
        db.execute("CREATE TABLE b (y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(1),(2),(NULL),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1),(3),(3),(NULL)").unwrap();
        for (op,want) in [
            ("UNION",vec![Some(1),Some(2),Some(3),None]),
            ("UNION ALL",vec![Some(1),Some(1),Some(1),Some(2),Some(3),Some(3),None,None,None]),
            ("INTERSECT",vec![Some(1),None]),("INTERSECT ALL",vec![Some(1),None]),
            ("EXCEPT",vec![Some(2)]),("EXCEPT ALL",vec![Some(1),Some(2),None])]{
            let q=format!("SELECT x FROM a {op} SELECT y FROM b ORDER BY x");
            assert_eq!(rows(db.execute(&q).unwrap()),values(&want),"{q}");
        }
        assert_eq!(rows(db.execute("SELECT x FROM a UNION SELECT y FROM b ORDER BY 1 DESC NULLS FIRST LIMIT 2 OFFSET 1").unwrap()),values(&[Some(3),Some(2)]));
    }
    #[test]
    fn set_precedence_and_lossless_types_even_when_empty(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a (x TINYINT)").unwrap();
        db.execute("CREATE TABLE b (x UTINYINT)").unwrap();
        db.execute("CREATE TABLE c (x SMALLINT)").unwrap();
        db.execute("INSERT INTO a VALUES (-1),(1)").unwrap();
        db.execute("INSERT INTO b VALUES (2),(255)").unwrap();
        db.execute("INSERT INTO c VALUES (2)").unwrap();
        assert_eq!(rows(db.execute("SELECT x FROM a UNION SELECT x FROM b INTERSECT SELECT x FROM c ORDER BY x").unwrap()),values(&[Some(-1),Some(1),Some(2)]));
        db.execute("CREATE TABLE d AS SELECT x FROM a WHERE x=99 UNION ALL SELECT x FROM b WHERE x=99").unwrap();
        assert_eq!(db.column_types("d"),Some([LogicalType::SmallInt].as_slice()));
        assert!(db.execute("SELECT x FROM a UNION SELECT x,x FROM b").is_err());
    }
    #[test]
    fn logical_text_equality_and_compressed_bag_result_limit(){
        let mut limits=Limits::default();limits.max_result_rows=2;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE a (x VARCHAR)").unwrap();
        db.execute("CREATE TABLE b (x VARCHAR)").unwrap();
        db.execute("INSERT INTO a VALUES ('z'),('z'),('z'),('z'),('z')").unwrap();
        db.execute("INSERT INTO b VALUES ('a'),('z'),('z'),('z')").unwrap();
        assert_eq!(rows(db.execute("SELECT x FROM a EXCEPT ALL SELECT x FROM b ORDER BY x").unwrap()),
            vec![vec![Value::Text("z".into())];2]);
        assert_eq!(rows(db.execute("SELECT x FROM a UNION SELECT x FROM b ORDER BY x").unwrap()),
            vec![vec![Value::Text("a".into())],vec![Value::Text("z".into())]]);
        assert!(db.execute("SELECT x FROM a UNION ALL SELECT x FROM b").is_err());
        assert_eq!(rows(db.execute("SELECT x FROM a UNION ALL SELECT x FROM b LIMIT 2 OFFSET 4").unwrap()),
            vec![vec![Value::Text("z".into())],vec![Value::Text("a".into())]]);
        // The nested INTERSECT ALL has three rows, exceeding the
        // client result cap, but is never a separate client result.
        assert_eq!(rows(db.execute("SELECT x FROM a WHERE x='absent' UNION ALL SELECT x FROM a INTERSECT ALL SELECT x FROM b LIMIT 2 OFFSET 1").unwrap()),
            vec![vec![Value::Text("z".into())];2]);
    }
}


#[cfg(test)]
mod union_by_name_tests{
    use crate::database::{Database,Limits,LogicalType,ResultSet,Value};
    fn rows(r:ResultSet)->(Vec<String>,Vec<Vec<Value>>){
        let ResultSet::Rows{columns,rows}=r else{panic!("expected rows")};(columns,rows)
    }
    #[test]
    fn aligns_columns_and_nulls_before_duplicate_elimination(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a (id BIGINT, name VARCHAR)").unwrap();
        db.execute("CREATE TABLE b (name VARCHAR, id BIGINT, amount INTEGER)").unwrap();
        db.execute("INSERT INTO a VALUES (1,'a'),(1,'a'),(2,'b')").unwrap();
        db.execute("INSERT INTO b VALUES ('a',1,NULL),('c',3,7)").unwrap();
        let (names,out)=rows(db.execute("SELECT * FROM a UNION BY NAME SELECT * FROM b ORDER BY id").unwrap());
        assert_eq!(names,vec!["id","name","amount"]);
        assert_eq!(out,vec![vec![Value::Integer(1),Value::Text("a".into()),Value::Null],
            vec![Value::Integer(2),Value::Text("b".into()),Value::Null],
            vec![Value::Integer(3),Value::Text("c".into()),Value::Integer(7)]]);
        assert_eq!(rows(db.execute("SELECT * FROM a UNION ALL BY NAME SELECT * FROM b").unwrap()).1.len(),5);
        assert!(db.execute("SELECT id,id FROM a UNION BY NAME SELECT * FROM b").is_err());
    }
    #[test]
    fn empty_branches_widen_schema_and_preserve_ctas_and_insert(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a (id TINYINT)").unwrap();
        db.execute("CREATE TABLE b (id UTINYINT, note VARCHAR)").unwrap();
        db.execute("CREATE TABLE c (flag BOOLEAN)").unwrap();
        db.execute("INSERT INTO b VALUES (255,'b')").unwrap();
        db.execute("CREATE TABLE result AS SELECT * FROM a UNION ALL BY NAME SELECT * FROM b UNION ALL BY NAME SELECT * FROM c").unwrap();
        assert_eq!(db.column_types("result"),Some([LogicalType::SmallInt,LogicalType::Varchar,LogicalType::Boolean].as_slice()));
        assert_eq!(rows(db.execute("SELECT * FROM result").unwrap()).1,vec![vec![Value::Integer(255),Value::Text("b".into()),Value::Null]]);
        db.execute("INSERT INTO result BY NAME SELECT * FROM a UNION ALL BY NAME SELECT * FROM b").unwrap();
        assert_eq!(rows(db.execute("SELECT COUNT(*) FROM result").unwrap()).1,vec![vec![Value::Count(2)]]);
    }
    #[test]
    fn compressed_runs_and_mixed_positional_chain(){
        let mut limits=Limits::default();limits.max_result_rows=2;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE a (x BIGINT)").unwrap();
        db.execute("CREATE TABLE b (y BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1),(1),(1),(1)").unwrap();
        db.execute("INSERT INTO b VALUES (2),(2),(2)").unwrap();
        assert_eq!(rows(db.execute("SELECT * FROM a UNION ALL BY NAME SELECT * FROM b LIMIT 2 OFFSET 3").unwrap()).1,
            vec![vec![Value::Integer(1),Value::Null],vec![Value::Null,Value::Integer(2)]]);
        assert_eq!(rows(db.execute("SELECT x AS y FROM a UNION BY NAME SELECT y FROM b EXCEPT SELECT y FROM b ORDER BY y").unwrap()).1,
            vec![vec![Value::Integer(1)]]);
    }
}


#[cfg(test)]
mod cte_tests{
    use crate::database::{Database,Limits,LogicalType,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn cte_scope_chain_aliases_and_shadow_restore(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT,n BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,5),(2,9),(3,12)").unwrap();
        db.execute("CREATE TABLE q (id BIGINT)").unwrap();
        db.execute("INSERT INTO q VALUES (99)").unwrap();
        assert_eq!(rows(db.execute("WITH q AS (SELECT id,n FROM t WHERE n>=9), r(k,v) AS MATERIALIZED (SELECT * FROM q) SELECT k,v FROM r ORDER BY k").unwrap()),
            vec![vec![Value::Integer(2),Value::Integer(9)],vec![Value::Integer(3),Value::Integer(12)]]);
        assert_eq!(rows(db.execute("SELECT id FROM q").unwrap()),vec![vec![Value::Integer(99)]]);
        assert!(db.column_types("r").is_none());
        assert!(db.execute("WITH q AS (SELECT * FROM t), r AS (SELECT absent FROM q) SELECT * FROM r").is_err());
        assert_eq!(rows(db.execute("SELECT id FROM q").unwrap()),vec![vec![Value::Integer(99)]]);
    }
    #[test]
    fn cte_identity_view_reuses_rows_above_output_cap(){
        let mut limits=Limits::default();limits.max_result_rows=2;
        let mut db=Database::new(limits);
        db.execute("CREATE TABLE t (id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1),(2),(3),(4)").unwrap();
        assert_eq!(rows(db.execute("WITH q AS (SELECT * FROM t) SELECT COUNT(*) FROM q").unwrap()),vec![vec![Value::Count(4)]]);
        assert_eq!(rows(db.execute("WITH q AS (SELECT * FROM t) SELECT id FROM q WHERE id=2 UNION ALL SELECT id FROM q WHERE id=3 ORDER BY id").unwrap()),vec![vec![Value::Integer(2)],vec![Value::Integer(3)]]);
        assert!(db.execute("WITH q AS (SELECT * FROM t) SELECT * FROM q").is_err());
        assert!(db.column_types("q").is_none());
    }
    #[test]
    fn cte_ctas_and_insert_keep_empty_types(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (x UHUGEINT,s VARCHAR)").unwrap();
        db.execute("INSERT INTO t VALUES (340282366920938463463374607431768211455,'a')").unwrap();
        db.execute("CREATE TABLE d AS WITH q AS (SELECT * FROM t WHERE s='absent') SELECT * FROM q").unwrap();
        assert_eq!(db.column_types("d"),Some([LogicalType::UHugeInt,LogicalType::Varchar].as_slice()));
        db.execute("INSERT INTO d WITH q AS (SELECT * FROM t) SELECT * FROM q").unwrap();
        assert_eq!(rows(db.execute("SELECT * FROM d").unwrap()),vec![vec![Value::Unsigned(u128::MAX),Value::Text("a".into())]]);
        assert!(db.column_types("q").is_none());
        assert!(db.execute("WITH q(k) AS (SELECT * FROM t) SELECT * FROM q").is_err());
        assert!(db.execute("WITH q AS (SELECT * FROM t), q AS (SELECT * FROM t) SELECT * FROM q").is_err());
    }
}


#[cfg(test)]
mod recursive_cte_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn delta_recursion_closes_cyclic_graph(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (id BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1),(1)").unwrap();
        db.execute("CREATE TABLE edge (src BIGINT,dst BIGINT)").unwrap();
        db.execute("INSERT INTO edge VALUES (1,2),(1,3),(2,3),(3,1),(3,4),(4,4)").unwrap();
        let result=db.execute("WITH RECURSIVE reach(id) AS (SELECT id FROM seed UNION SELECT e.dst FROM reach AS r JOIN edge AS e ON r.id=e.src) SELECT id FROM reach ORDER BY id").unwrap();
        assert_eq!(rows(result),(1..=4).map(|i|vec![Value::Integer(i)]).collect::<Vec<_>>());
        assert!(db.column_types("reach").is_none());
    }
    #[test]
    fn union_all_retains_multiplicity_and_scalar_rounds(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (n BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1),(1)").unwrap();
        let result=db.execute("WITH RECURSIVE q(n) AS (SELECT n FROM seed UNION ALL SELECT n+1 AS n FROM q WHERE n<4) SELECT n,COUNT(*) FROM q GROUP BY n ORDER BY n").unwrap();
        assert_eq!(rows(result),(1..=4).map(|i|vec![Value::Integer(i),Value::Count(2)]).collect::<Vec<_>>());
    }
    #[test]
    fn recursion_limit_and_shadow_restore(){
        let mut db=Database::default();
        db.execute("CREATE TABLE q (n BIGINT)").unwrap();
        db.execute("INSERT INTO q VALUES (99)").unwrap();
        db.execute("CREATE TABLE seed (n BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1)").unwrap();
        assert!(db.execute("WITH RECURSIVE q(n) AS (SELECT n FROM seed UNION ALL SELECT n FROM q) SELECT n FROM q").is_err());
        assert_eq!(rows(db.execute("SELECT n FROM q").unwrap()),vec![vec![Value::Integer(99)]]);
        assert_eq!(rows(db.execute("WITH RECURSIVE q(n) AS (SELECT n FROM seed UNION SELECT a.n FROM q AS a JOIN q AS b ON a.n=b.n) SELECT n FROM q").unwrap()),vec![vec![Value::Integer(1)]]);
        assert_eq!(rows(db.execute("SELECT n FROM q").unwrap()),vec![vec![Value::Integer(99)]]);
    }
    #[test]
    fn empty_anchor_and_ctas_recursive_scope(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (n BIGINT)").unwrap();
        db.execute("CREATE TABLE result AS WITH RECURSIVE q(n) AS (SELECT n FROM seed UNION SELECT n+1 AS n FROM q WHERE n<4) SELECT n FROM q").unwrap();
        assert!(rows(db.execute("SELECT n FROM result").unwrap()).is_empty());
        db.execute("INSERT INTO seed VALUES (1)").unwrap();
        db.execute("INSERT INTO result WITH RECURSIVE q(n) AS (SELECT n FROM seed UNION SELECT n+1 AS n FROM q WHERE n<4) SELECT n FROM q").unwrap();
        assert_eq!(rows(db.execute("SELECT n FROM result ORDER BY n").unwrap()),(1..=4).map(|i|vec![Value::Integer(i)]).collect::<Vec<_>>());
    }
}


#[cfg(test)]
mod keyed_cte_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn keyed_recursion_overwrites_payload_and_terminates_on_unchanged(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1,1),(2,2)").unwrap();
        assert_eq!(rows(db.execute("WITH RECURSIVE q(k,v) USING KEY(k) AS (SELECT * FROM seed UNION SELECT k,v+1 AS v FROM q WHERE v<4) SELECT k,v FROM q ORDER BY k").unwrap()),
            vec![vec![Value::Integer(1),Value::Integer(4)],vec![Value::Integer(2),Value::Integer(4)]]);
        assert_eq!(rows(db.execute("WITH RECURSIVE q(k,v) USING KEY(k) AS (SELECT * FROM seed UNION SELECT * FROM q) SELECT COUNT(*) FROM q").unwrap()),vec![vec![Value::Count(2)]]);
        assert!(db.execute("WITH RECURSIVE q(k,v) USING KEY(k) AS (SELECT * FROM seed UNION ALL SELECT * FROM q) SELECT * FROM q").is_err());
    }
    #[test]
    fn recurring_snapshot_is_distinct_from_frontier(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1,10),(2,20)").unwrap();
        db.execute("CREATE TABLE edge (src BIGINT,dst BIGINT)").unwrap();
        db.execute("INSERT INTO edge VALUES (1,3),(3,4)").unwrap();
        let q="WITH RECURSIVE q(k,v) USING KEY(k) AS (SELECT * FROM seed UNION SELECT e.dst,a.v FROM q AS f JOIN edge AS e ON f.k=e.src JOIN recurring.q AS a ON f.v=a.v) SELECT k,v FROM q ORDER BY k";
        assert_eq!(rows(db.execute(q).unwrap()),vec![vec![Value::Integer(1),Value::Integer(10)],vec![Value::Integer(2),Value::Integer(20)],vec![Value::Integer(3),Value::Integer(10)],vec![Value::Integer(4),Value::Integer(10)]]);
        let q="WITH RECURSIVE q(k,v) USING KEY(k) AS (SELECT * FROM seed UNION SELECT f.k,a.v FROM q AS f JOIN recurring.q AS a ON f.k=a.k) SELECT k,v FROM q ORDER BY k";
        assert_eq!(rows(db.execute(q).unwrap()),vec![vec![Value::Integer(1),Value::Integer(10)],vec![Value::Integer(2),Value::Integer(20)]]);
        assert!(db.execute("SELECT * FROM recurring.q").is_err());
        assert!(db.column_types("q").is_none());
    }
    #[test]
    fn keyed_composite_alias_binding_and_cleanup(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (a BIGINT,b VARCHAR,v BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1,'x',2),(1,'y',3)").unwrap();
        let q="WITH RECURSIVE q(a,b,v) USING KEY(a,b) AS (SELECT * FROM seed UNION SELECT a,b,v+1 AS v FROM q WHERE v<4) SELECT a,b,v FROM q ORDER BY b";
        assert_eq!(rows(db.execute(q).unwrap()),vec![vec![Value::Integer(1),Value::Text("x".into()),Value::Integer(4)],vec![Value::Integer(1),Value::Text("y".into()),Value::Integer(4)]]);
        assert!(db.execute("WITH RECURSIVE q USING KEY(missing) AS (SELECT * FROM seed UNION SELECT * FROM q) SELECT * FROM q").is_err());
        assert!(db.execute("WITH RECURSIVE q USING KEY(a,a) AS (SELECT * FROM seed UNION SELECT * FROM q) SELECT * FROM q").is_err());
        assert!(db.column_types("q").is_none());
    }
}


#[cfg(test)]
mod recursive_payload_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn recursive_min_and_max_with_distinct_frontier(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,lo BIGINT,hi BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1,5,1),(1,8,2),(2,NULL,NULL)").unwrap();
        let q="WITH RECURSIVE q(k,lo,hi) USING KEY(k,MIN(lo),MAX(hi)) AS (SELECT * FROM seed UNION SELECT k,lo-1 AS lo,hi+1 AS hi FROM q WHERE lo>1) SELECT * FROM q ORDER BY k";
        assert_eq!(rows(db.execute(q).unwrap()),vec![
            vec![Value::Integer(1),Value::Integer(1),Value::Integer(6)],
            vec![Value::Integer(2),Value::Null,Value::Null]]);
    }
    #[test]
    fn aggregate_union_all_preserves_raw_frontier_and_minimum_state(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1,4),(1,2)").unwrap();
        let q="WITH RECURSIVE q(k,v) USING KEY(k,MAX(v)) AS (SELECT * FROM seed UNION ALL SELECT k,v-1 AS v FROM q WHERE v>0) SELECT * FROM q";
        assert_eq!(rows(db.execute(q).unwrap()),vec![vec![Value::Integer(1),Value::Integer(4)]]);
    }
    #[test]
    fn recursive_payload_binding_rejects_ambiguous_specifications(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,v BIGINT)").unwrap();
        for spec in ["k,min(k)","k,min(v),max(v)","k,max(absent)","k,avg(v)","min(v)"]{
            let q=format!("WITH RECURSIVE q USING KEY({spec}) AS (SELECT * FROM seed UNION SELECT * FROM q) SELECT * FROM q");
            assert!(db.execute(&q).is_err(),"{q}");
            assert!(db.column_types("q").is_none());
        }
    }
}


#[cfg(test)]
mod recursive_accumulator_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn recursive_sum_count_have_widened_result_and_raw_input_frontier(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,n BIGINT,v BIGINT,c BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1,3,3,1),(1,2,2,NULL),(2,0,NULL,NULL)").unwrap();
        let q="CREATE TABLE result AS WITH RECURSIVE q USING KEY(k,SUM(v),COUNT(c)) AS (SELECT * FROM seed UNION ALL SELECT k,n-1 AS n,v-1 AS v,c FROM q WHERE n>1) SELECT * FROM q";
        db.execute(q).unwrap();
        assert_eq!(db.column_types("result"),Some([LogicalType::BigInt,LogicalType::BigInt,LogicalType::HugeInt,LogicalType::BigInt].as_slice()));
        let r=rows(db.execute("SELECT k,v,c FROM result ORDER BY k").unwrap());
        assert_eq!(r,vec![vec![Value::Integer(1),Value::Integer(9),Value::Integer(3)],
            vec![Value::Integer(2),Value::Null,Value::Integer(0)]]);
    }
    #[test]
    fn recursive_union_observes_finalized_count_and_restores_scope(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,c BIGINT)").unwrap();
        db.execute("INSERT INTO seed VALUES (1,1)").unwrap();
        let q="WITH RECURSIVE q USING KEY(k,COUNT(c)) AS (SELECT * FROM seed UNION SELECT k,c FROM q WHERE c<3) SELECT * FROM q";
        assert_eq!(rows(db.execute(q).unwrap()),vec![vec![Value::Integer(1),Value::Integer(3)]]);
        assert!(db.column_types("q").is_none());
    }
    #[test]
    fn recursive_sum_rejects_unsupported_domain_and_average(){
        let mut db=Database::default();
        db.execute("CREATE TABLE seed (k BIGINT,s VARCHAR)").unwrap();
        for spec in ["k,sum(s)","k,avg(s)"]{
            let q=format!("WITH RECURSIVE q USING KEY({spec}) AS (SELECT * FROM seed UNION ALL SELECT * FROM q) SELECT * FROM q");
            assert!(db.execute(&q).is_err());
        }
    }
}


#[cfg(test)]
mod floating_sql_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn float_and_double_literals_order_and_null(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (f REAL,d DOUBLE PRECISION)").unwrap();
        db.execute("INSERT INTO t VALUES (16777217,1.25),(1.5,-2e0),(-0.0,'-inf'),(0.0,'NaN'),(NULL,NULL)").unwrap();
        assert_eq!(db.column_types("t"),Some([LogicalType::Float,LogicalType::Double].as_slice()));
        assert_eq!(rows(db.execute("SELECT f FROM t WHERE d BETWEEN -2.0 AND 1.25 ORDER BY f").unwrap()),
            vec![vec![Value::float(1.5)],vec![Value::float(16777216.0)]]);
        assert_eq!(rows(db.execute("SELECT d FROM t ORDER BY d").unwrap()),vec![
            vec![Value::float(f64::NEG_INFINITY)],vec![Value::float(-2.0)],vec![Value::float(1.25)],vec![Value::float(f64::NAN)],vec![Value::Null]]);
        assert_eq!(rows(db.execute("SELECT DISTINCT f FROM t WHERE f=0 ORDER BY f").unwrap()),vec![vec![Value::float(0.0)]]);
        assert_eq!(rows(db.execute("SELECT COUNT(d),MIN(d),MAX(d) FROM t").unwrap()),
            vec![vec![Value::Count(4),Value::float(f64::NEG_INFINITY),Value::float(f64::NAN)]]);
    }
    #[test]
    fn float_dml_defaults_and_checks(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT, f FLOAT DEFAULT .5 CHECK(f>=-1.0))").unwrap();
        assert_eq!(rows(db.execute("INSERT INTO t(id) VALUES(1) RETURNING f").unwrap()),vec![vec![Value::float(0.5)]]);
        assert!(db.execute("UPDATE t SET f=-2.5 WHERE id=1").is_err());
        assert_eq!(rows(db.execute("UPDATE t SET f=2.5e-1 WHERE id=1 RETURNING f").unwrap()),vec![vec![Value::float(0.25)]]);
        assert_eq!(rows(db.execute("DELETE FROM t WHERE f=0.25 RETURNING f").unwrap()),vec![vec![Value::float(0.25)]]);
    }
    #[test]
    fn floating_sum_ctas_and_union_widening(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a (f FLOAT)").unwrap();
        db.execute("CREATE TABLE b (f DOUBLE)").unwrap();
        db.execute("INSERT INTO a VALUES (0.25),(1.5),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (0.25)").unwrap();
        db.execute("CREATE TABLE c AS SELECT f FROM a UNION SELECT f FROM b").unwrap();
        assert_eq!(db.column_types("c"),Some([LogicalType::Double].as_slice()));
        db.execute("CREATE TABLE s AS SELECT SUM(f) AS v FROM c").unwrap();
        assert_eq!(db.column_types("s"),Some([LogicalType::Double].as_slice()));
        assert_eq!(rows(db.execute("SELECT v FROM s").unwrap()),vec![vec![Value::float(1.75)]]);
        assert_eq!(rows(db.execute("SELECT f+1 FROM a ORDER BY f").unwrap()),vec![vec![Value::float(1.25)],vec![Value::float(2.5)],vec![Value::Null]]);
        assert_eq!(rows(db.execute("SELECT CAST(f AS BIGINT) FROM a ORDER BY f").unwrap()),vec![vec![Value::Integer(0)],vec![Value::Integer(2)],vec![Value::Null]]);
        assert!(db.execute("SELECT COUNT(DISTINCT f) FROM a").is_err());
        assert!(db.execute("SELECT a.f FROM a JOIN b ON a.f=b.f").is_err());
    }
}


#[cfg(test)]
mod decimal_sql_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    use crate::numeric::{Decimal,DecimalType};
    fn ty(w:u8,s:u8)->LogicalType{LogicalType::Decimal(DecimalType::new(w,s).unwrap())}
    fn d(w:u8,s:u8,v:&str)->Value{Value::Decimal(Decimal::parse_exact(DecimalType::new(w,s).unwrap(),v).unwrap())}
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn decimal_catalog_dml_rounding_and_predicates(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT, a DECIMAL(12,2) DEFAULT 1.235 CHECK(a>=-100), b NUMERIC(38,6))").unwrap();
        assert_eq!(db.column_types("t"),Some([LogicalType::BigInt,ty(12,2),ty(38,6)].as_slice()));
        let r=db.execute("INSERT INTO t(id,b) VALUES (1,99999999999999999999999999999999.999999) RETURNING a,b").unwrap();
        assert_eq!(rows(r),vec![vec![d(12,2,"1.24"),d(38,6,"99999999999999999999999999999999.999999")]]);
        db.execute("INSERT INTO t VALUES (2,-1.235,-18446744073709.551616),(3,NULL,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT a FROM t WHERE b<0 ORDER BY a").unwrap()),vec![vec![d(12,2,"-1.24")]]);
        assert_eq!(rows(db.execute("SELECT a FROM t WHERE a BETWEEN -2 AND 2.00 ORDER BY a").unwrap()),vec![vec![d(12,2,"-1.24")],vec![d(12,2,"1.24")]]);
        assert!(db.execute("UPDATE t SET a=-101.00 WHERE id=1").is_err());
        assert!(db.execute("SELECT a FROM t WHERE a=0.001").is_err());
        assert_eq!(rows(db.execute("UPDATE t SET a=.5 WHERE id=1 RETURNING a").unwrap()),vec![vec![d(12,2,"0.50")]]);
        assert_eq!(rows(db.execute("DELETE FROM t WHERE a=0.5 RETURNING a").unwrap()),vec![vec![d(12,2,"0.50")]]);
    }
    #[test]
    fn decimal_sum_and_grouping_keep_declared_scale(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (a DECIMAL(18,2))").unwrap();
        db.execute("INSERT INTO t VALUES (0.10),(0.20),(0.20),(NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT SUM(a),MIN(a),MAX(a),COUNT(a) FROM t").unwrap()),
            vec![vec![d(38,2,"0.50"),d(18,2,"0.10"),d(18,2,"0.20"),Value::Count(3)]]);
        assert_eq!(rows(db.execute("SELECT a,COUNT(*) FROM t GROUP BY a ORDER BY a").unwrap()),
            vec![vec![d(18,2,"0.10"),Value::Count(1)],vec![d(18,2,"0.20"),Value::Count(2)],vec![Value::Null,Value::Count(1)]]);
        assert_eq!(rows(db.execute("SELECT SUM(a) FROM t WHERE a IS NULL").unwrap()),vec![vec![Value::Null]]);
        db.execute("CREATE TABLE s AS SELECT SUM(a) AS total FROM t").unwrap();
        assert_eq!(db.column_types("s"),Some([ty(38,2)].as_slice()));
        assert_eq!(rows(db.execute("SELECT total FROM s").unwrap()),vec![vec![d(38,2,"0.50")]]);
    }
    #[test]
    fn decimal_union_rescales_exactly_before_equality(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a (v DECIMAL(10,2))").unwrap();
        db.execute("CREATE TABLE b (v DECIMAL(12,4))").unwrap();
        db.execute("INSERT INTO a VALUES (1.20),(-3.45),(NULL)").unwrap();
        db.execute("INSERT INTO b VALUES (1.2000),(1.2345),(NULL)").unwrap();
        db.execute("CREATE TABLE c AS SELECT v FROM a UNION SELECT v FROM b").unwrap();
        assert_eq!(db.column_types("c"),Some([ty(12,4)].as_slice()));
        assert_eq!(rows(db.execute("SELECT v FROM c ORDER BY v").unwrap()),vec![
            vec![d(12,4,"-3.4500")],vec![d(12,4,"1.2000")],vec![d(12,4,"1.2345")],vec![Value::Null]]);
    }
    #[test]
    fn decimal_bounds_and_unsupported_paths_fail_closed(){
        let mut db=Database::default();
        for spec in ["DECIMAL(0,0)","DECIMAL(39,0)","DECIMAL(4,5)"]{
            assert!(db.execute(&format!("CREATE TABLE bad(v {spec})")).is_err());
        }
        db.execute("CREATE TABLE t (v DECIMAL(4,2))").unwrap();
        assert!(db.execute("INSERT INTO t VALUES (99.995)").is_err());
        db.execute("CREATE TABLE w (v DECIMAL(38,0))").unwrap();
        db.execute("INSERT INTO w VALUES (99999999999999999999999999999999999999),(1)").unwrap();
        assert!(db.execute("SELECT SUM(v) FROM w").is_err());
        assert!(rows(db.execute("SELECT v+1 FROM t").unwrap()).is_empty());
        assert!(rows(db.execute("SELECT CAST(v AS BIGINT) FROM t").unwrap()).is_empty());
        assert!(db.execute("SELECT COUNT(DISTINCT v) FROM t").is_err());
        assert!(db.execute("SELECT a.v FROM t AS a JOIN t AS b ON a.v=b.v").is_err());
        assert!(db.execute("ALTER TABLE t ALTER COLUMN v TYPE BIGINT").is_err());
    }
}


#[cfg(test)]
mod typed_arithmetic_sql_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    use crate::numeric::{Decimal,DecimalType};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    fn dec(w:u8,s:u8,text:&str)->Value{
        Value::Decimal(Decimal::parse_exact(DecimalType::new(w,s).unwrap(),text).unwrap())
    }
    #[test]
    fn decimal_projection_exact_scale_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT, a DECIMAL(8,2),b DECIMAL(4,1))").unwrap();
        db.execute("INSERT INTO t VALUES (1,1.25,2.0),(2,-3.50,1.5),(3,NULL,2.0)").unwrap();
        let q="CREATE TABLE c AS SELECT id,a*b AS product,a+0.25 AS total FROM t";
        db.execute(q).unwrap();
        assert_eq!(db.column_types("c"),Some([LogicalType::BigInt,
            LogicalType::Decimal(DecimalType::new(12,3).unwrap()),
            LogicalType::Decimal(DecimalType::new(9,2).unwrap())].as_slice()));
        assert_eq!(rows(db.execute("SELECT product,total FROM c ORDER BY id").unwrap()),vec![
            vec![dec(12,3,"2.500"),dec(9,2,"1.50")],
            vec![dec(12,3,"-5.250"),dec(9,2,"-3.25")],
            vec![Value::Null,Value::Null]]);
    }
    #[test]
    fn float_precision_and_double_promotion(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT,f FLOAT,d DOUBLE)").unwrap();
        db.execute("INSERT INTO t VALUES (1,16777216,1.0),(2,NULL,2.0)").unwrap();
        let q="SELECT f+1 AS narrow,f+d AS wide,CAST(f AS DOUBLE)+1 AS promoted FROM t ORDER BY id";
        assert_eq!(rows(db.execute(q).unwrap()),vec![
            vec![Value::float(16777216.0),Value::float(16777217.0),Value::float(16777217.0)],
            vec![Value::Null,Value::Null,Value::Null]]);
    }
    #[test]
    fn filtered_decimal_cast_never_evaluates_excluded_rows(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT,a DECIMAL(8,3))").unwrap();
        db.execute("INSERT INTO t VALUES (1,1.235),(2,99999.999),(3,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT CAST(a AS DECIMAL(4,2)) AS x FROM t WHERE id=1").unwrap()),vec![vec![dec(4,2,"1.24")]]);
        assert!(db.execute("SELECT CAST(a AS DECIMAL(4,2)) FROM t").is_err());
        assert_eq!(rows(db.execute("SELECT TRY_CAST(a AS DECIMAL(4,2)) AS x FROM t ORDER BY id").unwrap()),vec![
            vec![dec(4,2,"1.24")],vec![Value::Null],vec![Value::Null]]);
    }
    #[test]
    fn typed_literal_binding_on_integer_schema_and_precision_limit(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1)").unwrap();
        assert_eq!(rows(db.execute("SELECT CAST(1.5 AS FLOAT)*2 FROM t").unwrap()),vec![vec![Value::float(3.0)]]);
        assert!(db.execute("SELECT CAST(1 AS DECIMAL(38,0))+1 FROM t").is_err());
        assert!(db.execute("SELECT id+0.25 FROM t").is_err());
    }
}


#[cfg(test)]
mod typed_aggregate_sql_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    use crate::numeric::{Decimal,DecimalType};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    fn dec(w:u8,s:u8,text:&str)->Value{
        Value::Decimal(Decimal::parse_exact(DecimalType::new(w,s).unwrap(),text).unwrap())
    }
    #[test]
    fn computed_decimal_aggregates_and_masked_polynomial_sum(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT,a DECIMAL(6,2),b DECIMAL(6,2))").unwrap();
        db.execute("INSERT INTO t VALUES (1,1.00,2.00),(2,2.00,4.00),(3,3.00,6.00),(4,4.00,8.00)").unwrap();
        let q="SELECT SUM(a*b),SUM(a+b),COUNT(a*b),MIN(a*b),MAX(a*b) FROM t WHERE id<>2";
        assert_eq!(rows(db.execute(q).unwrap()),vec![vec![dec(38,4,"52.0000"),
            dec(38,2,"24.00"),Value::Count(3),dec(12,4,"2.0000"),dec(12,4,"32.0000")]]);
        db.execute("CREATE TABLE c AS SELECT SUM(a*b) AS total FROM t").unwrap();
        assert_eq!(db.column_types("c"),Some([LogicalType::Decimal(DecimalType::new(38,4).unwrap())].as_slice()));
        assert_eq!(rows(db.execute("SELECT total FROM c").unwrap()),vec![vec![dec(38,4,"60.0000")]]);
    }
    #[test]
    fn computed_aggregates_group_null_and_empty(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (g BIGINT,a DECIMAL(6,2),b DECIMAL(6,2))").unwrap();
        db.execute("INSERT INTO t VALUES (1,1.00,2.00),(1,NULL,4.00),(2,NULL,NULL)").unwrap();
        let q="SELECT g,SUM(a*b),COUNT(a*b),COUNT(*) FROM t GROUP BY g ORDER BY g";
        assert_eq!(rows(db.execute(q).unwrap()),vec![
            vec![Value::Integer(1),dec(38,4,"2.0000"),Value::Count(1),Value::Count(2)],
            vec![Value::Integer(2),Value::Null,Value::Count(0),Value::Count(1)]]);
        assert_eq!(rows(db.execute("SELECT SUM(a*b),COUNT(a*b),MAX(a*b) FROM t WHERE g=3").unwrap()),
            vec![vec![Value::Null,Value::Count(0),Value::Null]]);
    }
    #[test]
    fn floating_computed_sum_and_ctas_type(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (a FLOAT,b DOUBLE)").unwrap();
        db.execute("INSERT INTO t VALUES (1.25,2.0),(2.0,3.0),(NULL,4.0)").unwrap();
        db.execute("CREATE TABLE s AS SELECT SUM(a*b) AS total FROM t").unwrap();
        assert_eq!(db.column_types("s"),Some([LogicalType::Double].as_slice()));
        assert_eq!(rows(db.execute("SELECT total FROM s").unwrap()),vec![vec![Value::float(8.5)]]);
    }
}


#[cfg(test)]
mod native_avg_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    #[test]
    fn integer_avg_grouped_and_computed(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (g BIGINT,v BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (1,1),(1,2),(1,NULL),(2,NULL)").unwrap();
        assert_eq!(rows(db.execute("SELECT g,AVG(v),AVG(v*2),COUNT(v) FROM t GROUP BY g ORDER BY g").unwrap()),
            vec![vec![Value::Integer(1),Value::float(1.5),Value::float(3.0),Value::Count(2)],
            vec![Value::Integer(2),Value::Null,Value::Null,Value::Count(0)]]);
        assert_eq!(rows(db.execute("SELECT AVG(v) FROM t WHERE g=3").unwrap()),vec![vec![Value::Null]]);
    }
    #[test]
    fn decimal_avg_masked_product_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT,a DECIMAL(6,2),b DECIMAL(6,2))").unwrap();
        db.execute("INSERT INTO t VALUES (1,1.00,2.00),(2,2.00,4.00),(3,3.00,6.00),(4,4.00,8.00)").unwrap();
        db.execute("CREATE TABLE s AS SELECT AVG(a*b) AS mean FROM t WHERE id<>2").unwrap();
        assert_eq!(db.column_types("s"),Some([LogicalType::Double].as_slice()));
        assert_eq!(rows(db.execute("SELECT mean FROM s").unwrap()),vec![vec![Value::float(52.0/3.0)]]);
    }
    #[test]
    fn floating_avg_ignores_null_and_retains_nonfinite_semantics(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (a FLOAT,b DOUBLE)").unwrap();
        db.execute("INSERT INTO t VALUES (1.25,2.0),(2.0,3.0),(NULL,4.0)").unwrap();
        assert_eq!(rows(db.execute("SELECT AVG(a*b),AVG(a),AVG(b) FROM t").unwrap()),
            vec![vec![Value::float(4.25),Value::float(1.625),Value::float(3.0)]]);
        db.execute("INSERT INTO t VALUES (NULL,'NaN')").unwrap();
        assert_eq!(rows(db.execute("SELECT AVG(b) FROM t").unwrap()),vec![vec![Value::float(f64::NAN)]]);
    }
    #[test]
    fn avg_unsupported_paths_fail_closed(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (k BIGINT,v VARCHAR)").unwrap();
        for q in ["SELECT AVG(v) FROM t",
            "SELECT AVG(a.k) FROM t AS a LEFT JOIN t AS b ON a.k=b.k LEFT JOIN t AS c ON b.k=c.k GROUP BY a.k","SELECT AVG(*) FROM t"]{
            assert!(db.execute(q).is_err(),"{q}");
        }
        db.execute("INSERT INTO t VALUES (1,'a'),(1,'b'),(3,'c'),(NULL,'d')").unwrap();
        let crate::database::ResultSet::Rows{rows,..}=db.execute("SELECT AVG(DISTINCT k) FROM t").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![crate::database::Value::float(2.0)]]);
    }
}


#[cfg(test)]
mod factorized_avg_tests{
    use crate::database::{Database,LogicalType,ResultSet,Value};
    fn rows(r:ResultSet)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=r else{panic!("expected rows")};rows
    }
    fn setup()->Database{
        let mut db=Database::default();
        db.execute("CREATE TABLE a (k BIGINT,v BIGINT)").unwrap();
        db.execute("CREATE TABLE b (k BIGINT,w BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (1,2),(1,4),(1,NULL),(2,9),(3,12),(NULL,15)").unwrap();
        db.execute("INSERT INTO b VALUES (1,3),(1,5),(1,NULL),(2,7),(4,20),(NULL,22)").unwrap();
        db
    }
    #[test]
    fn avg_weighted_by_matching_multiplicity_and_nonnull_count(){
        let mut db=setup();
        let q="SELECT AVG(a.v),AVG(b.w),AVG(a.v*b.w),COUNT(*) FROM a JOIN b ON a.k=b.k";
        assert_eq!(rows(db.execute(q).unwrap()),vec![vec![
            Value::float(27.0/7.0),Value::float(31.0/7.0),Value::float(111.0/5.0),Value::Count(10)]]);
    }
    #[test]
    fn avg_outer_join_and_grouped_null_extension(){
        let mut db=setup();
        let q="SELECT a.k,AVG(a.v),AVG(b.w),AVG(a.v+b.w) FROM a LEFT JOIN b ON a.k=b.k GROUP BY a.k ORDER BY a.k";
        assert_eq!(rows(db.execute(q).unwrap()),vec![
            vec![Value::Integer(1),Value::float(3.0),Value::float(4.0),Value::float(7.0)],
            vec![Value::Integer(2),Value::float(9.0),Value::float(7.0),Value::float(16.0)],
            vec![Value::Integer(3),Value::float(12.0),Value::Null,Value::Null],
            vec![Value::Null,Value::float(15.0),Value::Null,Value::Null]]);
    }
    #[test]
    fn avg_symbolic_ctas_and_empty_input(){
        let mut db=setup();
        db.execute("CREATE TABLE result AS SELECT AVG((a.v+1)*(b.w-1)) AS mean FROM a JOIN b ON a.k=b.k").unwrap();
        assert_eq!(db.column_types("result"),Some([LogicalType::Double].as_slice()));
        assert_eq!(rows(db.execute("SELECT mean FROM result").unwrap()),vec![vec![Value::float(108.0/5.0)]]);
        assert_eq!(rows(db.execute("SELECT AVG(a.v),AVG(a.v*b.w) FROM a JOIN b ON a.k=b.k WHERE a.k=99").unwrap()),
            vec![vec![Value::Null,Value::Null]]);
    }
}

#[cfg(test)]
mod truncate_tests{
    use crate::database::{Database,ResultSet,Value};
    fn count(db:&mut Database,table:&str,expected:u128){
        let ResultSet::Rows{rows,..}=db.execute(&format!("SELECT COUNT(*) FROM {table}")).unwrap()
            else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Count(expected)]]);
    }
    #[test]
    fn truncate_alias_preserves_schema_and_transaction_semantics(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t (id BIGINT PRIMARY KEY,n BIGINT DEFAULT 7)").unwrap();
        db.execute("INSERT INTO t(id) VALUES (1),(2)").unwrap();
        db.execute("BEGIN").unwrap();
        db.execute("TRUNCATE TABLE t").unwrap();
        count(&mut db,"t",0);
        db.execute("ROLLBACK").unwrap();
        count(&mut db,"t",2);
        db.execute("TRUNCATE t;").unwrap();
        count(&mut db,"t",0);
        db.execute("INSERT INTO t(id) VALUES (1)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT n FROM t").unwrap()
            else{panic!("expected rows")};
        assert_eq!(rows,vec![vec![Value::Integer(7)]]);
        for q in ["TRUNCATE missing","TRUNCATE t WHERE id=1","TRUNCATE t RETURNING *","TRUNCATE t, t"]{
            assert!(db.execute(q).is_err(),"{q}");
        }
        count(&mut db,"t",1);
    }
    #[test]
    fn truncate_preserves_foreign_key_checks(){
        let mut db=Database::default();
        db.execute("CREATE TABLE p (id BIGINT PRIMARY KEY)").unwrap();
        db.execute("CREATE TABLE c (id BIGINT REFERENCES p(id))").unwrap();
        db.execute("INSERT INTO p VALUES (1)").unwrap();
        db.execute("INSERT INTO c VALUES (1)").unwrap();
        assert!(db.execute("TRUNCATE p").is_err());
        count(&mut db,"p",1);
        db.execute("TRUNCATE c").unwrap();
        db.execute("TRUNCATE p").unwrap();
        count(&mut db,"p",0);
        count(&mut db,"c",0);
    }
}

#[cfg(test)]
mod conditional_ddl_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn guarded_ddl_preserves_existing_data_and_transaction_catalog(){
        let mut db=Database::default();
        db.execute("DROP TABLE IF EXISTS t").unwrap();
        db.execute("CREATE TABLE IF NOT EXISTS t (x BIGINT PRIMARY KEY)").unwrap();
        db.execute("INSERT INTO t VALUES (1)").unwrap();
        db.execute("CREATE TABLE IF NOT EXISTS t (other VARCHAR)").unwrap();
        db.execute("CREATE TABLE IF NOT EXISTS t AS SELECT x FROM t").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1)]]);
        db.execute("BEGIN").unwrap();
        db.execute("DROP TABLE IF EXISTS t").unwrap();
        db.execute("CREATE TABLE IF NOT EXISTS t (y BIGINT)").unwrap();
        db.execute("ROLLBACK").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM t").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1)]]);
        db.execute("CREATE TABLE IF NOT EXISTS copied AS SELECT x FROM t").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT x FROM copied").unwrap()else{panic!("rows")};
        assert_eq!(rows,vec![vec![Value::Integer(1)]]);
        assert!(db.execute("CREATE TABLE t (x BIGINT)").is_err());
        assert!(db.execute("DROP TABLE missing").is_err());
    }
    #[test]
    fn guarded_drop_keeps_foreign_key_checks(){
        let mut db=Database::default();
        db.execute("CREATE TABLE p (id BIGINT PRIMARY KEY)").unwrap();
        db.execute("CREATE TABLE c (id BIGINT REFERENCES p(id))").unwrap();
        assert!(db.execute("DROP TABLE IF EXISTS p").is_err());
        db.execute("DROP TABLE IF EXISTS c").unwrap();
        db.execute("DROP TABLE IF EXISTS p").unwrap();
        db.execute("DROP TABLE IF EXISTS p").unwrap();
    }
}


/// Parse one built-in logical type without admitting statement syntax.
pub(crate) fn parse_type_expression(text:&str)->Result<LogicalType,String>{
    let aliases=std::collections::BTreeMap::new();
    let mut p=Parser{tokens:lex(text)?,at:0,boolean_nodes:0,scalar_nodes:0,values_nodes:0,with_depth:0,aliases:&aliases,having_aggregates:None};
    let ty=p.logical_type()?;
    if p.peek().is_some(){return Err("unexpected type expression token".into());}
    Ok(ty)
}


#[cfg(test)]
mod nested_with_port_tests{
    use super::*;
    #[test]
    fn nested_with_and_materialization_hints_parse(){
        let Statement::Select(q)=parse("WITH a AS NOT MATERIALIZED (WITH b AS MATERIALIZED (SELECT 1 AS x) SELECT x FROM b) SELECT x FROM a").unwrap()else{panic!("select");};
        assert_eq!(q.ctes.len(),1);
        assert_eq!(q.ctes[0].source.ctes.len(),1);
        assert_eq!(q.ctes[0].source.ctes[0].name,"b");
    }
    #[test]
    fn nested_with_depth_is_bounded(){
        let mut sql="SELECT 1 AS x".to_owned();
        for i in 0..17{sql=format!("WITH c{i} AS ({sql}) SELECT x FROM c{i}");}
        assert!(parse(&sql).is_err());
    }
    #[test]
    fn nested_with_catalog_scope_restores_outer_binding(){
        let mut db=crate::database::Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (9)").unwrap();
        let sql="WITH a AS MATERIALIZED (SELECT CAST(1 AS BIGINT) AS x), b AS NOT MATERIALIZED (WITH a AS (SELECT CAST(2 AS BIGINT) AS x) SELECT x FROM a) SELECT a.x AS ax,b.x AS bx FROM a CROSS JOIN b";
        let crate::database::ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![crate::database::Value::Integer(1),crate::database::Value::Integer(2)]]);
        let crate::database::ResultSet::Rows{rows,..}=db.execute("SELECT x FROM a").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![crate::database::Value::Integer(9)]]);
    }
}


#[cfg(test)]
mod values_query_port_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn values_bag_and_compound_precedence(){
        let mut db=Database::default();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"VALUES (2),(1),(2) ORDER BY 1"),vec![vec![i(1)],vec![i(2)],vec![i(2)]]);
        assert_eq!(rows(&mut db,"VALUES (1),(2),(3) EXCEPT VALUES (1),(3)"),vec![vec![i(2)]]);
        assert_eq!(rows(&mut db,"VALUES (1),(2) INTERSECT VALUES (2),(3)"),vec![vec![i(2)]]);
        assert!(db.execute("VALUES (1,2),(3)").is_err());
    }
    #[test]
    fn values_cte_and_recursive_seed(){
        let mut db=Database::default();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"WITH seed(x) AS (VALUES (1),(2)) SELECT x FROM seed ORDER BY x"),vec![vec![i(1)],vec![i(2)]]);
        assert_eq!(rows(&mut db,"WITH RECURSIVE t(x) AS (VALUES (CAST(1 AS BIGINT)),(CAST(2 AS BIGINT)) UNION SELECT CAST(x+2 AS BIGINT) FROM t WHERE x<3) SELECT x FROM t ORDER BY x"),
            [1,2,3,4].into_iter().map(|n|vec![i(n)]).collect::<Vec<_>>());
        assert_eq!(rows(&mut db,"SELECT d.x FROM (VALUES (1),(2)) AS d(x) ORDER BY d.x"),vec![vec![i(1)],vec![i(2)]]);
    }
    #[test]
    fn values_using_key_raw_frontier(){
        let mut db=Database::default();
        assert_eq!(rows(&mut db,"WITH RECURSIVE t(k,v) USING KEY(k) AS (VALUES (CAST(1 AS BIGINT),CAST(1 AS BIGINT)) UNION ALL SELECT k,CAST(v+1 AS BIGINT) FROM t WHERE v<4) SELECT k,v FROM t"),
            vec![vec![Value::Integer(1),Value::Integer(4)]]);
    }
}


#[cfg(test)]
mod table_query_port_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn table_shorthand_in_compounds_and_nested_queries(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(x BIGINT)").unwrap();
        db.execute("INSERT INTO a VALUES (3),(1),(2)").unwrap();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"TABLE a ORDER BY x LIMIT 2"),vec![vec![i(1)],vec![i(2)]]);
        assert_eq!(rows(&mut db,"TABLE a EXCEPT VALUES (CAST(2 AS BIGINT)) ORDER BY 1"),vec![vec![i(1)],vec![i(3)]]);
        assert_eq!(rows(&mut db,"SELECT d.x FROM (TABLE a) d ORDER BY d.x"),vec![vec![i(1)],vec![i(2)],vec![i(3)]]);
        db.execute("CREATE TABLE b AS TABLE a").unwrap();
        db.execute("INSERT INTO b TABLE a").unwrap();
        assert_eq!(rows(&mut db,"SELECT COUNT(*) FROM b"),vec![vec![Value::Count(6)]]);
    }
    #[test]
    fn table_shorthand_recursive_consumer(){
        let mut db=Database::default();
        let q="WITH RECURSIVE t(x) AS (VALUES (CAST(1 AS BIGINT)) UNION ALL SELECT CAST(x+1 AS BIGINT) FROM t WHERE x<3) TABLE t ORDER BY x";
        assert_eq!(rows(&mut db,q),[1,2,3].into_iter().map(|n|vec![Value::Integer(n)]).collect::<Vec<_>>());
    }
}


#[cfg(test)]
mod parenthesized_set_operand_port_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn parentheses_control_set_precedence_and_preserve_bags(){
        let mut db=Database::default();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"(VALUES (1),(2) UNION VALUES (3)) INTERSECT VALUES (2),(3) ORDER BY 1"),
            vec![vec![i(2)],vec![i(3)]]);
        assert!(rows(&mut db,"VALUES (1),(2) INTERSECT (VALUES (2),(3) EXCEPT VALUES (2))").is_empty());
        assert_eq!(rows(&mut db,"VALUES (2),(2) INTERSECT ALL (VALUES (2),(2),(2))"),vec![vec![i(2)],vec![i(2)]]);
    }
    #[test]
    fn local_sort_slice_and_nested_scope_do_not_escape_operand(){
        let mut db=Database::default();
        let i=Value::Integer;
        assert_eq!(rows(&mut db,"(VALUES (3),(1) ORDER BY 1 LIMIT 1) UNION ALL (VALUES (5),(2) ORDER BY 1 DESC LIMIT 1) ORDER BY 1"),
            vec![vec![i(1)],vec![i(5)]]);
        assert_eq!(rows(&mut db,"VALUES (0) UNION ALL (WITH t(x) AS (VALUES (4),(8)) SELECT x FROM t ORDER BY x LIMIT 1) ORDER BY 1"),
            vec![vec![i(0)],vec![i(4)]]);
        assert!(db.column_types("t").is_none());
        assert_eq!(rows(&mut db,"((VALUES (2),(1))) ORDER BY 1"),vec![vec![i(1)],vec![i(2)]]);
    }
    #[test]
    fn positional_headings_and_error_cleanup(){
        let mut db=Database::default();
        let ResultSet::Rows{columns,rows}=db.execute("(SELECT 1 AS x,2 AS x) UNION ALL SELECT 3 AS y,4 AS z ORDER BY 1").unwrap()else{panic!("rows");};
        assert_eq!(columns,vec!["x","x"]);
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2)],vec![Value::Integer(3),Value::Integer(4)]]);
        assert!(db.execute("VALUES (1) UNION ALL (WITH local(x) AS (VALUES (2)) SELECT absent FROM local)").is_err());
        assert!(db.column_types("local").is_none());
        assert!(db.execute("VALUES (1) UNION ALL (1+2)").is_err());
    }
}


#[cfg(test)]
mod values_independent_budget_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn large_literal_bag_does_not_consume_set_operator_budget(){
        let mut db=Database::default();
        let data=(0..128).map(|i|format!("({})",i%8)).collect::<Vec<_>>().join(",");
        let sql=format!("WITH v(x) AS (VALUES {data} UNION ALL VALUES (7)) SELECT x,COUNT(*) FROM v GROUP BY x ORDER BY x");
        let ResultSet::Rows{rows,..}=db.execute(&sql).unwrap()else{panic!("rows");};
        let expected=(0..8).map(|i|vec![Value::Integer(i),Value::Count(if i==7{17}else{16})]).collect::<Vec<_>>();
        assert_eq!(rows,expected);
    }
    #[test]
    fn scalar_and_explicit_set_guards_remain(){
        let mut db=Database::default();
        let data=vec!["(1)";1025].join(",");
        assert!(db.execute(&format!("VALUES {data}")).is_err());
        let sql=vec!["SELECT 1";34].join(" UNION ALL ");
        assert!(db.execute(&sql).is_err());
    }
}

#[cfg(test)]
mod position_compatibility_tests{
    use crate::database::{Database,ResultSet,Value};

    #[test]
    fn both_position_forms_reuse_instr_character_semantics(){
        let mut db=Database::default();
        db.execute("CREATE TABLE position_test (id BIGINT, s VARCHAR)").unwrap();
        db.execute("INSERT INTO position_test VALUES (1,'ä🦆x'),(2,'abc'),(3,NULL)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute(
            "SELECT position('x' IN s),position(s,'x'),instr(s,'x') FROM position_test ORDER BY id"
        ).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(3);3],vec![Value::Integer(0);3],vec![Value::Null;3]]);
    }

    #[test]
    fn position_literals_nested_calls_and_arity(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute(
            "SELECT position('x' IN concat('ab','x')),position('abc',''),position('z' IN 'abc')"
        ).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(3),Value::Integer(1),Value::Integer(0)]]);
        for sql in ["SELECT position('x')","SELECT position('x','y','z')","SELECT position('x' IN)"]{
            assert!(db.execute(sql).is_err());
        }
    }
}

#[cfg(test)]
mod standard_text_syntax_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        rows
    }
    #[test]
    fn substring_keyword_forms_share_native_execution(){
        let mut db=Database::default();
        assert_eq!(
            rows(&mut db,"SELECT substring('ä🦆xyz' FROM 2 FOR 2),substring('abcdef' FROM 4),substring('abcdef' FOR 3),substring('abc' FROM NULL)"),
            rows(&mut db,"SELECT substring('ä🦆xyz',2,2),substring('abcdef',4),substring('abcdef',1,3),substring('abc',NULL)")
        );
        assert!(db.execute("SELECT substring('abc' FROM 1 FOR)").is_err());
        assert!(db.execute("SELECT substring('abc',1,2,3)").is_err());
    }
    #[test]
    fn directional_trim_and_column_arguments(){
        let mut db=Database::default();
        db.execute("CREATE TABLE trim_test (s VARCHAR)").unwrap();
        db.execute("INSERT INTO trim_test VALUES ('xxabxx'),(NULL)").unwrap();
        assert_eq!(
            rows(&mut db,"SELECT trim(LEADING 'x' FROM s),trim(TRAILING 'x' FROM s),trim(BOTH 'x' FROM s),trim('x' FROM s) FROM trim_test"),
            rows(&mut db,"SELECT ltrim(s,'x'),rtrim(s,'x'),trim(s,'x'),trim(s,'x') FROM trim_test")
        );
        assert_eq!(
            rows(&mut db,"SELECT trim(LEADING FROM '  ab  '),trim(TRAILING FROM '  ab  '),trim(BOTH FROM '  ab  ')"),
            rows(&mut db,"SELECT ltrim('  ab  '),rtrim('  ab  '),trim('  ab  ')")
        );
        assert!(db.execute("SELECT trim(LEADING 'x' FROM)").is_err());
    }
}

#[cfg(test)]
mod scalar_text_predicate_compatibility_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        rows
    }
    #[test]
    fn scalar_text_predicates_accept_literals_and_expressions(){
        let mut db=Database::default();
        assert_eq!(rows(&mut db,"SELECT prefix('ä🦆x','ä'),suffix('ä🦆x','x'),contains(concat('ab','c'),'bc'),prefix('abc','z'),suffix('abc',NULL)"),
            vec![vec![Value::Boolean(true),Value::Boolean(true),Value::Boolean(true),Value::Boolean(false),Value::Null]]);
        assert_eq!(rows(&mut db,"SELECT prefix('abc','a') AND NOT suffix('abc','z')"),vec![vec![Value::Boolean(true)]]);
    }
    #[test]
    fn column_patterns_preserve_fast_path_and_aliases(){
        let mut db=Database::default();
        db.execute("CREATE TABLE prefix_test (id BIGINT, s VARCHAR, needle VARCHAR)").unwrap();
        db.execute("INSERT INTO prefix_test VALUES (1,'abc','ab'),(2,'xyz','ab'),(3,NULL,'ab')").unwrap();
        assert_eq!(rows(&mut db,"SELECT prefix(s,needle),starts_with(s,'a'),ends_with(s,'c') FROM prefix_test ORDER BY id"),
            vec![vec![Value::Boolean(true);3],vec![Value::Boolean(false);3],vec![Value::Null;3]]);
        assert_eq!(rows(&mut db,"SELECT id FROM prefix_test WHERE prefix(s,'a') AND suffix(s,'c')"),vec![vec![Value::Integer(1)]]);
    }
}

#[cfg(test)]
mod explicit_like_escape_compatibility_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn escape_functions_share_exact_pattern_execution(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute(
            "SELECT like_escape('a_b','a!_b','!'),ilike_escape('AbC','a%c','!'),not_like_escape('abc','a!_c','!'),not_ilike_escape('AbC','a%c','!'),like_escape('x',NULL,'!')"
        ).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Boolean(true),Value::Boolean(true),Value::Boolean(true),Value::Boolean(false),Value::Null]]);
        assert!(db.execute("SELECT like_escape('x','x')").is_err());
        assert!(db.execute("SELECT ilike_escape('x','x','!!')").is_err());
    }
}

#[cfg(test)]
mod path_function_compatibility_tests{
    use crate::database::{Database,ResultSet,Value};
    use std::sync::Arc;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        rows
    }
    fn t(s:&str)->Value{Value::Text(Arc::from(s))}
    #[test]
    fn documented_path_functions_and_overloads(){
        let mut db=Database::default();
        assert_eq!(rows(&mut db,"SELECT parse_dirname('path/to/file.csv','system'),parse_dirpath('path/to/file.csv','forward_slash'),parse_filename('path/to/file.csv'),parse_filename('path/to/file.csv',true,'forward_slash'),parse_filename('path/to/file.csv','forward_slash')"),
            vec![vec![t("path"),t("path/to"),t("file.csv"),t("file"),t("file.csv")]]);
        assert_eq!(rows(&mut db,"SELECT parse_path('path/to/file.csv')"),
            vec![vec![Value::TextList(vec![Some(Arc::from("path")),Some(Arc::from("to")),Some(Arc::from("file.csv"))].into())]]);
    }
    #[test]
    fn path_columns_and_nullable_options(){
        let mut db=Database::default();
        db.execute("CREATE TABLE paths (id BIGINT, p VARCHAR, trim_ext BOOLEAN)").unwrap();
        db.execute("INSERT INTO paths VALUES (1,'a/ä.txt',true),(2,'b/duck.csv',false),(3,NULL,true),(4,'x.txt',NULL)").unwrap();
        assert_eq!(rows(&mut db,"SELECT parse_filename(p,trim_ext) FROM paths ORDER BY id"),vec![vec![t("ä")],vec![t("duck.csv")],vec![Value::Null],vec![Value::Null]]);
        assert!(db.execute("SELECT parse_path('a/b','invalid')").is_err());
    }
}

#[cfg(test)]
mod named_arithmetic_compatibility_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};
        rows
    }
    #[test]
    fn arithmetic_names_lower_to_the_same_typed_operators(){
        let mut db=Database::default();
        assert_eq!(rows(&mut db,"SELECT add(2,3),subtract(2,3),multiply(2,3),add(2,multiply(3,4)),multiply(2,NULL)"),
            rows(&mut db,"SELECT 2+3,2-3,2*3,2+3*4,2*NULL"));
        db.execute("CREATE TABLE arithmetic_test(id BIGINT, a DECIMAL(12,2), b DECIMAL(12,2))").unwrap();
        db.execute("INSERT INTO arithmetic_test VALUES (1,1.25,2.50),(2,NULL,3.00)").unwrap();
        assert_eq!(rows(&mut db,"SELECT add(a,b),subtract(a,b),multiply(a,b) FROM arithmetic_test ORDER BY id"),
            rows(&mut db,"SELECT a+b,a-b,a*b FROM arithmetic_test ORDER BY id"));
        for sql in ["SELECT add(1)","SELECT subtract(1,2,3)","SELECT multiply()"]{
            assert!(db.execute(sql).is_err());
        }
    }
}

#[cfg(test)]
mod named_calendar_parts_sql_tests{
    use crate::database::{Database,ResultSet,Value};
    #[test]
    fn iso_week_and_clock_aliases(){
        let mut db=Database::default();
        let ResultSet::Rows{rows,..}=db.execute("SELECT year(DATE '2021-01-01'),isoyear(DATE '2021-01-01'),weekofyear(DATE '2021-01-01'),yearweek(DATE '2021-01-01'),dayofweek(DATE '2021-01-01'),weekday(DATE '2021-01-01'),isodow(DATE '2021-01-01'),dayofyear(DATE '2020-12-31'),month(DATE '2021-01-01'),quarter(DATE '2021-01-01'),dayofmonth(DATE '2021-01-01'),hour(TIME '12:34:56.123456'),minute(TIME '12:34:56.123456'),second(TIME '12:34:56.123456'),millisecond(TIME '12:34:56.123456'),microsecond(TIME '12:34:56.123456')").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![2021,2020,53,202053,5,5,5,366,1,1,1,12,34,56,56123,56123456].into_iter().map(Value::Integer).collect::<Vec<_>>()]);
        let ResultSet::Rows{rows,..}=db.execute("SELECT year(NULL::DATE),dayofweek(DATE 'infinity')").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Null;2]]);
        assert!(db.execute("SELECT year(DATE '2020-01-01',DATE '2021-01-01')").is_err());
    }
}


#[cfg(test)]
mod sql_comment_compatibility_tests{
    use super::{lex,Token};
    use crate::database::{Database,ResultSet,Value};

    #[test]
    fn line_comments_and_nested_block_comments_are_whitespace(){
        let plain=lex("SELECT 1 + 2;").unwrap();
        assert_eq!(lex("-- header\r\nSELECT/* outer /* nested */ tail */1 + -- inline\n2; -- eof").unwrap(),plain);
        assert_eq!(lex("SELECT -- comment\r1 + 2;").unwrap(),plain);
        assert!(lex("/* outer /* inner */").is_err());
        assert!(lex("SELECT 1 /*").is_err());
        assert!(lex("-- comment only").unwrap().is_empty());
    }

    #[test]
    fn comment_markers_in_literals_and_operators_are_preserved(){
        assert_eq!(lex("'-- /* */'").unwrap(),vec![Token::Text("-- /* */".into())]);
        assert_eq!(lex("8//2").unwrap(),vec![Token::Int(8),Token::IntSlash,Token::Int(2)]);
        assert_eq!(lex("8/2").unwrap(),vec![Token::Int(8),Token::Slash,Token::Int(2)]);
        assert_eq!(lex("1- -2").unwrap(),vec![Token::Int(1),Token::Minus,Token::Minus,Token::Int(2)]);
        assert_eq!(lex("foo/**/bar").unwrap(),vec![Token::Word("foo".into()),Token::Word("bar".into())]);
    }

    #[test]
    fn comments_work_in_ddl_dml_and_ctes_without_hiding_invalid_trailing_sql(){
        let mut db=Database::default();
        db.execute("/* setup */ CREATE TABLE comment_test (id BIGINT, v VARCHAR); -- tail").unwrap();
        db.execute("INSERT INTO comment_test VALUES (1,'/* literal */'), -- row\n(2,'-- literal')").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("WITH q AS (SELECT id FROM comment_test /* inner */ WHERE id=2) SELECT id FROM q; -- tail").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(2)]]);
        assert!(db.execute("SELECT id FROM comment_test; /* closed */ DELETE FROM comment_test").is_err());
        assert!(db.execute("DELETE FROM comment_test /* unclosed").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT id FROM comment_test ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1)],vec![Value::Integer(2)]]);
    }
}


#[cfg(test)]
mod quoted_identifier_compatibility_tests{
    use super::{lex,render_tokens,Token};
    use crate::database::{Database,ResultSet,Value};

    #[test]
    fn quoted_identifiers_do_not_become_keywords_or_literals(){
        let tokens=lex(r#"SELECT "NULL", "Select", 'select' FROM "T";"#).unwrap();
        assert_eq!(tokens[1],Token::QuotedIdent("null".into()));
        assert_eq!(tokens[3],Token::QuotedIdent("select".into()));
        assert_eq!(tokens[5],Token::Text("select".into()));
        assert_eq!(lex(&render_tokens(&tokens)).unwrap(),tokens);
        for bad in [r#""""#,"\"unclosed","\"a\0b\""]{
            assert!(lex(bad).is_err());
        }
    }

    #[test]
    fn quoted_catalog_names_case_fold_and_reserved_columns_bind(){
        let mut db=Database::default();
        db.execute(r#"CREATE TABLE "QuotedTable" ("NULL" BIGINT, "Select" BIGINT)"#).unwrap();
        db.execute(r#"INSERT INTO quotedtable ("null","select") VALUES (4,7)"#).unwrap();
        let ResultSet::Rows{rows,..}=db.execute(r#"SELECT "Q"."NULL", "Q"."Select" FROM "QUOTEDTABLE" "Q" WHERE "Q"."Select"=7"#).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(4),Value::Integer(7)]]);
        assert!(db.execute(r#"CREATE TABLE "quotedtable" (x BIGINT)"#).is_err());
    }

    #[test]
    fn quoted_subquery_identifiers_survive_canonical_capture(){
        let mut db=Database::default();
        db.execute(r#"CREATE TABLE "T" ("ID" BIGINT)"#).unwrap();
        db.execute("INSERT INTO t VALUES (8)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute(r#"SELECT "Q"."ID" FROM (SELECT "ID" FROM "T") "Q""#).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(8)]]);
    }
}


#[cfg(test)]
mod extended_identifier_compatibility_tests{
    use super::{lex,render_tokens};
    use crate::database::{Database,ResultSet,Value};

    #[test]
    fn escaped_quotes_unicode_spaces_and_keyword_names_round_trip(){
        let tokens=lex(r#"SELECT "A""B", "Größe", "9 x", "semi;colon" FROM "My Table""#).unwrap();
        assert_eq!(lex(&render_tokens(&tokens)).unwrap(),tokens);
        let mut db=Database::default();
        db.execute(r#"CREATE TABLE "My Table" ("A""B" BIGINT, "Größe" BIGINT, "9 x" BIGINT)"#).unwrap();
        db.execute(r#"INSERT INTO "my table" VALUES (1,2,3)"#).unwrap();
        let ResultSet::Rows{rows,..}=db.execute(r#"SELECT "A""B","größe","9 x" FROM "MY TABLE""#).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2),Value::Integer(3)]]);
    }

    #[test]
    fn quoted_names_survive_cte_and_ctas(){
        let mut db=Database::default();
        db.execute(r#"CREATE TABLE "source table" ("source value" BIGINT)"#).unwrap();
        db.execute(r#"INSERT INTO "source table" VALUES (9)"#).unwrap();
        db.execute(r#"CREATE TABLE "copy table" AS SELECT "source value" AS "new value" FROM "source table""#).unwrap();
        let ResultSet::Rows{rows,..}=db.execute(r#"WITH "cte name" ("cte column") AS (SELECT "new value" FROM "copy table") SELECT "cte column" FROM "cte name""#).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(9)]]);
        db.execute(r#"CREATE TABLE "recurring.hidden" (x BIGINT)"#).unwrap();
    }
}


#[cfg(test)]
mod identifier_namespace_tests{
    use super::{lex,render_tokens,Token,recurring_name};
    use crate::database::{Database,ResultSet,Value};

    #[test]
    fn unicode_unquoted_names_use_ascii_only_case_folding(){
        let tokens=lex("SELECT Größe, grÖße, 名称, x$1 FROM Daten").unwrap();
        assert_eq!(tokens[1],Token::Word("größe".into()));
        assert_eq!(tokens[3],Token::Word("grÖße".into()));
        assert_eq!(lex(&render_tokens(&tokens)).unwrap(),tokens);
        let mut db=Database::default();
        db.execute("CREATE TABLE Daten (Größe BIGINT, grÖße BIGINT, 名称 BIGINT, x$1 BIGINT)").unwrap();
        db.execute("INSERT INTO daten VALUES (1,2,3,4)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT größe,grÖße,名称,x$1 FROM DATEN").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(2),Value::Integer(3),Value::Integer(4)]]);
    }

    #[test]
    fn quoted_dot_names_do_not_collide_with_derived_scopes_or_recurring_names(){
        let mut db=Database::default();
        db.execute(r#"CREATE TABLE ".derived" (".scalar_unit" BIGINT, "a.b" BIGINT)"#).unwrap();
        db.execute(r#"INSERT INTO ".derived" VALUES (5,8)"#).unwrap();
        db.execute(r#"CREATE TABLE "recurring.q" (x BIGINT)"#).unwrap();
        db.execute(r#"INSERT INTO "recurring.q" VALUES (13)"#).unwrap();
        let ResultSet::Rows{rows,..}=db.execute(r#"SELECT d.".scalar_unit",d."a.b" FROM (SELECT * FROM ".derived") AS d"#).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(5),Value::Integer(8)]]);
        let ResultSet::Rows{rows,..}=db.execute(r#"SELECT x FROM "recurring.q""#).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(13)]]);
        assert!(db.execute("SELECT x FROM recurring.q").is_err());
        assert!(lex(&format!("\"{}\"",recurring_name("q"))).is_err());
    }
}


#[cfg(test)]
mod default_schema_mutation_tests{
    use crate::database::{Database,ResultSet,Value};

    #[test]
    fn qualified_mutations_share_the_default_catalog_and_preserve_quoted_dots(){
        let mut db=Database::default();
        db.execute("CREATE TABLE main.t (id BIGINT, v BIGINT)").unwrap();
        db.execute(r#"CREATE TABLE "main.t" (id BIGINT)"#).unwrap();
        db.execute("INSERT INTO main.t VALUES (1,2),(2,3)").unwrap();
        db.execute(r#"INSERT INTO "main.t" VALUES (99)"#).unwrap();
        db.execute("UPDATE main.t SET v=8 WHERE id=1").unwrap();
        db.execute("DELETE FROM main.t WHERE id=2").unwrap();
        db.execute("ALTER TABLE main.t ADD COLUMN z BIGINT DEFAULT 5").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,v,z FROM t").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(1),Value::Integer(8),Value::Integer(5)]]);
        assert!(db.execute("CREATE TABLE t(x BIGINT)").is_err());
        assert!(db.execute("CREATE TABLE other.t(x BIGINT)").is_err());
        assert!(db.execute("INSERT INTO db.main.t VALUES (1,2,3)").is_err());
        db.execute("TRUNCATE TABLE main.t").unwrap();
        db.execute("DROP TABLE main.t").unwrap();
        let ResultSet::Rows{rows,..}=db.execute(r#"SELECT id FROM "main.t""#).unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Integer(99)]]);
    }

    #[test]
    fn qualified_named_types_and_foreign_keys_bind_to_the_same_objects(){
        let mut db=Database::default();
        db.execute("CREATE TYPE main.mood AS ENUM('a','b')").unwrap();
        db.execute("CREATE TABLE main.parent(id BIGINT PRIMARY KEY)").unwrap();
        db.execute("CREATE TABLE main.child(id BIGINT REFERENCES main.parent(id), m main.mood)").unwrap();
        db.execute("INSERT INTO main.parent VALUES (1)").unwrap();
        db.execute("INSERT INTO main.child VALUES (1,'a')").unwrap();
        assert!(db.execute("INSERT INTO main.child VALUES (2,'b')").is_err());
        assert!(db.execute("DROP TABLE main.parent").is_err());
        db.execute("DROP TABLE main.child").unwrap();
        db.execute("DROP TABLE main.parent").unwrap();
        db.execute("DROP TYPE main.mood").unwrap();
    }
}


#[cfg(test)]
mod qualified_base_read_tests{
    use crate::database::{Database,ResultSet,Value};
    fn rows(db:&mut Database,q:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(q).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn qualified_reads_bypass_cte_shadowing_and_preserve_dotted_names(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7)").unwrap();
        db.execute(r#"CREATE TABLE "main.t"(id BIGINT)"#).unwrap();
        db.execute(r#"INSERT INTO "main.t" VALUES (19)"#).unwrap();
        assert_eq!(rows(&mut db,"TABLE main.t"),vec![vec![Value::Integer(7)]]);
        assert_eq!(rows(&mut db,"WITH t AS (SELECT CAST(3 AS BIGINT) AS id) SELECT a.id,b.id FROM t a CROSS JOIN main.t b"),
            vec![vec![Value::Integer(3),Value::Integer(7)]]);
        assert_eq!(rows(&mut db,r#"SELECT id FROM "main.t""#),vec![vec![Value::Integer(19)]]);
        assert!(db.execute("WITH missing AS (SELECT 1 AS id) SELECT id FROM main.missing").is_err());
        assert_eq!(rows(&mut db,"SELECT id FROM main.t"),vec![vec![Value::Integer(7)]]);
    }
    #[test]
    fn qualified_sources_survive_nested_queries_and_typed_mutations(){
        let mut db=Database::default();
        db.execute("CREATE TABLE t(id BIGINT)").unwrap();
        db.execute("INSERT INTO t VALUES (7)").unwrap();
        db.execute("CREATE TABLE main.copied AS WITH t AS (SELECT CAST(3 AS BIGINT) AS id) SELECT d.id FROM (SELECT id FROM main.t) d").unwrap();
        db.execute("INSERT INTO main.copied SELECT id FROM main.t").unwrap();
        assert_eq!(rows(&mut db,"SELECT id FROM main.copied ORDER BY id"),vec![vec![Value::Integer(7)];2]);
        assert!(db.execute("WITH t AS (SELECT 1 AS id) SELECT absent FROM main.t").is_err());
        db.execute("DROP TABLE t").unwrap();
        assert!(db.execute("SELECT id FROM main.t").is_err());
    }
}
