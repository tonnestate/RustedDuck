//! Snapshot-consistent client catalog reports. No data scans, SQL
//! interpolation or temporary catalog writes. Shared JDBC/ODBC layouts.
use super::*;
use crate::{database::Value,types::LogicalType};
use LogicalType::{Varchar as S,Integer as I,SmallInt as H};
use Value::Null;
use regex::Regex;

fn string(s:impl AsRef<str>)->Value{Value::Text(Arc::from(s.as_ref()))}
fn number(n:impl Into<i128>)->Value{Value::Integer(n.into())}
fn optional(n:Option<i32>)->Value{n.map_or(Null,number)}
fn pattern(p:Option<&str>)->Result<Option<Regex>,DatabaseError>{
    let Some(p)=p else{return Ok(None);};
    if p.len()>4096{return Err(error("catalog pattern byte limit"));}
    let mut re=String::from(r"\A");
    let mut chars=p.chars();
    while let Some(c)=chars.next(){
        match c{
            '%'=>re.push_str("(?s:.*)"),
            '_'=>re.push_str("(?s:.)"),
            '\\'=>{let c=chars.next().ok_or_else(||error("dangling catalog pattern escape"))?;
                re.push_str(&regex::escape(&c.to_string()));},
            c=>re.push_str(&regex::escape(&c.to_string())),
        }
    }
    re.push_str(r"\z");
    Regex::new(&re).map(Some).map_err(|e|error(format!("catalog pattern: {e}")))
}
fn matches(p:&Option<Regex>,s:&str)->bool{p.as_ref().map_or(true,|p|p.is_match(s))}
struct Shape{names:Vec<String>,types:Vec<LogicalType>,rows:Vec<Vec<Value>>,limit:usize,bytes:usize}
impl Shape{
    fn new(fields:&[(&str,LogicalType)],limit:usize)->Self{
        Self{names:fields.iter().map(|(n,_)|(*n).into()).collect(),types:fields.iter().map(|(_,t)|*t).collect(),rows:Vec::new(),limit,bytes:0}
    }
    fn push(&mut self,row:Vec<Value>)->Result<(),DatabaseError>{
        if row.len()!=self.names.len(){return Err(error("catalog row width mismatch"));}
        if self.rows.len()>=self.limit{return Err(error("catalog report row limit"));}
        let size=row.iter().map(|v|match v{Value::Text(s)=>s.len().saturating_add(32),_=>32}).fold(0usize,usize::saturating_add);
        self.bytes=self.bytes.checked_add(size).ok_or_else(||error("catalog report size overflow"))?;
        if self.bytes>64*1024*1024{return Err(error("catalog report byte limit"));}
        self.rows.push(row);Ok(())
    }
    fn finish(self)->(Vec<LogicalType>,ResultSet){(self.types,ResultSet::Rows{columns:self.names,rows:self.rows})}
}
const TABLES:&[(&str,LogicalType)]=&[("TABLE_CAT",S),("TABLE_SCHEM",S),("TABLE_NAME",S),("TABLE_TYPE",S),("REMARKS",S)];
const TABLES_MORE:&[(&str,LogicalType)]=&[("TYPE_CAT",S),("TYPE_SCHEM",S),("TYPE_NAME",S),("SELF_REFERENCING_COL_NAME",S),("REF_GENERATION",S)];
const COLUMNS:&[(&str,LogicalType)]=&[
    ("TABLE_CAT",S),("TABLE_SCHEM",S),("TABLE_NAME",S),("COLUMN_NAME",S),("DATA_TYPE",H),("TYPE_NAME",S),
    ("COLUMN_SIZE",I),("BUFFER_LENGTH",I),("DECIMAL_DIGITS",H),("NUM_PREC_RADIX",H),("NULLABLE",H),
    ("REMARKS",S),("COLUMN_DEF",S),("SQL_DATA_TYPE",H),("SQL_DATETIME_SUB",H),("CHAR_OCTET_LENGTH",I),
    ("ORDINAL_POSITION",I),("IS_NULLABLE",S)];
const COLUMNS_MORE:&[(&str,LogicalType)]=&[("SCOPE_CATALOG",S),("SCOPE_SCHEMA",S),("SCOPE_TABLE",S),
    ("SOURCE_DATA_TYPE",H),("IS_AUTOINCREMENT",S),("IS_GENERATEDCOLUMN",S)];
struct Domain{name:String,code:i32,size:Option<i32>,scale:Option<i32>,radix:Option<i32>,datetime:Option<i32>}
fn domain(t:LogicalType,odbc:bool)->Domain{
    use LogicalType::*;
    let (name,code,size,scale,radix,datetime)=match t{
        BigInt=>("BIGINT",-5,Some(19),Some(0),Some(10),None),
        TinyInt=>("TINYINT",-6,Some(3),Some(0),Some(10),None),
        SmallInt=>("SMALLINT",5,Some(5),Some(0),Some(10),None),
        Integer=>("INTEGER",4,Some(10),Some(0),Some(10),None),
        UTinyInt=>("UTINYINT",5,Some(3),Some(0),Some(10),None),
        USmallInt=>("USMALLINT",4,Some(5),Some(0),Some(10),None),
        UInteger=>("UINTEGER",-5,Some(10),Some(0),Some(10),None),
        UBigInt=>("UBIGINT",3,Some(20),Some(0),Some(10),None),
        HugeInt=>("HUGEINT",3,Some(39),Some(0),Some(10),None),
        UHugeInt=>("UHUGEINT",3,Some(39),Some(0),Some(10),None),
        Boolean=>("BOOLEAN",if odbc{-7}else{16},Some(1),None,None,None),
        Varchar=>("VARCHAR",12,None,None,None,None),
        Float=>("FLOAT",7,Some(24),None,Some(2),None),
        Double=>("DOUBLE",8,Some(53),None,Some(2),None),
        Decimal(d)=>("DECIMAL",3,Some(d.width() as i32),Some(d.scale() as i32),Some(10),None),
        Date=>("DATE",91,Some(10),Some(0),None,Some(1)),
        Time=>("TIME",92,Some(15),Some(6),None,Some(2)),
        Timestamp=>("TIMESTAMP",93,Some(26),Some(6),None,Some(3)),
        TimestampS=>("TIMESTAMP_S",93,Some(19),Some(0),None,Some(3)),
        TimestampMs=>("TIMESTAMP_MS",93,Some(23),Some(3),None,Some(3)),
        TimestampNs=>("TIMESTAMP_NS",93,Some(29),Some(9),None,Some(3)),
        TimestampTz=>("TIMESTAMPTZ",if odbc{12}else{2014},Some(32),Some(6),None,None),
        TimeTz=>("TIMETZ",if odbc{12}else{2013},Some(24),Some(6),None,None),
        Uuid=>("UUID",if odbc{12}else{1111},Some(36),None,None,None),
        Blob=>("BLOB",if odbc{-4}else{2004},None,None,None,None),
        Interval=>("INTERVAL",if odbc{12}else{1111},None,None,None,None),
        BitString=>("BITSTRING",if odbc{12}else{1111},None,None,None,None),
        Map(..)=>("MAP",if odbc{12}else{1111},None,None,None,None),
        Nested(_)=>("NESTED",if odbc{12}else{1111},None,None,None,None),
        BigIntList|BigIntArray(_)=>("BIGINT",if odbc{12}else{2003},None,None,None,None),
        UBigIntList|UBigIntArray(_)=>("UBIGINT",if odbc{12}else{2003},None,None,None,None),
        TextList|TextArray(_)=>("VARCHAR",if odbc{12}else{2003},None,None,None,None),
        BoolList|BoolArray(_)=>("BOOLEAN",if odbc{12}else{2003},None,None,None,None),
        FloatList|FloatArray(_)=>("FLOAT",if odbc{12}else{2003},None,None,None,None),
        DoubleList|DoubleArray(_)=>("DOUBLE",if odbc{12}else{2003},None,None,None,None),
        DecimalList(_)|DecimalArray(..)=>("DECIMAL",if odbc{12}else{2003},None,None,None,None),
    };
    let mut name=name.to_owned();
    match t{
        Decimal(d)|DecimalList(d)|DecimalArray(d,_)=>name.push_str(&format!("({},{})",d.width(),d.scale())),_=>{}
    }
    match t{
        BigIntList|UBigIntList|TextList|BoolList|FloatList|DoubleList|DecimalList(_)=>name.push_str("[]"),
        BigIntArray(n)|UBigIntArray(n)|TextArray(n)|BoolArray(n)|FloatArray(n)|DoubleArray(n)|DecimalArray(_,n)=>name.push_str(&format!("[{n}]")),
        Nested(_)|Map(..)=>if let Ok(s)=crate::nested::catalog_sql_type(t){name=s;},
        _=>{},
    }
    Domain{name,code,size,scale,radix,datetime}
}
impl SqlConnection{
    /// Report IDs: 0 JDBC schemas, 1 JDBC tables, 2 JDBC columns,
    /// 3 ODBC tables, 4 ODBC columns, 5 ODBC schema enumeration,
    /// 6 JDBC table types, 7 JDBC catalogs, 8 JDBC primary keys,
    /// 9 ODBC table types, 10 ODBC catalog enumeration, 11 ODBC PK.
    /// No named catalog exists in the current engine; TABLE_CAT is NULL.
    /// Patterns are SQL metadata wildcards (% and _, backslash escape).
    pub fn catalog_report(&self,kind:u32,filters:[Option<&str>;4],include_tables:bool)
        ->Result<(Vec<LogicalType>,ResultSet),DatabaseError>{
        let [cat,sch,tab,col]=filters;
        let catalog=pattern(cat)?;let schema=pattern(sch)?;let table=pattern(tab)?;let column=pattern(col)?;
        let run=|db:&Database|->Result<(Vec<LogicalType>,ResultSet),DatabaseError>{
            let mut fields=match kind{
                0=>vec![("TABLE_SCHEM",S),("TABLE_CATALOG",S)],
                1=>TABLES.iter().chain(TABLES_MORE).copied().collect(),
                2=>COLUMNS.iter().chain(COLUMNS_MORE).copied().collect(),
                3|5|9|10=>TABLES.to_vec(),
                4=>COLUMNS.to_vec(),
                6=>vec![("TABLE_TYPE",S)],
                7=>vec![("TABLE_CAT",S)],
                8|11=>vec![("TABLE_CAT",S),("TABLE_SCHEM",S),("TABLE_NAME",S),("COLUMN_NAME",S),("KEY_SEQ",H),("PK_NAME",S)],
                _=>return Err(error("unknown catalog report")),
            };
            // JDBC specifies INTEGER rather than SMALLINT for these
            // getColumns fields; ODBC specifies SMALLINT.
            if kind==2{for i in [4usize,8,9,10,13,14]{fields[i].1=I;}}
            let mut out=Shape::new(&fields,db.limits.max_result_rows);
            if matches!(kind,7|10){return Ok(out.finish());}
            if kind==6{out.push(vec![string("TABLE")])?;return Ok(out.finish());}
            if kind==9{out.push(vec![Null,Null,Null,string("TABLE"),Null])?;return Ok(out.finish());}
            if !matches(&catalog,""){return Ok(out.finish());}
            if matches!(kind,0|5){
                let mut schemas=db.schema_names().collect::<Vec<_>>();schemas.sort_unstable();
                for s in schemas{if matches(&schema,s){
                    if kind==0{out.push(vec![string(s),Null])?;}
                    else{out.push(vec![Null,string(s),Null,Null,Null])?;}
                }}
                return Ok(out.finish());
            }
            if !include_tables{return Ok(out.finish());}
            let mut entries=db.catalog.iter().filter_map(|(k,e)|sql::object_parts(k).map(|(s,t)|(s,t,e,false))).collect::<Vec<_>>();
            #[cfg(feature="arrow")]
            for (k,e) in &self.registered_arrow{
                if !db.catalog.contains_key(k){if let Some((s,t))=sql::object_parts(k){entries.push((s,t,e,true));}}
            }
            entries.sort_by(|a,b|(a.0,a.1).cmp(&(b.0,b.1)));
            for (s,t,e,registered) in entries{
                if !matches(&schema,s)||!matches(&table,t){continue;}
                let prefix=||vec![Null,string(s),string(t)];
                match kind{
                    1|3=>{
                        let mut row=prefix();row.extend([string("TABLE"),Null]);
                        if kind==1{row.extend(vec![Null;5]);}out.push(row)?;
                    }
                    2|4=>for (i,(name,&ty)) in e.names.iter().zip(&e.types).enumerate(){
                        if !matches(&column,name){continue;}
                        let d=domain(ty,kind==4);
                        let nullable=if registered{2}else{i32::from(!e.not_null[i])};
                        let mut row=prefix();row.extend([
                            string(name),number(d.code),string(d.name),optional(d.size),Null,
                            optional(d.scale),optional(d.radix),number(nullable),Null,Null,
                            number(if kind==4&&d.datetime.is_some(){9}else{d.code}),optional(d.datetime),Null,
                            number((i+1) as i32),string(match nullable{0=>"NO",1=>"YES",_=>""}),
                        ]);
                        if kind==2{row.extend([Null,Null,Null,Null,string("NO"),string("NO")]);}
                        out.push(row)?;
                    },
                    8|11=>for key in e.keys.iter().filter(|k|k.primary){
                        for (i,&c) in key.columns.iter().enumerate(){
                            let mut row=prefix();row.extend([string(&e.names[c]),number((i+1) as i32),Null]);out.push(row)?;
                        }
                    },
                    _=>unreachable!(),
                }
            }
            if matches!(kind,8|11){
                // JDBC/ODBC primary keys are ordered by column name,
                // retaining their true 1-based position in the key.
                out.rows.sort_by(|a,b|{let text=|v:&Value|if let Value::Text(s)=v{s.to_string()}else{String::new()};
                    (text(&a[1]),text(&a[2]),text(&a[3])).cmp(&(text(&b[1]),text(&b[2]),text(&b[3])))});
            }
            Ok(out.finish())
        };
        if let Some(tx)=&self.active{
            if tx.failed{return Err(error("transaction aborted; ROLLBACK required"));}
            run(&tx.view)
        }else{let state=self.shared.lock()?;run(state.backend.committed()?)}
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    fn rows(c:&SqlConnection,kind:u32,f:[Option<&str>;4])->Vec<Vec<Value>>{
        let (_,ResultSet::Rows{rows,..})=c.catalog_report(kind,f,true).unwrap()else{panic!("rows");};rows
    }
    #[test]fn snapshot_metadata_and_nullability(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(id BIGINT PRIMARY KEY,d DECIMAL(20,4),s VARCHAR NOT NULL)").unwrap();
        a.begin().unwrap();b.execute("CREATE TABLE other(x BIGINT)").unwrap();
        assert_eq!(rows(&a,1,[None;4]).len(),1);assert_eq!(rows(&b,1,[None;4]).len(),2);
        let c=rows(&a,2,[None,None,Some("t"),None]);assert_eq!(c.len(),3);
        assert_eq!(c[0][10],number(0));assert_eq!(c[1][6],number(20));assert_eq!(c[1][8],number(4));assert_eq!(c[2][10],number(0));
        assert_eq!(rows(&a,8,[None,None,Some("t"),None])[0][3],string("id"));a.rollback().unwrap();
    }
    #[test]fn patterns_and_empty_shapes(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE a_b(x BIGINT); CREATE TABLE axb(x BIGINT)").unwrap();
        assert_eq!(rows(&c,3,[None,None,Some("a_b"),None]).len(),2);
        assert_eq!(rows(&c,3,[None,None,Some(r"a\_b"),None]).len(),1);
        let (types,ResultSet::Rows{columns,rows})=c.catalog_report(4,[None,None,Some("missing"),None],true).unwrap()else{panic!("rows");};
        assert_eq!(types.len(),18);assert_eq!(columns.len(),18);assert!(rows.is_empty());
    }
}
