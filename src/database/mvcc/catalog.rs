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
const FOREIGN:&[(&str,LogicalType)]=&[
    ("PKTABLE_CAT",S),("PKTABLE_SCHEM",S),("PKTABLE_NAME",S),("PKCOLUMN_NAME",S),
    ("FKTABLE_CAT",S),("FKTABLE_SCHEM",S),("FKTABLE_NAME",S),("FKCOLUMN_NAME",S),
    ("KEY_SEQ",H),("UPDATE_RULE",H),("DELETE_RULE",H),("FK_NAME",S),("PK_NAME",S),("DEFERRABILITY",H)];
const INDEX:&[(&str,LogicalType)]=&[
    ("TABLE_CAT",S),("TABLE_SCHEM",S),("TABLE_NAME",S),("NON_UNIQUE",H),
    ("INDEX_QUALIFIER",S),("INDEX_NAME",S),("TYPE",H),("ORDINAL_POSITION",H),
    ("COLUMN_NAME",S),("ASC_OR_DESC",S),("CARDINALITY",I),("PAGES",I),("FILTER_CONDITION",S)];
fn field_text(v:&Value)->&str{if let Value::Text(s)=v{s.as_ref()}else{""}}
fn field_number(v:&Value)->i128{if let Value::Integer(n)=v{*n}else{0}}
fn foreign_rows(db:&Database,out:&mut Shape,kind:u32,
    parent_schema:&Option<Regex>,parent_table:&Option<Regex>,
    child_schema:&Option<Regex>,child_table:&Option<Regex>)->Result<(),DatabaseError>{
    for (key,child) in &db.catalog{
        let Some((cs,ct))=sql::object_parts(key)else{continue;};
        if !matches(child_schema,cs)||!matches(child_table,ct){continue;}
        for fk in &child.foreign{
            let Some((ps,pt))=sql::object_parts(&fk.parent)else{return Err(error("invalid foreign parent catalog name"));};
            if !matches(parent_schema,ps)||!matches(parent_table,pt){continue;}
            if fk.columns.len()!=fk.referenced.len(){return Err(error("invalid foreign key width"));}
            // The native constraint implementation is immediate and
            // rejects changes that violate referenced tuples. No
            // cascade, deferrability or named FK/PK is invented.
            for (i,(left,right)) in fk.columns.iter().zip(&fk.referenced).enumerate(){
                out.push(vec![Null,string(ps),string(pt),string(right),
                    Null,string(cs),string(ct),string(left),number((i+1) as i32),
                    number(3),number(3),Null,Null,number(7)])?;
            }
        }
    }
    out.rows.sort_by(|a,b|{
        let (s,t)=if kind==12{(1,2)}else{(5,6)};
        (field_text(&a[s]),field_text(&a[t]),field_number(&a[8]),field_text(&a[1]),field_text(&a[2]),field_text(&a[3]),field_text(&a[7]))
            .cmp(&(field_text(&b[s]),field_text(&b[t]),field_number(&b[8]),field_text(&b[1]),field_text(&b[2]),field_text(&b[3]),field_text(&b[7])))
    });
    Ok(())
}
fn index_rows(out:&mut Shape,s:&str,t:&str,e:&Entry,kind:u32)->Result<(),DatabaseError>{
    let jdbc=matches!(kind,15|17);
    let unique_only=matches!(kind,17|18);
    for key in &e.keys{
        let Some(name)=&key.index_name else{continue;};
        if unique_only&&!key.unique{continue;}
        // Expression indexes store a list of referenced columns and a
        // separate expression list. Those are not positional key fields.
        let width=key.expressions.as_ref().map_or(key.columns.len(),Vec::len);
        for i in 0..width{
            let column=if key.expressions.is_some(){Null}else{
                string(e.names.get(key.columns[i]).ok_or_else(||error("invalid index column"))?)
            };
            let non_unique=if jdbc{Value::Boolean(!key.unique)}else{number(i32::from(!key.unique))};
            out.push(vec![Null,string(s),string(t),non_unique,Null,string(name),number(3),
                number((i+1) as i32),column,Null,Null,Null,Null])?;
        }
    }
    Ok(())
}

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
// JDBC and ODBC type-info shapes differ in names, integral widths
// and Boolean flags. Only constructible built-in scalar domains are
// listed. Arbitrary user-defined and composite types are not enumerated.
fn type_fields(odbc:bool)->Vec<(&'static str,LogicalType)>{
    let flag=if odbc{H}else{LogicalType::Boolean};
    let mut fields=vec![("TYPE_NAME",S),("DATA_TYPE",if odbc{H}else{I}),
        (if odbc{"COLUMN_SIZE"}else{"PRECISION"},I),("LITERAL_PREFIX",S),("LITERAL_SUFFIX",S),("CREATE_PARAMS",S),
        ("NULLABLE",H),("CASE_SENSITIVE",flag),("SEARCHABLE",H),("UNSIGNED_ATTRIBUTE",flag),
        ("FIXED_PREC_SCALE",flag),(if odbc{"AUTO_UNIQUE_VALUE"}else{"AUTO_INCREMENT"},flag),
        ("LOCAL_TYPE_NAME",S),("MINIMUM_SCALE",H),("MAXIMUM_SCALE",H),
        ("SQL_DATA_TYPE",if odbc{H}else{I}),("SQL_DATETIME_SUB",if odbc{H}else{I}),("NUM_PREC_RADIX",I)];
    if odbc{fields.push(("INTERVAL_PRECISION",H));}fields
}
fn type_rows(out:&mut Shape,odbc:bool,filter:Option<&str>)->Result<(),DatabaseError>{
    use LogicalType::*;
    let requested=match filter{
        Some(s)=>s.parse::<i16>().map_err(|_|error("invalid type-info code"))? as i32,
        None=>0,
    };
    let decimal=Decimal(crate::numeric::DecimalType::new(38,38).map_err(|_|error("invalid DECIMAL domain"))?);
    let flag=|b:bool|if odbc{number(i32::from(b))}else{Value::Boolean(b)};
    for ty in [TinyInt,SmallInt,Integer,BigInt,HugeInt,UTinyInt,USmallInt,UInteger,UBigInt,UHugeInt,
        Boolean,Varchar,Float,Double,decimal,Date,Time,Timestamp,TimestampS,TimestampMs,TimestampNs,
        TimestampTz,TimeTz,Uuid,Blob,BitString,Interval]{
        let d=domain(ty,odbc);
        if requested!=0&&requested!=d.code{continue;}
        let is_decimal=matches!(ty,Decimal(_));
        let numeric=d.radix.is_some();
        let unsigned=matches!(ty,UTinyInt|USmallInt|UInteger|UBigInt|UHugeInt);
        let literal=match ty{
            Varchar=>Some("'"),Date=>Some("DATE '"),Time=>Some("TIME '"),Timestamp=>Some("TIMESTAMP '"),
            _=>None,
        };
        let (min,max)=if is_decimal{(Some(0),Some(38))}else{(d.scale,d.scale)};
        let name=if is_decimal{"DECIMAL".to_owned()}else{d.name};
        // Conservative searchability: native numeric/text/date
        // predicates are supported, but not every complex operation
        // or every parameter conversion is implemented.
        let searchable=if ty==Varchar{3}else if numeric||matches!(ty,Boolean|Date|Time|Timestamp|TimestampS|TimestampMs|TimestampNs){2}else{0};
        let mut row=vec![string(name),number(d.code),optional(d.size),
            literal.map_or(Null,string),literal.map_or(Null,|_|string("'")),
            if is_decimal{string("precision,scale")}else{Null},
            number(1),flag(ty==Varchar),number(searchable),
            if numeric||!odbc{flag(unsigned)}else{Null},
            flag(false),if numeric||!odbc{flag(false)}else{Null},Null,
            optional(min),optional(max),
            if odbc{number(if d.datetime.is_some(){9}else{d.code})}else{Null},
            if odbc{optional(d.datetime)}else{Null},optional(d.radix)];
        if odbc{row.push(Null);}out.push(row)?;
    }
    out.rows.sort_by(|a,b|(field_number(&a[1]),field_text(&a[0])).cmp(&(field_number(&b[1]),field_text(&b[0]))));
    Ok(())
}
impl SqlConnection{
    /// Report IDs: 0 JDBC schemas, 1 JDBC tables, 2 JDBC columns,
    /// 3 ODBC tables, 4 ODBC columns, 5 ODBC schema enumeration,
    /// 6 JDBC table types, 7 JDBC catalogs, 8 JDBC primary keys,
    /// 9 ODBC table types, 10 ODBC catalog enumeration, 11 ODBC PK.
    /// 12 imported FK, 13 exported FK, 14 cross-reference FK;
    /// 15 JDBC indexes, 16 ODBC indexes, 17/18 unique-only indexes.
    /// 19 JDBC type info; 20 ODBC type info (fourth filter: SQL type code).
    /// FK filters are parent schema/table, child schema/table; the
    /// include flag is false for an incompatible catalog name.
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
                12..=14=>FOREIGN.to_vec(),
                15..=18=>INDEX.to_vec(),
                19|20=>type_fields(kind==20),
                _=>return Err(error("unknown catalog report")),
            };
            // JDBC specifies INTEGER rather than SMALLINT for these
            // getColumns fields; ODBC specifies SMALLINT.
            if kind==2{for i in [4usize,8,9,10,13,14]{fields[i].1=I;}}
            if matches!(kind,15|17){fields[3].1=LogicalType::Boolean;fields[10].1=LogicalType::BigInt;fields[11].1=LogicalType::BigInt;}
            let mut out=Shape::new(&fields,db.limits.max_result_rows);
            if matches!(kind,19|20){type_rows(&mut out,kind==20,col)?;return Ok(out.finish());}
            if matches!(kind,12..=14){
                if include_tables{foreign_rows(db,&mut out,kind,&catalog,&schema,&table,&column)?;}
                return Ok(out.finish());
            }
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
            // Registered sources may hold only a declared schema rather
            // than a materialized Entry. Catalog reports must not open them.
            enum Relation<'a>{
                Stored(&'a Entry),
                #[cfg(feature="arrow")]
                Registered(&'a RegisteredArrow),
            }
            impl<'a> Relation<'a>{
                fn stored(&self)->Option<&'a Entry>{
                    match self{
                        Self::Stored(e)=>Some(*e),
                        #[cfg(feature="arrow")]
                        Self::Registered(_)=>None,
                    }
                }
                fn columns(&self)->Result<Vec<(String,LogicalType,i32)>,DatabaseError>{
                    match self{
                        Self::Stored(e)=>Ok(e.names.iter().zip(&e.types).enumerate()
                            .map(|(i,(n,&t))|(n.clone(),t,i32::from(!e.not_null[i]))).collect()),
                        #[cfg(feature="arrow")]
                        Self::Registered(RegisteredArrow::Ready(e))=>Ok(e.names.iter().zip(&e.types)
                            .map(|(n,&t)|(n.clone(),t,2)).collect()),
                        #[cfg(feature="arrow")]
                        Self::Registered(RegisteredArrow::Deferred(_,schema)|RegisteredArrow::Source{schema,..})=>
                            Ok(super::super::arrow::registration_columns(schema.as_ref())?.into_iter()
                                .map(|(n,t)|(n,t,2)).collect()),
                        #[cfg(feature="arrow")]
                        Self::Registered(RegisteredArrow::Failed(message))=>
                            Err(error(format!("deferred Arrow registration failed: {message}"))),
                    }
                }
            }
            let mut entries=db.catalog.iter().filter_map(|(k,e)|sql::object_parts(k).map(|(s,t)|(s,t,Relation::Stored(e)))).collect::<Vec<_>>();
            #[cfg(feature="arrow")]
            for (k,e) in &self.registered_arrow{
                if !db.catalog.contains_key(k){if let Some((s,t))=sql::object_parts(k){entries.push((s,t,Relation::Registered(e)));}}
            }
            entries.sort_by(|a,b|(a.0,a.1).cmp(&(b.0,b.1)));
            for (s,t,e) in entries{
                if !matches(&schema,s)||!matches(&table,t){continue;}
                let prefix=||vec![Null,string(s),string(t)];
                match kind{
                    1|3=>{
                        let mut row=prefix();row.extend([string("TABLE"),Null]);
                        if kind==1{row.extend(vec![Null;5]);}out.push(row)?;
                    }
                    2|4=>for (i,(name,ty,nullable)) in e.columns()?.into_iter().enumerate(){
                        if !matches(&column,&name){continue;}
                        let d=domain(ty,kind==4);
                        let mut row=prefix();row.extend([
                            string(name),number(d.code),string(d.name),optional(d.size),Null,
                            optional(d.scale),optional(d.radix),number(nullable),Null,Null,
                            if kind==4{number(if d.datetime.is_some(){9}else{d.code})}else{Null},
                            if kind==4{optional(d.datetime)}else{Null},Null,
                            number((i+1) as i32),string(match nullable{0=>"NO",1=>"YES",_=>""}),
                        ]);
                        if kind==2{row.extend([Null,Null,Null,Null,string("NO"),string("NO")]);}
                        out.push(row)?;
                    },
                    8|11=>if let Some(e)=e.stored(){for key in e.keys.iter().filter(|k|k.primary){
                        for (i,&c) in key.columns.iter().enumerate(){
                            let mut row=prefix();row.extend([string(&e.names[c]),number((i+1) as i32),Null]);out.push(row)?;
                        }
                    }},
                    15..=18=>if let Some(e)=e.stored(){index_rows(&mut out,s,t,e,kind)?;},
                    _=>unreachable!(),
                }
            }
            if matches!(kind,15..=18){
                let non_unique=|v:&Value|match v{Value::Boolean(b)=>i128::from(*b),_=>field_number(v)};
                out.rows.sort_by(|a,b|(non_unique(&a[3]),field_text(&a[1]),field_text(&a[2]),field_text(&a[5]),field_number(&a[7]))
                    .cmp(&(non_unique(&b[3]),field_text(&b[1]),field_text(&b[2]),field_text(&b[5]),field_number(&b[7]))));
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
    #[cfg(feature="arrow")]
    #[test]fn deferred_arrow_metadata_does_not_consume_reader(){
        use arrow_array::{RecordBatch,RecordBatchIterator};
        use arrow_schema::{DataType,Field,Schema,ArrowError};
        use std::sync::atomic::{AtomicUsize,Ordering};
        let db=MvccDatabase::default();let mut c=db.connect();
        let calls=Arc::new(AtomicUsize::new(0));let observed=calls.clone();
        let schema=Arc::new(Schema::new(vec![Field::new("ID",DataType::Int64,false),Field::new("name",DataType::Utf8,true)]));
        let iter=std::iter::from_fn(move||{observed.fetch_add(1,Ordering::SeqCst);None::<Result<RecordBatch,ArrowError>>});
        c.register_arrow_lazy("source",RecordBatchIterator::new(iter,schema)).unwrap();
        assert_eq!(rows(&c,1,[None,None,Some("source"),None]).len(),1);
        let columns=rows(&c,2,[None,None,Some("source"),None]);
        assert_eq!(columns.len(),2);assert_eq!(columns[0][3],string("id"));assert_eq!(columns[1][3],string("name"));
        assert_eq!(columns[0][10],number(2));
        assert!(rows(&c,8,[None,None,Some("source"),None]).is_empty());
        assert_eq!(calls.load(Ordering::SeqCst),0);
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

#[cfg(test)]
mod key_metadata_tests{
    use super::*;
    fn report(c:&SqlConnection,k:u32,f:[Option<&str>;4])->Vec<Vec<Value>>{
        let (_,ResultSet::Rows{rows,..})=c.catalog_report(k,f,true).unwrap()else{panic!("rows");};rows
    }
    #[test]fn composite_foreign_keys_and_exact_parent_child_filters(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE p(a BIGINT,b BIGINT,PRIMARY KEY(a,b)); CREATE TABLE child(x BIGINT,y BIGINT,FOREIGN KEY(x,y) REFERENCES p(a,b))").unwrap();
        let rows=report(&c,12,[None,None,Some("main"),Some("child")]);
        assert_eq!(rows.len(),2);
        assert_eq!(rows[0][3],string("a"));assert_eq!(rows[0][7],string("x"));
        assert_eq!(rows[1][8],number(2));assert_eq!(rows[1][9],number(3));assert_eq!(rows[1][13],number(7));
        assert_eq!(rows,report(&c,13,[Some("main"),Some("p"),None,None]));
        assert!(report(&c,14,[Some("main"),Some("missing"),Some("main"),Some("child")]).is_empty());
    }
    #[test]fn index_metadata_uses_real_names_and_key_order(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(a BIGINT,b BIGINT); CREATE UNIQUE INDEX uq ON t(b,a); CREATE INDEX ix ON t(a)").unwrap();
        let rows=report(&c,15,[None,None,Some("t"),None]);
        assert_eq!(rows.len(),3);
        assert_eq!(rows[0][3],Value::Boolean(false));assert_eq!(rows[0][5],string("uq"));
        assert_eq!(rows[0][8],string("b"));assert_eq!(rows[1][8],string("a"));
        assert_eq!(rows[2][3],Value::Boolean(true));assert_eq!(rows[2][10],Null);
        assert_eq!(report(&c,18,[None,None,Some("t"),None]).len(),2);
    }
    #[test]fn index_metadata_obeys_snapshot(){
        let db=MvccDatabase::default();let mut a=db.connect();let mut b=db.connect();
        a.execute("CREATE TABLE t(a BIGINT)").unwrap();
        a.begin().unwrap();b.execute("CREATE INDEX ix ON t(a)").unwrap();
        assert!(report(&a,16,[None,None,Some("t"),None]).is_empty());
        assert_eq!(report(&b,16,[None,None,Some("t"),None]).len(),1);a.rollback().unwrap();
    }
}

#[cfg(test)]
mod type_info_tests{
    use super::*;
    #[test]fn type_info_has_standard_shapes_and_exact_decimal_limit(){
        let db=MvccDatabase::default();let c=db.connect();
        let (types,ResultSet::Rows{columns,rows})=c.catalog_report(20,[None,None,None,Some("3")],true).unwrap()else{panic!("rows");};
        assert_eq!(types.len(),19);assert_eq!(columns[2],"COLUMN_SIZE");
        let d=rows.iter().find(|r|r[0]==string("DECIMAL")).unwrap();
        assert_eq!(d[2],number(38));assert_eq!(d[5],string("precision,scale"));assert_eq!(d[13],number(0));assert_eq!(d[14],number(38));
        let (types,ResultSet::Rows{columns,rows})=c.catalog_report(19,[None;4],true).unwrap()else{panic!("rows");};
        assert_eq!(types.len(),18);assert_eq!(columns[2],"PRECISION");
        assert!(rows.iter().any(|r|r[0]==string("BOOLEAN")&&r[1]==number(16)));
        let (_,ResultSet::Rows{rows,..})=c.catalog_report(20,[None,None,None,Some("2005")],true).unwrap()else{panic!("rows");};
        assert!(rows.is_empty());
    }
}
