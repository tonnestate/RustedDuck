//! Minimal line-oriented SQL shell; one complete statement per line.
use rustedduck::database::{Database,DurableDatabase,Limits,ResultSet,Value};
use std::path::PathBuf;
use std::io::{self,BufRead,Write};

fn main()->io::Result<()>{
    let mut args=std::env::args_os().skip(1);
    let path=args.next().map(PathBuf::from);
    if args.next().is_some(){return Err(io::Error::new(io::ErrorKind::InvalidInput,"usage: rustedduck [database-file]"));}
    let mut durable=match &path{
        Some(p)=>Some(DurableDatabase::open(p,Limits::default())
            .map_err(|e|io::Error::other(format!("{e:?}")))?),
        None=>None,
    };
    let mut db=Database::default();
    let mut dirty=false;
    let stdin=io::stdin();let mut stdout=io::stdout().lock();
    for line in stdin.lock().lines(){
        let line=line?;let text=line.trim();
        if text.is_empty(){continue;}
        if text==".quit"||text==".exit"{break;}
        if text==".checkpoint"||text==".compact"{
            match durable.as_mut(){
                Some(db)=>match if text==".compact"{db.compact()}else{db.checkpoint()}{
                    Ok(())=>{dirty=false;writeln!(stdout,"OK {}",&text[1..])?;}
                    Err(e)=>writeln!(stdout,"ERROR {e:?}")?,
                },
                None=>writeln!(stdout,"ERROR no database file configured")?,
            }
            stdout.flush()?;continue;
        }
        let result=match durable.as_mut(){
            Some(db)=>db.execute(text),None=>db.execute(text),
        };
        match result{
            Ok(ResultSet::Affected(n))=>{dirty=true;writeln!(stdout,"OK {n}")?;}
            Ok(ResultSet::Rows{columns,rows})=>{
                writeln!(stdout,"{}",columns.join("\t"))?;
                for row in rows{
                    let cells:Vec<String>=row.into_iter().map(|v|match v{
                        Value::Null=>"NULL".into(),Value::Integer(n)=>n.to_string(),Value::Count(n)|Value::Unsigned(n)=>n.to_string(),Value::Boolean(b)=>b.to_string(),Value::Text(s)=>s.to_string(),
                        Value::Float(k)=>Value::Float(k).as_float().expect("floating value").to_string(),
                        Value::Decimal(d)=>d.to_string(),
                        Value::Date(d)=>rustedduck::temporal::format_date(d),
                        Value::Time(t)=>rustedduck::temporal::format_time(t),
                        Value::Timestamp(t)=>rustedduck::temporal::format_timestamp(t),
                        Value::TimestampS(t)=>rustedduck::temporal::format_precise_timestamp(rustedduck::types::LogicalType::TimestampS,t),
                        Value::TimestampMs(t)=>rustedduck::temporal::format_precise_timestamp(rustedduck::types::LogicalType::TimestampMs,t),
                        Value::TimestampNs(t)=>rustedduck::temporal::format_precise_timestamp(rustedduck::types::LogicalType::TimestampNs,t),
                        Value::TimestampTz(t)=>rustedduck::temporal::format_timestamp_tz(t),
                        Value::TimeTz(t)=>rustedduck::temporal::format_time_tz(t),
                        Value::Uuid(v)=>rustedduck::uuid::format(v),
                        Value::Blob(v)=>rustedduck::blob::format(&v),
                        Value::Nested(schema,b)=>rustedduck::nested::format_catalog_nested(schema,&b).expect("validated nested value"),
                        Value::Map(k,v,b)=>rustedduck::nested::format_catalog_map(k,v,&b).expect("validated MAP"),
                        Value::BitString(v)=>rustedduck::bitstring::format_encoded(&v).expect("validated BITSTRING"),
                        Value::BigIntList(v)=>rustedduck::list::format(&v),
                        Value::UBigIntList(v)=>rustedduck::list::unsigned_format(&v),
                        Value::Interval(v)=>v.format(),
                        Value::DecimalList(items)=>rustedduck::list::decimal_format(&items),
                        Value::FloatList(items)=>rustedduck::list::float_format(&items),
                        Value::BoolList(items)=>rustedduck::list::bool_format(&items),
                        Value::TextList(items)=>format!("[{}]",items.iter().map(|s|s.as_ref().map_or_else(||"NULL".into(),|s|format!("{:?}",s))).collect::<Vec<_>>().join(", ")),
                    }).collect();
                    writeln!(stdout,"{}",cells.join("\t"))?;
                }
            }
            Err(e)=>writeln!(stdout,"ERROR {e:?}")?,
        }
        stdout.flush()?;
    }
    if dirty{
        if let Some(db)=durable.as_mut(){
            if db.in_transaction(){
                db.execute("ROLLBACK").map_err(|e|io::Error::other(format!("rollback failed: {e:?}")))?;
            }
            db.checkpoint().map_err(|e|io::Error::other(format!("checkpoint failed: {e:?}")))?;
        }
    }
    Ok(())
}
