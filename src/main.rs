//! Minimal line-oriented SQL shell; one complete statement per line.
use rustedduck::database::{Database,DurableDatabase,Limits,ResultSet,Value};
use std::path::PathBuf;
use std::io::{self,BufRead,Write};

fn main()->io::Result<()>{
    let mut args=std::env::args_os().skip(1);
    let first=args.next();
    if first.as_deref()==Some(std::ffi::OsStr::new("--memory")){
        let directory=args.next().map(PathBuf::from)
            .ok_or_else(||io::Error::new(io::ErrorKind::InvalidInput,"usage: rustedduck --memory <directory>"))?;
        if args.next().is_some(){return Err(io::Error::new(io::ErrorKind::InvalidInput,"usage: rustedduck --memory <directory>"));}
        #[cfg(unix)]
        return memory_cli(directory);
        #[cfg(not(unix))]
        return Err(io::Error::new(io::ErrorKind::Unsupported,"durable memory requires Unix"));
    }
    if first.as_deref()==Some(std::ffi::OsStr::new("--unified")){
        let directory=args.next().map(PathBuf::from)
            .ok_or_else(||io::Error::new(io::ErrorKind::InvalidInput,"usage: rustedduck --unified <directory>"))?;
        if args.next().is_some(){return Err(io::Error::new(io::ErrorKind::InvalidInput,"usage: rustedduck --unified <directory>"));}
        #[cfg(unix)]
        return unified_cli(directory);
        #[cfg(not(unix))]
        return Err(io::Error::new(io::ErrorKind::Unsupported,"unified storage requires Unix"));
    }
    let path=first.map(PathBuf::from);
    if args.next().is_some(){return Err(io::Error::new(io::ErrorKind::InvalidInput,"usage: rustedduck [database-file] | --memory <directory> | --unified <directory>"));}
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


// Machine-facing interface: one bounded UTF-8 JSON command and one JSON
// response per line. The existing SQL CLI is unchanged. No tool execution.
#[cfg(unix)]
fn memory_line(input:&mut impl BufRead,buf:&mut Vec<u8>,max:usize)->io::Result<Option<bool>>{
    buf.clear();
    let mut bounded=std::io::Read::take(input,max.saturating_add(2) as u64);
    if bounded.read_until(b'\n',buf)?==0{return Ok(None);}
    if buf.last()==Some(&b'\n'){
        buf.pop();
        if buf.last()==Some(&b'\r'){buf.pop();}
    }
    Ok(Some(buf.len()<=max))
}

#[cfg(unix)]
fn memory_cli(directory:PathBuf)->io::Result<()>{
    use rustedduck::version::{DurableVersionLimits,DurableVersionStore,DurableVersionError};
    let limits=DurableVersionLimits::default();
    let max=limits.json.max_request_bytes;
    let stdout=io::stdout();
    let mut out=stdout.lock();
    let mut store=match DurableVersionStore::open(directory,limits){
        Ok(s)=>s,
        Err(e)=>{
            let code=if matches!(e,DurableVersionError::Locked){"locked"}else{"storage_error"};
            writeln!(out,"{{\"ok\":false,\"error\":\"{code}\"}}")?;out.flush()?;
            return Err(io::Error::other("memory store open failed"));
        }
    };
    let stdin=io::stdin();
    let mut input=stdin.lock();
    let mut bytes=Vec::new();
    while let Some(valid)=memory_line(&mut input,&mut bytes,max)?{
        if !valid{
            writeln!(out,r#"{{"ok":false,"error":"limit"}}"#)?;out.flush()?;
            // A truncated request must not be interpreted as another command.
            return Err(io::Error::new(io::ErrorKind::InvalidData,"memory request too large"));
        }
        let request=match std::str::from_utf8(&bytes){
            Ok(s)=>s,
            Err(_)=>{
                writeln!(out,r#"{{"ok":false,"error":"invalid_request"}}"#)?;out.flush()?;
                continue;
            }
        };
        match store.execute_json(request){
            Ok(response)=>writeln!(out,"{response}")?,
            Err(DurableVersionError::Json(e))=>writeln!(out,"{}",e.error_json())?,
            Err(e)=>{
                // Never retry an uncertain durable publication automatically.
                let code=match e{
                    DurableVersionError::PublicationUncertain=>"publication_uncertain",
                    DurableVersionError::Poisoned=>"poisoned",
                    _=>"storage_error",
                };
                writeln!(out,"{{\"ok\":false,\"error\":\"{code}\"}}")?;out.flush()?;
                return Err(io::Error::other("memory storage failure; reopen before retry"));
            }
        }
        out.flush()?;
    }
    Ok(())
}

#[cfg(all(test,unix))]
mod memory_cli_tests{
    use super::*;
    #[test]
    fn bounded_json_line_framing(){
        let mut input=&b"1234\r\nx\nend"[..];
        let mut buf=Vec::new();
        assert_eq!(memory_line(&mut input,&mut buf,4).unwrap(),Some(true));
        assert_eq!(buf,b"1234");
        assert_eq!(memory_line(&mut input,&mut buf,4).unwrap(),Some(true));
        assert_eq!(buf,b"x");
        assert_eq!(memory_line(&mut input,&mut buf,4).unwrap(),Some(true));
        assert_eq!(buf,b"end");
        assert_eq!(memory_line(&mut input,&mut buf,4).unwrap(),None);
        let mut too_long=&b"123456789\n"[..];
        assert_eq!(memory_line(&mut too_long,&mut buf,4).unwrap(),Some(false));
        assert_eq!(buf.len(),6);
    }
}

#[cfg(unix)]
fn unified_cli(directory:PathBuf)->io::Result<()>{
    use rustedduck::version::{UnifiedDatabase,UnifiedLimits};
    let limits=UnifiedLimits::default();
    let stdin=io::stdin();let stdout=io::stdout();
    let mut store=match UnifiedDatabase::open(directory,limits){
        Ok(store)=>store,
        Err(e)=>{
            let mut out=stdout.lock();
            writeln!(out,"{}",e.error_json())?;out.flush()?;
            return Err(io::Error::other("unified store open failed"));
        }
    };
    unified_session(&mut store,&mut stdin.lock(),&mut stdout.lock(),limits.batch.max_request_bytes)
}
#[cfg(unix)]
fn unified_session(store:&mut rustedduck::version::UnifiedDatabase,input:&mut impl BufRead,
    out:&mut impl Write,max:usize)->io::Result<()>{
    let mut bytes=Vec::new();
    while let Some(valid)=memory_line(input,&mut bytes,max)?{
        if !valid{
            writeln!(out,r#"{{"ok":false,"error":"limit"}}"#)?;out.flush()?;
            return Err(io::Error::new(io::ErrorKind::InvalidData,"unified request too large"));
        }
        let request=match std::str::from_utf8(&bytes){
            Ok(s)=>s,
            Err(_)=>{
                writeln!(out,r#"{{"ok":false,"error":"invalid_request"}}"#)?;out.flush()?;
                continue;
            }
        };
        match store.execute_unified_json(request){
            Ok(response)=>writeln!(out,"{response}")?,
            Err(e)=>{
                writeln!(out,"{}",e.error_json())?;
                if e.requires_reopen(){
                    out.flush()?;
                    return Err(io::Error::other("unified storage failure; reopen before retry"));
                }
            }
        }
        out.flush()?;
    }
    Ok(())
}

#[cfg(all(test,unix))]
mod unified_cli_tests{
    use super::*;
    use rustedduck::version::{UnifiedDatabase,UnifiedLimits};
    struct Temp(PathBuf);
    impl Temp{
        fn new()->Self{
            let mut id=[0;16];getrandom::getrandom(&mut id).unwrap();
            let name=id.iter().map(|b|format!("{b:02x}")).collect::<String>();
            let path=std::env::temp_dir().join(format!("rd-unified-cli-{name}"));
            std::fs::create_dir(&path).unwrap();Self(path)
        }
    }
    impl Drop for Temp{fn drop(&mut self){let _=std::fs::remove_dir_all(&self.0);}}
    #[test]
    fn unified_session_continues_after_request_error_and_bounds_framing(){
        let t=Temp::new();let l=UnifiedLimits::default();
        let mut db=UnifiedDatabase::open(&t.0,l).unwrap();
        let zero=db.revision().unwrap();
        let mut input=&b"{\"op\":\"unknown\"}\r\n{\"op\":\"head\"}\n"[..];
        let mut out=Vec::new();
        unified_session(&mut db,&mut input,&mut out,1024).unwrap();
        let response=String::from_utf8(out).unwrap();
        let lines=response.lines().collect::<Vec<_>>();
        assert_eq!(lines.len(),2);
        assert!(lines[0].contains(r#""error":"invalid_request""#));
        assert!(lines[1].contains(r#""ok":true"#));
        let mut input=&b"12345678901234567890\n{\"op\":\"head\"}\n"[..];
        let mut out=Vec::new();
        assert!(unified_session(&mut db,&mut input,&mut out,8).is_err());
        assert_eq!(String::from_utf8(out).unwrap().lines().count(),1);
        assert_eq!(db.revision().unwrap(),zero);
    }
}
