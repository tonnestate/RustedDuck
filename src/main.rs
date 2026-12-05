//! Native SQL shell with command options, batch scripts and delimited output.
use rustedduck::database::{MvccDatabase,Limits,ResultSet,Value};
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
    sql_cli(first.into_iter().chain(args))
}

#[derive(Clone)]
struct ShellOutput {
    separator: String,
    header: bool,
    csv: bool,
    null: Option<String>,
    quiet_status: bool,
}
impl Default for ShellOutput {
    fn default() -> Self {
        Self { separator: "\t".into(), header: true, csv: false, null: None, quiet_status: false }
    }
}
impl ShellOutput {
    fn null_text(&self) -> &str {
        self.null.as_deref().unwrap_or(if self.csv { "" } else { "NULL" })
    }
    fn mode(&mut self, separator: &str, csv: bool) {
        self.separator = separator.into();
        self.csv = csv;
        self.quiet_status = true;
    }
    fn row(&self, out: &mut impl Write, cells: &[String]) -> io::Result<()> {
        for (i, cell) in cells.iter().enumerate() {
            if i != 0 { write!(out, "{}", self.separator)?; }
            if self.csv && (cell.contains('"') || cell.contains('\r') || cell.contains('\n')
                || cell.contains(self.separator.as_str())) {
                write!(out, "\"{}\"", cell.replace('"', "\"\""))?;
            } else {
                write!(out, "{cell}")?;
            }
        }
        writeln!(out)
    }
}

fn invalid_cli(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, message.into())
}

const SQL_USAGE: &str = "usage: rustedduck [database-file|:memory:] [options]\n\
    -c SQL, -s SQL   Execute SQL and exit (repeatable)\n\
    -cmd SQL        Execute SQL before reading stdin\n\
    -batch          Read a semicolon-separated SQL script from stdin\n\
    -no-stdin       Exit after command options\n\
    -bail           Stop on first SQL error\n\
    -csv, -tabs, -list   Output format\n\
    -header, -noheader  Toggle column names\n\
    -separator TEXT, -nullvalue TEXT\n\
    -version, -help\n\
    --memory DIRECTORY | --unified DIRECTORY";

fn sql_cli(mut args: impl Iterator<Item=std::ffi::OsString>) -> io::Result<()> {
    let mut path = None;
    let mut output = ShellOutput::default();
    let mut commands = Vec::new();
    let (mut bail, mut batch, mut no_stdin, mut positional) = (false, false, false, false);
    while let Some(arg) = args.next() {
        let flag = if positional { None } else { arg.to_str() };
        match flag {
            Some("--") => { positional = true; }
            Some("-help" | "--help" | "-h") => { println!("{SQL_USAGE}"); return Ok(()); }
            Some("-version" | "--version") => { println!("RustedDuck {}", env!("CARGO_PKG_VERSION")); return Ok(()); }
            Some("-c" | "-s" | "-cmd" | "-separator" | "-nullvalue") => {
                let name = flag.expect("matched flag");
                let value = args.next().ok_or_else(|| invalid_cli(format!("missing argument to {name}")))?
                    .into_string().map_err(|_| invalid_cli(format!("{name} requires UTF-8")))?;
                match name {
                    "-separator" => {
                        if value.is_empty() || value.contains('\n') || value.contains('\r') {
                            return Err(invalid_cli("separator must be nonempty and single-line"));
                        }
                        output.separator = value;
                    }
                    "-nullvalue" => output.null = Some(value),
                    _ => {
                        commands.push((value, output.clone(), bail));
                        if name != "-cmd" { no_stdin = true; }
                    }
                }
            }
            Some("-batch") => batch = true,
            Some("-no-stdin") => no_stdin = true,
            Some("-bail") => bail = true,
            Some("-csv") => output.mode(",", true),
            Some("-tabs") => output.mode("\t", false),
            Some("-list") => output.mode("|", false),
            Some("-header") => output.header = true,
            Some("-noheader") => output.header = false,
            Some(v) if v.starts_with('-') => return Err(invalid_cli(format!("unsupported option {v}"))),
            _ => {
                if path.is_some() { return Err(invalid_cli("only one database path is supported")); }
                path = Some(PathBuf::from(arg));
            }
        }
    }
    let database = match path.as_deref() {
        Some(p) if p != std::path::Path::new(":memory:") => MvccDatabase::open(p, Limits::default())
            .map_err(|e| io::Error::other(format!("{e:?}")))?,
        _ => MvccDatabase::default(),
    };
    let mut db = database.connect();
    let mut stdout = io::stdout().lock();
    let mut stderr = io::stderr().lock();
    let mut failed = false;
    for (command, format, stop) in commands {
        failed |= run_sql_script(&mut db, &command, &format, &mut stdout, &mut stderr, stop)?;
    }
    if !no_stdin {
        let stdin = io::stdin();
        if batch {
            use std::io::Read;
            const MAX_SCRIPT: u64 = 64 * 1024 * 1024;
            let mut script = String::new();
            stdin.lock().take(MAX_SCRIPT + 1).read_to_string(&mut script)?;
            if script.len() as u64 > MAX_SCRIPT { return Err(invalid_cli("SQL script exceeds 64 MiB")); }
            failed |= run_sql_script(&mut db, &script, &output, &mut stdout, &mut stderr, bail)?;
        } else {
            // Keep the existing one-statement-per-line interactive protocol.
            for line in stdin.lock().lines() {
                let line = line?;
                let text = line.trim();
                if text.is_empty() { continue; }
                if matches!(text, ".quit" | ".exit") { break; }
                if matches!(text, ".checkpoint" | ".compact") {
                    let result = if text == ".compact" { database.compact() } else { database.checkpoint() };
                    match result {
                        Ok(()) => { if !output.quiet_status { writeln!(stdout, "OK {}", &text[1..])?; } }
                        Err(e) => {
                            writeln!(stderr, "ERROR {e:?}")?;
                            failed = true;
                            if bail { return Err(io::Error::other("SQL shell command failed")); }
                        }
                    }
                } else {
                    failed |= run_sql_script(&mut db, text, &output, &mut stdout, &mut stderr, bail)?;
                }
                stdout.flush()?;
            }
        }
    }
    stdout.flush()?;
    if failed { return Err(io::Error::other("one or more SQL statements failed")); }
    Ok(())
}

// The shell lexer recognizes the same quoted strings, quoted identifiers
// and nested comments as the native SQL lexer. It does not interpret SQL.
fn split_sql(script: &str) -> Vec<&str> {
    let bytes = script.as_bytes();
    let (mut i, mut start, mut depth, mut quote, mut content) = (0, 0, 0usize, 0u8, false);
    let mut result = Vec::new();
    while i < bytes.len() {
        let c = bytes[i];
        let next = bytes.get(i + 1).copied();
        if quote != 0 {
            if c == quote {
                if next == Some(quote) { i += 2; continue; }
                quote = 0;
            }
        } else if depth > 0 {
            if c == b'/' && next == Some(b'*') { depth += 1; i += 2; continue; }
            if c == b'*' && next == Some(b'/') { depth -= 1; i += 2; continue; }
        } else if c == b'-' && next == Some(b'-') {
            i += 2;
            while i < bytes.len() && !matches!(bytes[i], b'\n' | b'\r') { i += 1; }
            continue;
        } else if c == b'/' && next == Some(b'*') {
            depth = 1; i += 2; continue;
        } else if c == b'\'' || c == b'"' {
            content = true;
            quote = c;
        } else if c == b';' {
            if content { result.push(&script[start..i + 1]); }
            start = i + 1;
            content = false;
        } else if !c.is_ascii_whitespace() {
            content = true;
        }
        i += 1;
    }
    // Send malformed trailing quotes/comments to the engine instead of
    // silently dropping a malformed statement.
    if content || depth != 0 || quote != 0 { result.push(&script[start..]); }
    result
}

fn run_sql_script(db: &mut rustedduck::database::SqlConnection, script: &str,
    format: &ShellOutput, out: &mut impl Write, err: &mut impl Write, bail: bool) -> io::Result<bool> {
    let mut failed = false;
    for statement in split_sql(script) {
        match db.execute(statement.trim()) {
            Ok(ResultSet::Affected(n)) => {
                if !format.quiet_status { writeln!(out, "OK {n}")?; }
            }
            Ok(ResultSet::Rows { columns, rows }) => {
                if format.header { format.row(out, &columns)?; }
                for row in rows {
                    let cells: Vec<String> = row.into_iter().map(|v| shell_cell(v, format.null_text())).collect();
                    format.row(out, &cells)?;
                }
            }
            Err(e) => {
                writeln!(err, "ERROR {e:?}")?;
                failed = true;
                if bail {
                    out.flush()?;
                    return Err(io::Error::other("SQL statement failed"));
                }
            }
        }
        out.flush()?;
    }
    Ok(failed)
}

fn shell_cell(value: Value, null: &str) -> String {
    match value {
        Value::Null=>null.to_owned(),Value::Integer(n)=>n.to_string(),Value::Count(n)|Value::Unsigned(n)=>n.to_string(),Value::Boolean(b)=>b.to_string(),Value::Text(s)=>s.to_string(),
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
    }
}

#[cfg(test)]
mod sql_cli_tests {
    use super::*;
    #[test]
    fn splits_only_unquoted_semicolons() {
        let statements = split_sql("SELECT ';''x'; -- ;\n SELECT 2 /* ; /* nested ; */ */; /* trailing */");
        assert_eq!(statements.len(), 2);
        assert_eq!(statements[0], "SELECT ';''x';");
        assert!(statements[1].contains("SELECT 2"));
        assert_eq!(split_sql("SELECT \"a;b\";").len(), 1);
        assert_eq!(split_sql("/* unterminated").len(), 1);
        assert!(split_sql(" -- comment;\n ; /* ok */").is_empty());
    }
    #[test]
    fn csv_escapes_cells_and_headers() {
        let mut f = ShellOutput::default();
        f.mode(",", true);
        let mut out = Vec::new();
        f.row(&mut out, &["a,b".into(), "x\"y".into(), "one\ntwo".into(), "plain".into()]).unwrap();
        assert_eq!(String::from_utf8(out).unwrap(), "\"a,b\",\"x\"\"y\",\"one\ntwo\",plain\n");
        assert_eq!(f.null_text(), "");
        f.null = Some("NULL".into());
        assert_eq!(shell_cell(Value::Null, f.null_text()), "NULL");
    }
    #[test]
    fn script_executes_multiple_queries_and_propagates_errors() {
        let database = MvccDatabase::default();
        let mut db = database.connect();
        let mut format = ShellOutput::default();
        format.mode(",", true);
        format.header = false;
        let (mut out, mut err) = (Vec::new(), Vec::new());
        assert!(!run_sql_script(&mut db, "SELECT 1; SELECT 2;", &format, &mut out, &mut err, true).unwrap());
        assert_eq!(out, b"1\n2\n");
        assert!(err.is_empty());
        out.clear();
        assert!(run_sql_script(&mut db, "INVALID SQL; SELECT 3;", &format, &mut out, &mut err, false).unwrap());
        assert_eq!(out, b"3\n");
        out.clear();
        assert!(run_sql_script(&mut db, "INVALID SQL; SELECT 4;", &format, &mut out, &mut err, true).is_err());
        assert!(out.is_empty());
    }
}


// Machine-facing interface: one bounded UTF-8 JSON command and one JSON
// response per line. Separate from the SQL shell. No tool execution.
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
