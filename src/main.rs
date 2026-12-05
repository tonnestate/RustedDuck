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
    json: Option<bool>,
    trash: bool,
    null: Option<String>,
    quiet_status: bool,
}
impl Default for ShellOutput {
    fn default() -> Self {
        Self { separator: "\t".into(), header: true, csv: false, json: None, trash: false, null: None, quiet_status: false }
    }
}
impl ShellOutput {
    fn null_text(&self) -> &str {
        self.null.as_deref().unwrap_or(if self.csv { "" } else { "NULL" })
    }
    fn mode(&mut self, separator: &str, csv: bool) {
        self.separator = separator.into();
        self.csv = csv;
        self.json = None;
        self.trash = false;
        self.quiet_status = true;
    }
    fn set_mode(&mut self, mode: &str) -> io::Result<()> {
        match mode {
            "csv" => self.mode(",", true),
            "tabs" => self.mode("\t", false),
            "list" => self.mode("|", false),
            "json" | "jsonlines" => {
                self.mode("", false);
                self.json = Some(mode == "jsonlines");
            }
            "trash" => {
                self.mode("", false);
                self.trash = true;
            }
            _ => return Err(invalid_cli(format!("unsupported output mode {mode}"))),
        }
        Ok(())
    }
    fn mode_name(&self) -> &str {
        match self.json {
            Some(true) => "jsonlines",
            Some(false) => "json",
            None if self.trash => "trash",
            None if self.csv => "csv",
            None if self.separator == "|" => "list",
            None => "tabs",
        }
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
    -csv, -tabs, -list, -json, -jsonlines, -trash   Output format\n\
    -header, -noheader  Toggle column names\n\
    -separator TEXT, -nullvalue TEXT\n\
    -version, -help\n\
    --memory DIRECTORY | --unified DIRECTORY";

enum ShellAction {
    Command(String),
    Mode(String),
    Header(bool),
    Separator(String),
    Null(String),
    Bail,
}
#[derive(Default)]
struct ShellState {
    output: ShellOutput,
    bail: bool,
    quit: bool,
    failed: bool,
    echo: bool,
    timer: bool,
    redirected: Option<std::fs::File>,
    once: Option<std::fs::File>,
}

fn sql_cli(mut args: impl Iterator<Item=std::ffi::OsString>) -> io::Result<()> {
    let mut path = None;
    let mut actions = Vec::new();
    let (mut batch, mut no_stdin, mut positional) = (false, false, false);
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
                    "-separator" => { validate_separator(&value)?; actions.push(ShellAction::Separator(value)); }
                    "-nullvalue" => actions.push(ShellAction::Null(value)),
                    _ => {
                        actions.push(ShellAction::Command(value));
                        if name != "-cmd" { no_stdin = true; }
                    }
                }
            }
            Some("-batch") => batch = true,
            Some("-no-stdin") => no_stdin = true,
            Some("-bail") => actions.push(ShellAction::Bail),
            Some(mode @ ("-csv" | "-tabs" | "-list" | "-json" | "-jsonlines" | "-trash")) =>
                actions.push(ShellAction::Mode(mode[1..].into())),
            Some("-header") => actions.push(ShellAction::Header(true)),
            Some("-noheader") => actions.push(ShellAction::Header(false)),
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
    let mut state = ShellState::default();
    for action in actions {
        if state.quit { break; }
        match action {
            ShellAction::Command(sql) =>
                run_shell_script(&database, &mut db, &mut state, &sql, &mut stdout, &mut stderr, 0)?,
            ShellAction::Mode(mode) => state.output.set_mode(&mode)?,
            ShellAction::Header(v) => state.output.header = v,
            ShellAction::Separator(v) => state.output.separator = v,
            ShellAction::Null(v) => state.output.null = Some(v),
            ShellAction::Bail => state.bail = true,
        }
    }
    if !no_stdin && !state.quit {
        let stdin = io::stdin();
        if batch {
            let script = read_shell_script(stdin.lock())?;
            run_shell_script(&database, &mut db, &mut state, &script, &mut stdout, &mut stderr, 0)?;
        } else {
            // Preserve the existing one-statement-per-line protocol.
            for line in stdin.lock().lines() {
                let line = line?;
                run_shell_script(&database, &mut db, &mut state, &line, &mut stdout, &mut stderr, 0)?;
                if state.quit { break; }
            }
        }
    }
    stdout.flush()?;
    if state.failed { return Err(io::Error::other("one or more SQL statements failed")); }
    Ok(())
}

fn validate_separator(value: &str) -> io::Result<()> {
    if value.is_empty() || value.contains('\n') || value.contains('\r') {
        return Err(invalid_cli("separator must be nonempty and single-line"));
    }
    Ok(())
}

fn read_shell_script(input: impl io::Read) -> io::Result<String> {
    use std::io::Read;
    const MAX_SCRIPT: u64 = 64 * 1024 * 1024;
    let mut script = String::new();
    input.take(MAX_SCRIPT + 1).read_to_string(&mut script)?;
    if script.len() as u64 > MAX_SCRIPT { return Err(invalid_cli("SQL script exceeds 64 MiB")); }
    Ok(script)
}

// Dot commands accept whitespace-separated arguments and quoted paths or
// separators. No shell expansion, subprocesses or implicit startup files.
fn dot_arguments(input: &str) -> io::Result<Vec<String>> {
    let mut chars = input.chars().peekable();
    let mut args = Vec::new();
    while chars.peek().is_some() {
        while chars.peek().is_some_and(|c| c.is_whitespace()) { chars.next(); }
        if chars.peek().is_none() { break; }
        let mut arg = String::new();
        let mut quote = None;
        while let Some(c) = chars.next() {
            if let Some(q) = quote {
                if c == q {
                    if chars.peek() == Some(&q) { arg.push(q); chars.next(); }
                    else { quote = None; }
                } else { arg.push(c); }
            } else if c == '\'' || c == '"' {
                quote = Some(c);
            } else if c.is_whitespace() { break; }
            else { arg.push(c); }
        }
        if quote.is_some() { return Err(invalid_cli("unterminated dot command argument")); }
        args.push(arg);
    }
    Ok(args)
}
fn dot_bool(value: &str) -> io::Result<bool> {
    match value {
        "on" | "yes" | "1" | "true" => Ok(true),
        "off" | "no" | "0" | "false" => Ok(false),
        _ => Err(invalid_cli("expected on or off")),
    }
}

// SQL LIKE matching without recursive backtracking. ASCII case folding
// follows the catalog; Unicode code points are matched as single characters.
fn shell_like(name: &str, pattern: &str) -> bool {
    let name = name.to_ascii_lowercase().chars().collect::<Vec<_>>();
    let pattern = pattern.to_ascii_lowercase();
    let mut previous = vec![false; name.len() + 1];
    previous[0] = true;
    for token in pattern.chars() {
        let mut next = vec![false; name.len() + 1];
        next[0] = token == '%' && previous[0];
        for i in 1..=name.len() {
            next[i] = match token {
                '%' => previous[i] || next[i-1],
                '_' => previous[i-1],
                c => previous[i-1] && name[i-1] == c,
            };
        }
        previous = next;
    }
    previous[name.len()]
}

fn run_dot(database: &MvccDatabase, db: &mut rustedduck::database::SqlConnection,
    state: &mut ShellState, command: &str, out: &mut impl Write, err: &mut impl Write,
    depth: usize) -> io::Result<()> {
    let args = dot_arguments(command)?;
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args.as_slice() {
        [".quit" | ".exit"] => state.quit = true,
        [".mode"] => writeln!(out, "current output mode: {}", state.output.mode_name())?,
        [".mode", mode] => state.output.set_mode(mode)?,
        [".headers" | ".header", value] => state.output.header = dot_bool(value)?,
        [".bail", value] => state.bail = dot_bool(value)?,
        [".separator", value] => { validate_separator(value)?; state.output.separator = (*value).into(); }
        [".nullvalue", value] => state.output.null = Some((*value).into()),
        [".echo", value] => state.echo = dot_bool(value)?,
        [".timer", value] => state.timer = dot_bool(value)?,
        [".output"] | [".output", "stdout"] => { state.redirected = None; state.once = None; }
        [".output", path] => {
            if path.starts_with('|') { return Err(invalid_cli("pipe output is unsupported")); }
            state.redirected = Some(std::fs::File::create(path)?);
            state.once = None;
        }
        [".once", path] => {
            if path.starts_with('|') { return Err(invalid_cli("pipe output is unsupported")); }
            state.once = Some(std::fs::File::create(path)?);
        }
        [".show"] => {
            writeln!(out, "mode: {}\nheaders: {}\nbail: {}\necho: {}\ntimer: {}\nseparator: {:?}\nnullvalue: {:?}",
                state.output.mode_name(), state.output.header, state.bail, state.echo, state.timer,
                state.output.separator, state.output.null_text())?;
        }
        [".tables" | ".indexes"] | [".tables" | ".indexes", _] => {
            let kind = if args[0] == ".tables" { "table" } else { "index" };
            let pattern = args.get(1).copied();
            let objects = db.catalog_objects().map_err(|e| io::Error::other(format!("{e:?}")))?;
            let mut once = state.once.take();
            let mut target: &mut dyn Write = if let Some(file) = once.as_mut() { file }
                else if let Some(file) = state.redirected.as_mut() { file } else { out };
            for (schema, name, category) in objects {
                if category != kind { continue; }
                let qualified = if schema == "main" { name.clone() } else { format!("{schema}.{name}") };
                if pattern.map_or(true, |p| shell_like(&qualified, p)) {
                    writeln!(target, "{qualified}")?;
                }
            }
            target.flush()?;
        }
        [".schema" | ".dump", rest @ ..] => {
            let include_data = args[0] == ".dump";
            let mut patterns = Vec::new();
            for &arg in rest {
                match arg {
                    "--no-indent" | "--no-format" if !include_data => {},
                    v if v.starts_with('-') => return Err(invalid_cli(format!("unsupported export option {v}"))),
                    _ => patterns.push(arg),
                }
            }
            let mut once = state.once.take();
            let target: &mut dyn Write = if let Some(file) = once.as_mut() { file }
                else if let Some(file) = state.redirected.as_mut() { file } else { out };
            db.export_sql(include_data, |name| patterns.is_empty() || patterns.iter().any(|p| shell_like(name,p)),
                |statement| { writeln!(target, "{statement}")?; Ok(()) })
                .map_err(|e| io::Error::other(format!("{e:?}")))?;
            target.flush()?;
        }
        [".schemas"] => {
            for schema in db.catalog_schemas().map_err(|e| io::Error::other(format!("{e:?}")))? {
                writeln!(out, "{schema}")?;
            }
        }
        [".print", rest @ ..] => {
            let target: &mut dyn Write = if let Some(file) = state.redirected.as_mut() { file } else { out };
            writeln!(target, "{}", rest.join(" "))?;
            target.flush()?;
        }
        [".help"] => writeln!(out, ".mode csv|tabs|list|json|jsonlines|trash\n.headers on|off\n.bail on|off\n.separator TEXT\n.nullvalue TEXT\n.read FILE\n.print TEXT\n.echo on|off\n.timer on|off\n.output FILE|stdout\n.once FILE\n.show\n.tables [LIKE]\n.indexes [LIKE]\n.schema [LIKE]\n.dump [LIKE...]\n.schemas\n.checkpoint\n.compact\n.quit")?,
        [".checkpoint" | ".compact"] => {
            let result = if args[0] == ".compact" { database.compact() } else { database.checkpoint() };
            result.map_err(|e| io::Error::other(format!("{e:?}")))?;
            if !state.output.quiet_status { writeln!(out, "OK {}", &args[0][1..])?; }
        }
        [".read", path] => {
            if depth >= 8 { return Err(invalid_cli("maximum .read nesting depth is 8")); }
            let script = read_shell_script(std::fs::File::open(path)?)?;
            run_shell_script(database, db, state, &script, out, err, depth + 1)?;
        }
        _ => return Err(invalid_cli(format!("unsupported or malformed dot command: {command}"))),
    }
    Ok(())
}

fn run_shell_script(database: &MvccDatabase, db: &mut rustedduck::database::SqlConnection,
    state: &mut ShellState, script: &str, out: &mut impl Write, err: &mut impl Write,
    depth: usize) -> io::Result<()> {
    for (statement, dot) in split_shell(script) {
        if state.quit { break; }
        if dot {
            if let Err(e) = run_dot(database, db, state, statement.trim(), out, err, depth) {
                state.failed = true;
                writeln!(err, "ERROR {e}")?;
                if state.bail { return Err(e); }
            }
        } else {
            if state.echo { writeln!(err, "{}", statement.trim())?; }
            let started = std::time::Instant::now();
            let mut once = state.once.take();
            let mut target: &mut dyn Write = if let Some(file) = once.as_mut() { file }
                else if let Some(file) = state.redirected.as_mut() { file } else { out };
            let result = run_sql_script(db, statement, &state.output, &mut target, err, state.bail);
            if state.timer { writeln!(err, "Run Time (s): real {:.6}", started.elapsed().as_secs_f64())?; }
            state.failed |= result?;
        }
    }
    out.flush()
}

// The shell lexer recognizes the same quoted strings, quoted identifiers
// and nested comments as the native SQL lexer. It does not interpret SQL.
fn split_sql(script: &str) -> Vec<&str> {
    split_shell(script).into_iter().map(|(statement, _)| statement).collect()
}
fn split_shell(script: &str) -> Vec<(&str, bool)> {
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
        } else if c == b'.' && !content && next.is_some_and(|b| b.is_ascii_alphabetic())
            && script[..i].rsplit('\n').next().is_some_and(|line| line.trim().is_empty()) {
            let begin = i;
            while i < bytes.len() && !matches!(bytes[i], b'\n' | b'\r') { i += 1; }
            result.push((&script[begin..i], true));
            start = i;
            continue;
        } else if c == b';' {
            if content { result.push((&script[start..i + 1], false)); }
            start = i + 1;
            content = false;
        } else if !c.is_ascii_whitespace() {
            content = true;
        }
        i += 1;
    }
    // Send malformed trailing quotes/comments to the engine instead of
    // silently dropping a malformed statement.
    if content || depth != 0 || quote != 0 { result.push((&script[start..], false)); }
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
                if format.trash { continue; }
                if let Some(lines) = format.json {
                    json_rows(out, &columns, rows, lines)?;
                    continue;
                }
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

// JSON encoding is independent of CSV null strings and separators.
fn json_string(out: &mut impl Write, value: &str) -> io::Result<()> {
    write!(out, "\"")?;
    for c in value.chars() {
        match c {
            '"' => write!(out, "\\\"")?,
            '\\' => write!(out, "\\\\")?,
            '\n' => write!(out, "\\n")?,
            '\r' => write!(out, "\\r")?,
            '\t' => write!(out, "\\t")?,
            '\u{08}' => write!(out, "\\b")?,
            '\u{0c}' => write!(out, "\\f")?,
            c if c <= '\u{1f}' => write!(out, "\\u{:04x}", c as u32)?,
            c => write!(out, "{c}")?,
        }
    }
    write!(out, "\"")
}
fn json_float(out: &mut impl Write, value: f64) -> io::Result<()> {
    if value.is_finite() { write!(out, "{value}") }
    else { json_string(out, &value.to_string()) }
}
fn json_array<T>(out: &mut impl Write, values: &[Option<T>],
    mut element: impl FnMut(&mut dyn Write, &T) -> io::Result<()>) -> io::Result<()> {
    write!(out, "[")?;
    for (i, value) in values.iter().enumerate() {
        if i != 0 { write!(out, ",")?; }
        match value {
            Some(v) => element(out, v)?,
            None => write!(out, "null")?,
        }
    }
    write!(out, "]")
}
fn json_value(out: &mut impl Write, value: Value) -> io::Result<()> {
    match value {
        Value::Null => write!(out, "null"),
        Value::Integer(n) => write!(out, "{n}"),
        Value::Count(n) | Value::Unsigned(n) => write!(out, "{n}"),
        Value::Boolean(b) => write!(out, "{b}"),
        Value::Decimal(d) => write!(out, "{d}"),
        Value::Float(k) => json_float(out, Value::Float(k).as_float().expect("floating value")),
        Value::BigIntList(v) => json_array(out, &v, |o, n| write!(o, "{n}")),
        Value::UBigIntList(v) => json_array(out, &v, |o, n| write!(o, "{n}")),
        Value::BoolList(v) => json_array(out, &v, |o, b| write!(o, "{b}")),
        Value::DecimalList(v) => json_array(out, &v, |o, d| write!(o, "{d}")),
        Value::FloatList(v) => json_array(out, &v, |mut o, k| json_float(&mut o, Value::Float(*k).as_float().expect("floating value"))),
        Value::TextList(v) => json_array(out, &v, |mut o, text| json_string(&mut o, text)),
        Value::Nested(schema, bytes) => {
            let json = rustedduck::nested::json_catalog_nested(schema, &bytes)
                .map_err(|e| io::Error::other(format!("nested JSON export: {e:?}")))?;
            write!(out, "{json}")
        }
        Value::Map(k, v, bytes) => {
            let json = rustedduck::nested::json_catalog_map(k, v, &bytes)
                .map_err(|e| io::Error::other(format!("map JSON export: {e:?}")))?;
            write!(out, "{json}")
        }
        other => json_string(out, &shell_cell(other, "")),
    }
}
fn json_rows(out: &mut impl Write, columns: &[String], rows: Vec<Vec<Value>>,
    lines: bool) -> io::Result<()> {
    if !lines { write!(out, "[")?; }
    for (i, row) in rows.into_iter().enumerate() {
        if row.len() != columns.len() { return Err(io::Error::other("result row/schema mismatch")); }
        if !lines && i != 0 { write!(out, ",")?; }
        write!(out, "{{")?;
        for (j, (name, value)) in columns.iter().zip(row).enumerate() {
            if j != 0 { write!(out, ",")?; }
            json_string(out, name)?;
            write!(out, ":")?;
            json_value(out, value)?;
        }
        write!(out, "}}")?;
        if lines { writeln!(out)?; }
    }
    if !lines { writeln!(out, "]")?; }
    Ok(())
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
    fn logical_dump_roundtrip_preserves_rows_constraints_and_defaults() {
        let source = MvccDatabase::default();
        let mut connection = source.connect();
        connection.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, label VARCHAR DEFAULT 'a''b', n INTEGER CHECK(n>=0)); INSERT INTO t(id,n) VALUES (1,7),(2,8); CREATE INDEX ix ON t(n)").unwrap();
        let mut sql=String::new();
        connection.export_sql(true, |_|true, |statement| {
            sql.push_str(statement);sql.push('\n');Ok(())
        }).unwrap();
        let target = MvccDatabase::default();
        let mut restored = target.connect();
        restored.execute(&sql).unwrap();
        assert_eq!(connection.execute("SELECT * FROM t ORDER BY id").unwrap(),restored.execute("SELECT * FROM t ORDER BY id").unwrap());
        assert!(restored.execute("INSERT INTO t(id,n) VALUES (3,-1)").is_err());
        assert!(restored.execute("INSERT INTO t(id,n) VALUES (1,9)").is_err());
        assert!(restored.catalog_objects().unwrap().iter().any(|(_,n,k)| n=="ix"&&k=="index"));
        restored.execute("INSERT INTO t(id,n) VALUES (3,1)").unwrap();
        assert_eq!(restored.execute("SELECT label FROM t WHERE id=3").unwrap(),
            ResultSet::Rows{columns:vec!["label".into()],rows:vec![vec![Value::Text("a'b".into())]]});
    }
    #[test]
    fn catalog_commands_observe_transaction_and_like_pattern() {
        let database = MvccDatabase::default();
        let mut db = database.connect();
        let mut state = ShellState::default();
        let (mut out, mut err) = (Vec::new(), Vec::new());
        run_shell_script(&database, &mut db, &mut state,
            ".mode trash\nCREATE TABLE abc(id INTEGER);\nBEGIN;\nCREATE TABLE ab2(id INTEGER);\n.tables ab_\nROLLBACK;\n.tables ab%\n",
            &mut out, &mut err, 0).unwrap();
        assert_eq!(String::from_utf8(out).unwrap(), "ab2\nabc\nabc\n");
        assert!(err.is_empty());
        assert!(!state.failed);
    }
    #[test]
    fn json_nested_is_not_double_quoted() {
        use rustedduck::nested::{NestedType, NestedValue};
        let schema = NestedType::Json;
        let descriptor: &'static [u8] = Box::leak(schema.encode_schema().unwrap().into_boxed_slice());
        let data = schema.encode_value(&NestedValue::Json("{\"x\":[1,null]}".into())).unwrap();
        let mut out = Vec::new();
        json_value(&mut out, Value::Nested(descriptor, data.into())).unwrap();
        assert_eq!(out, b"{\"x\":[1,null]}");
    }
    #[test]
    fn json_preserves_types_escaping_and_empty_results() {
        let columns = vec!["a\"b".into(), "flag".into(), "n".into(), "items".into()];
        let row = || vec![Value::Text("x\n\u{01}\\".into()), Value::Boolean(true), Value::Null,
            Value::BigIntList(vec![Some(7), None].into())];
        let mut out = Vec::new();
        json_rows(&mut out, &columns, vec![row()], false).unwrap();
        assert_eq!(String::from_utf8(out).unwrap(), "[{\"a\\\"b\":\"x\\n\\u0001\\\\\",\"flag\":true,\"n\":null,\"items\":[7,null]}]\n");
        let mut out = Vec::new();
        json_rows(&mut out, &columns, vec![row(), row()], true).unwrap();
        assert_eq!(String::from_utf8(out).unwrap().lines().count(), 2);
        let mut out = Vec::new();
        json_rows(&mut out, &columns, vec![], false).unwrap();
        assert_eq!(out, b"[]\n");
    }
    #[test]
    fn dot_commands_respect_sql_boundaries_and_quoted_arguments() {
        let script = ".mode json\nSELECT 'x;\n.mode csv';\n.headers off\n/* .quit */ SELECT 1;";
        let statements = split_shell(script);
        assert_eq!(statements.iter().map(|s| s.1).collect::<Vec<_>>(), vec![true, false, true, false]);
        assert_eq!(dot_arguments(".read \"my file.sql\"").unwrap(), vec![".read", "my file.sql"]);
        assert!(dot_arguments(".read 'missing").is_err());
    }
    #[test]
    fn shell_modes_persist_and_quit_stops_script() {
        let database = MvccDatabase::default();
        let mut db = database.connect();
        let mut state = ShellState::default();
        let (mut out, mut err) = (Vec::new(), Vec::new());
        run_shell_script(&database, &mut db, &mut state,
            ".mode json\nSELECT 1 AS n;\n.mode jsonlines\nSELECT 2 AS n;\n.quit\nSELECT 3 AS n;",
            &mut out, &mut err, 0).unwrap();
        assert_eq!(String::from_utf8(out).unwrap(), "[{\"n\":1}]\n{\"n\":2}\n");
        assert!(state.quit);
        assert!(!state.failed);
        assert!(err.is_empty());
    }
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
