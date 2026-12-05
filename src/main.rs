//! Native SQL shell with command options, batch scripts and delimited output.
use rustedduck::database::{MvccDatabase,Limits,ResultSet,Value};
use std::path::PathBuf;
use std::io::{self,BufRead,Write};

fn main()->io::Result<()>{
    let mut args=std::env::args_os().skip(1);
    let first=args.next();
    if first.as_deref()==Some(std::ffi::OsStr::new("--retain-blob")){
        #[cfg(unix)]
        return retain_blob_cli(args);
        #[cfg(not(unix))]
        return Err(io::Error::new(io::ErrorKind::Unsupported,"durable memory requires Unix"));
    }
    if first.as_deref()==Some(std::ffi::OsStr::new("--retain-git")){
        #[cfg(unix)]
        return retain_git_cli(args);
        #[cfg(not(unix))]
        return Err(io::Error::new(io::ErrorKind::Unsupported,"durable memory requires Unix"));
    }
    if first.as_deref()==Some(std::ffi::OsStr::new("--sync-git")) ||
        first.as_deref()==Some(std::ffi::OsStr::new("--sync-git-retained")) ||
        first.as_deref()==Some(std::ffi::OsStr::new("--sync-git-remote")){
        #[cfg(unix)]
        return sync_git_cli(args,first.as_deref()==Some(std::ffi::OsStr::new("--sync-git-retained")),
            first.as_deref()==Some(std::ffi::OsStr::new("--sync-git-remote")));
        #[cfg(not(unix))]
        return Err(io::Error::new(io::ErrorKind::Unsupported,"durable memory requires Unix"));
    }
    if first.as_deref()==Some(std::ffi::OsStr::new("--verify-external")){
        #[cfg(unix)]
        return verify_external_cli(args);
        #[cfg(not(unix))]
        return Err(io::Error::new(io::ErrorKind::Unsupported,"durable memory requires Unix"));
    }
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

#[cfg(unix)]
fn sync_git_cli(mut args:impl Iterator<Item=std::ffi::OsString>,retain:bool,remote:bool)->io::Result<()>{
    use rustedduck::version::{DurableVersionStore,DurableVersionLimits,UnifiedDatabase,UnifiedLimits,UnifiedCommand,UnifiedReply,LocalGitProvider};
    const USAGE:&str="usage: rustedduck --sync-git[-retained|-remote] memory|unified DIRECTORY BRANCH EXPECTED NAME PROVIDER GIT_DIR MAX_BYTES [REMOTE for -remote]";
    fn next_text(args:&mut impl Iterator<Item=std::ffi::OsString>)->io::Result<String>{
        args.next().and_then(|v|v.into_string().ok()).ok_or_else(||invalid_cli(USAGE))
    }
    let mode=next_text(&mut args)?;
    let dir=args.next().map(PathBuf::from).ok_or_else(||invalid_cli(USAGE))?;
    let branch=next_text(&mut args)?;
    let expected=next_text(&mut args)?;
    let name=next_text(&mut args)?;
    let id=next_text(&mut args)?;
    let path=args.next().map(PathBuf::from).ok_or_else(||invalid_cli(USAGE))?;
    let max=next_text(&mut args)?.parse::<u64>().map_err(|_|invalid_cli("invalid byte limit"))?;
    let url=if remote{Some(next_text(&mut args)?)}else{None};
    if args.next().is_some(){return Err(invalid_cli(USAGE));}
    let fail=|e:rustedduck::version::ExternalVerifyError|{
        println!("{{\"ok\":false,\"error\":\"{}\"}}",e.code());io::Error::other("Git synchronization failed")
    };
    let provider=LocalGitProvider::new(path).map_err(fail)?;
    match mode.as_str(){
        "memory"=>{
            let mut db=DurableVersionStore::open(dir,DurableVersionLimits::default()).map_err(|_|io::Error::other("memory store open failed"))?;
            let store=db.store().map_err(|_|io::Error::other("memory store read failed"))?;
            let request=if let Some(url)=url.as_deref(){store.prepare_remote_git_sync(&branch,&expected,&name,&id,&provider,url,max)}
                else if retain{store.prepare_retained_git_sync(&branch,&expected,&name,&id,&provider,max)}
                else{store.prepare_tracked_git_sync(&branch,&expected,&name,&id,&provider,max)}.map_err(fail)?;
            match db.execute_json(&request){
                Ok(reply)=>{println!("{reply}");Ok(())}
                Err(rustedduck::version::DurableVersionError::Json(e))=>{println!("{}",e.error_json());Err(io::Error::other("Git publication rejected"))}
                Err(_)=>Err(io::Error::other("Git publication failed; reopen before retry")),
            }
        }
        "unified"=>{
            let mut db=UnifiedDatabase::open(dir,UnifiedLimits::default()).map_err(|_|io::Error::other("unified store open failed"))?;
            let revision=db.revision().map_err(|_|io::Error::other("unified revision failed"))?;
            let store=db.read_knowledge().map_err(|_|io::Error::other("knowledge read failed"))?;
            let request=if let Some(url)=url.as_deref(){store.prepare_remote_git_sync(&branch,&expected,&name,&id,&provider,url,max)}
                else if retain{store.prepare_retained_git_sync(&branch,&expected,&name,&id,&provider,max)}
                else{store.prepare_tracked_git_sync(&branch,&expected,&name,&id,&provider,max)}.map_err(fail)?;
            match db.execute(revision,&[UnifiedCommand::Knowledge(&request)]){
                Ok(receipt)=>{
                    if let [UnifiedReply::Knowledge(reply)]=receipt.replies.as_slice(){println!("{reply}");Ok(())}
                    else{Err(io::Error::other("unexpected Git publication receipt"))}
                }
                Err(e)=>{println!("{}",e.error_json());Err(io::Error::other("Git publication failed"))}
            }
        }
        _=>Err(invalid_cli(USAGE)),
    }
}

#[cfg(unix)]
fn retain_blob_cli(mut args:impl Iterator<Item=std::ffi::OsString>)->io::Result<()>{
    use rustedduck::version::{DurableVersionStore,DurableVersionLimits,UnifiedDatabase,UnifiedLimits,LocalBlobProvider};
    const USAGE:&str="usage: rustedduck --retain-blob memory|unified DIRECTORY COMMIT NAME PROVIDER SOURCE_ROOT RETAINED_ROOT MAX_BYTES";
    fn next_text(args:&mut impl Iterator<Item=std::ffi::OsString>)->io::Result<String>{
        args.next().and_then(|v|v.into_string().ok()).ok_or_else(||invalid_cli(USAGE))
    }
    let mode=next_text(&mut args)?;
    let dir=args.next().map(PathBuf::from).ok_or_else(||invalid_cli(USAGE))?;
    let at=next_text(&mut args)?;let name=next_text(&mut args)?;let id=next_text(&mut args)?;
    let source=args.next().map(PathBuf::from).ok_or_else(||invalid_cli(USAGE))?;
    let target=args.next().map(PathBuf::from).ok_or_else(||invalid_cli(USAGE))?;
    let max=next_text(&mut args)?.parse::<u64>().map_err(|_|invalid_cli("invalid byte limit"))?;
    if args.next().is_some(){return Err(invalid_cli(USAGE));}
    let fail=|e:rustedduck::version::ExternalVerifyError|{
        println!("{{\"ok\":false,\"error\":\"{}\"}}",e.code());io::Error::other("BLOB retention failed")
    };
    let source=LocalBlobProvider::new(source).map_err(fail)?;
    let target=LocalBlobProvider::new(target).map_err(fail)?;
    let result=match mode.as_str(){
        "memory"=>{
            let db=DurableVersionStore::open(dir,DurableVersionLimits::default()).map_err(|_|io::Error::other("memory store open failed"))?;
            db.store().map_err(|_|io::Error::other("memory store read failed"))?
                .retain_external_blob_at_id(&at,&name,&id,&source,&target,max)
        }
        "unified"=>{
            let db=UnifiedDatabase::open(dir,UnifiedLimits::default()).map_err(|_|io::Error::other("unified store open failed"))?;
            db.read_knowledge().map_err(|_|io::Error::other("knowledge read failed"))?
                .retain_external_blob_at_id(&at,&name,&id,&source,&target,max)
        }
        _=>return Err(invalid_cli(USAGE)),
    };
    let result=result.map_err(fail)?;
    println!("{{\"ok\":true,\"status\":\"retained\",\"bytes\":{}}}",result.bytes);Ok(())
}

#[cfg(unix)]
fn retain_git_cli(mut args:impl Iterator<Item=std::ffi::OsString>)->io::Result<()>{
    use rustedduck::version::{DurableVersionStore,DurableVersionLimits,UnifiedDatabase,UnifiedLimits,LocalGitProvider};
    const USAGE:&str="usage: rustedduck --retain-git memory|unified DIRECTORY COMMIT NAME PROVIDER GIT_DIR MAX_BYTES";
    fn next_text(args:&mut impl Iterator<Item=std::ffi::OsString>)->io::Result<String>{
        args.next().and_then(|v|v.into_string().ok()).ok_or_else(||invalid_cli(USAGE))
    }
    let mode=next_text(&mut args)?;
    let dir=args.next().map(PathBuf::from).ok_or_else(||invalid_cli(USAGE))?;
    let at=next_text(&mut args)?;let name=next_text(&mut args)?;let id=next_text(&mut args)?;
    let path=args.next().map(PathBuf::from).ok_or_else(||invalid_cli(USAGE))?;
    let max=next_text(&mut args)?.parse::<u64>().map_err(|_|invalid_cli("invalid byte limit"))?;
    if args.next().is_some(){return Err(invalid_cli(USAGE));}
    let fail=|e:rustedduck::version::ExternalVerifyError|{
        println!("{{\"ok\":false,\"error\":\"{}\"}}",e.code());io::Error::other("Git retention failed")
    };
    let provider=LocalGitProvider::new(path).map_err(fail)?;
    let result=match mode.as_str(){
        "memory"=>{
            let db=DurableVersionStore::open(dir,DurableVersionLimits::default()).map_err(|_|io::Error::other("memory store open failed"))?;
            db.store().map_err(|_|io::Error::other("memory store read failed"))?
                .retain_external_git_at_id(&at,&name,&id,&provider,max)
        }
        "unified"=>{
            let db=UnifiedDatabase::open(dir,UnifiedLimits::default()).map_err(|_|io::Error::other("unified store open failed"))?;
            db.read_knowledge().map_err(|_|io::Error::other("knowledge read failed"))?
                .retain_external_git_at_id(&at,&name,&id,&provider,max)
        }
        _=>return Err(invalid_cli(USAGE)),
    };
    let name=result.map_err(fail)?;
    println!("{{\"ok\":true,\"status\":\"retained\",\"git_ref\":\"{name}\"}}");Ok(())
}

#[cfg(unix)]
fn verify_external_cli(mut args:impl Iterator<Item=std::ffi::OsString>)->io::Result<()>{
    use rustedduck::version::{DurableVersionStore,DurableVersionLimits,UnifiedDatabase,UnifiedLimits,
        ExternalProviders,LocalBlobProvider,LocalGitProvider};
    const USAGE:&str="usage: rustedduck --verify-external memory|unified DIRECTORY COMMIT NAME PROVIDER git|gitoxide|blob PATH MAX_BYTES";
    fn next_text(args:&mut impl Iterator<Item=std::ffi::OsString>)->io::Result<String>{
        args.next().and_then(|v|v.into_string().ok()).ok_or_else(||invalid_cli(USAGE))
    }
    let mode=next_text(&mut args)?;
    let dir=args.next().map(PathBuf::from).ok_or_else(||invalid_cli(USAGE))?;
    let at=next_text(&mut args)?;
    // Reuse the existing strict commit-ID parsing via the historical query.
    if at.is_empty() || (at.len()>1 && at.starts_with('0')) || !at.bytes().all(|b|b.is_ascii_digit()){
        return Err(invalid_cli("invalid commit ID"));
    }
    let name=next_text(&mut args)?;
    let provider=next_text(&mut args)?;
    let kind=next_text(&mut args)?;
    let path=args.next().map(PathBuf::from).ok_or_else(||invalid_cli(USAGE))?;
    let max=next_text(&mut args)?.parse::<u64>().map_err(|_|invalid_cli("invalid byte limit"))?;
    if args.next().is_some(){return Err(invalid_cli(USAGE));}
    let mut registry=ExternalProviders::new();
    let bound=match kind.as_str(){
        "git"=>LocalGitProvider::new(path).and_then(|p|registry.register(&provider,p)),
        #[cfg(feature="gitoxide")]
        "gitoxide"=>rustedduck::version::GitoxideProvider::new(path).and_then(|p|registry.register(&provider,p)),
        "blob"=>LocalBlobProvider::new(path).and_then(|p|registry.register(&provider,p)),
        _=>return Err(invalid_cli(USAGE)),
    };
    if let Err(e)=bound{
        println!("{{\"ok\":false,\"error\":\"{}\"}}",e.code());
        return Err(io::Error::other("external provider binding failed"));
    }
    let checked=match mode.as_str(){
        "memory"=>{
            let db=DurableVersionStore::open(dir,DurableVersionLimits::default()).map_err(|_|io::Error::other("memory store open failed"))?;
            db.store().map_err(|_|io::Error::other("memory store read failed"))?
                .verify_external_ref_at_id(&at,&name,&registry,max)
        }
        "unified"=>{
            let db=UnifiedDatabase::open(dir,UnifiedLimits::default()).map_err(|_|io::Error::other("unified store open failed"))?;
            db.read_knowledge().map_err(|_|io::Error::other("knowledge read failed"))?
                .verify_external_ref_at_id(&at,&name,&registry,max)
        }
        _=>return Err(invalid_cli(USAGE)),
    };
    match checked{
        Ok(r)=>{println!("{{\"ok\":true,\"status\":\"hash_match\",\"bytes\":{}}}",r.bytes);Ok(())}
        Err(e)=>{println!("{{\"ok\":false,\"error\":\"{}\"}}",e.code());Err(io::Error::other("external verification failed"))}
    }
}

#[derive(Clone)]
struct ShellOutput {
    separator: String,
    row_separator: String,
    render: &'static str,
    insert_table: String,
    widths: Vec<i32>,
    max_rows: Option<usize>,
    max_width: usize,
    columnwise: bool,
    decimal_sep: String,
    thousand_sep: String,
    changes: bool,
    header: bool,
    csv: bool,
    json: Option<bool>,
    trash: bool,
    null: Option<String>,
    quiet_status: bool,
}
impl Default for ShellOutput {
    fn default() -> Self {
        Self { separator: "\t".into(), row_separator: "\n".into(), render: "delimited", insert_table: "table".into(), widths: Vec::new(), max_rows: Some(40), max_width: 0, columnwise: false, decimal_sep: ".".into(), thousand_sep: String::new(), changes: false, header: true, csv: false, json: None, trash: false, null: None, quiet_status: false }
    }
}
impl ShellOutput {
    fn null_text(&self) -> &str {
        self.null.as_deref().unwrap_or(if self.csv { "" } else { "NULL" })
    }
    fn mode(&mut self, separator: &str, csv: bool) {
        self.separator = separator.into();
        self.row_separator = "\n".into();
        self.render = "delimited";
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
            "tcl" => {self.mode(" ",false);self.render="tcl";}
            "duckbox" => {self.mode("|",false);self.render="duckbox";}
            "ascii" => {self.mode("\x1f",false);self.row_separator="\x1e".into();self.render="ascii";}
            "line" | "markdown" | "html" | "latex" | "quote" | "insert" | "column" | "table" | "box" => {
                self.mode("|",false);
                self.render=match mode{
                    "line"=>"line","markdown"=>"markdown","html"=>"html","latex"=>"latex",
                    "quote"=>"quote","insert"=>"insert","column"=>"column","table"=>"table",_=>"box",
                };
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
        if self.render!="delimited"{return self.render;}
        match self.json {
            Some(true) => "jsonlines",
            Some(false) => "json",
            None if self.trash => "trash",
            None if self.csv => "csv",
            None if self.separator == "|" => "list",
            None => "tabs",
        }
    }
    fn cell(&self, out: &mut impl Write, cell: &str, force_quote: bool) -> io::Result<()> {
        if self.csv && (force_quote || cell.contains('"') || cell.contains('\r') || cell.contains('\n')
            || cell.contains(self.separator.as_str())) {
            write!(out, "\"{}\"", cell.replace('"', "\"\""))
        } else {
            write!(out, "{cell}")
        }
    }
    fn row(&self, out: &mut impl Write, cells: &[String]) -> io::Result<()> {
        for (i, cell) in cells.iter().enumerate() {
            if i != 0 { write!(out, "{}", self.separator)?; }
            self.cell(out, cell, false)?;
        }
        write!(out,"{}",self.row_separator)
    }
    fn value_row(&self, out: &mut impl Write, row: Vec<Value>) -> io::Result<()> {
        for (i, value) in row.into_iter().enumerate() {
            if i != 0 { write!(out, "{}", self.separator)?; }
            let is_null = matches!(&value, Value::Null);
            let cell = if self.csv { shell_transport_cell(value,self.null_text())? }
                else { shell_cell(value,self.null_text()) };
            // The CSV importer distinguishes an unquoted empty field (NULL)
            // from a quoted empty field (a real zero-length value).
            self.cell(out, &cell, !is_null && (cell.is_empty() || cell==self.null_text()))?;
        }
        write!(out,"{}",self.row_separator)
    }
}

const SHELL_HELP:&str=".mode ascii|box|column|csv|duckbox|html|insert|json|jsonlines|latex|line|list|markdown|quote|table|tabs|tcl|trash\n.maxrows COUNT\n.maxwidth COUNT\n.last\n.columns\n.rows\n.width N...\n.changes on|off\n.cd DIRECTORY\n.about\n.headers on|off\n.bail on|off\n.separator COL [ROW]\n.nullvalue TEXT\n.read FILE\n.print TEXT\n.echo on|off\n.timer on|off [DIGITS]\n.output FILE|stdout\n.once FILE\n.show\n.tables [LIKE]\n.indexes [LIKE]\n.schema [LIKE]\n.dump [LIKE...]\n.open [FILE]\n.databases\n.version\n.import [--csv|--ascii] [--skip N] FILE TABLE\n.schemas\n.checkpoint\n.compact\n.quit\n.exit [CODE]\n.help [PATTERN]\n.history [COUNT]\n.prompt MAIN [CONTINUE]\n.singleline\n.multiline\n.startup_text none|version|all\n.safe_mode\n.shell COMMAND\n.system COMMAND\n.sh COMMAND\n.decimal_sep SEP\n.thousand_sep SEP";

fn invalid_cli(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, message.into())
}

const SQL_USAGE: &str = "usage: rustedduck [database-file|:memory:] [options]\n\
    -c SQL, -s SQL   Execute SQL and exit (repeatable)\n\
    -cmd SQL        Execute SQL before reading stdin\n\
    -batch          Read a semicolon-separated SQL script from stdin\n\
    -interactive    Force interactive input\n\
    -safe           Disable external shell commands\n\
    -init FILE, -no-init  Control startup SQL\n\
    -no-stdin       Exit after command options\n\
    -bail           Stop on first SQL error\n\
    -csv, -tabs, -list, -json, -jsonlines, -trash   Output format\n\
    -header, -noheader  Toggle column names\n\
    -separator TEXT, -nullvalue TEXT\n\
    -version, -help\n\
    --memory DIRECTORY | --unified DIRECTORY\n\
    --verify-external memory|unified DIRECTORY COMMIT NAME PROVIDER git|gitoxide|blob PATH MAX_BYTES\n\
    --sync-git memory|unified DIRECTORY BRANCH EXPECTED NAME PROVIDER GIT_DIR MAX_BYTES\n\
    --sync-git-retained memory|unified DIRECTORY BRANCH EXPECTED NAME PROVIDER GIT_DIR MAX_BYTES\n\
    --retain-git memory|unified DIRECTORY COMMIT NAME PROVIDER GIT_DIR MAX_BYTES\n\
    --sync-git-remote memory|unified DIRECTORY BRANCH EXPECTED NAME PROVIDER GIT_DIR MAX_BYTES REMOTE\n\
    --retain-blob memory|unified DIRECTORY COMMIT NAME PROVIDER SOURCE_ROOT RETAINED_ROOT MAX_BYTES";

enum ShellAction {
    Command(String),
    Mode(String),
    Header(bool),
    Separator(String),
    Null(String),
    Bail,
}
struct ShellState {
    output: ShellOutput,
    bail: bool,
    quit: bool,
    failed: bool,
    path: Option<PathBuf>,
    echo: bool,
    timer: bool,
    timer_digits: usize,
    singleline: bool,
    prompt: String,
    continuation: String,
    startup_text: String,
    exit_code: Option<u8>,
    safe_mode: bool,
    interactive_history: bool,
    history: std::collections::VecDeque<String>,
    history_bytes: usize,
    last: Option<DuckboxResult>,
    redirected: Option<std::fs::File>,
    once: Option<std::fs::File>,
}

impl Default for ShellState{
    fn default()->Self{
        Self{
            output:ShellOutput::default(),bail:false,quit:false,failed:false,path:None,
            echo:false,timer:false,timer_digits:3,singleline:false,prompt:"D ".into(),continuation:"  ".into(),
            startup_text:"all".into(),exit_code:None,safe_mode:false,interactive_history:false,
            history:std::collections::VecDeque::new(),history_bytes:0,
            last:None,redirected:None,once:None,
        }
    }
}
impl ShellState{
    fn remember(&mut self,statement:&str){
        const MAX_BYTES:usize=1024*1024;
        const MAX_ENTRIES:usize=1000;
        if !self.interactive_history{return;}
        let statement=statement.trim();
        if statement.is_empty()||statement.len()>MAX_BYTES{return;}
        while self.history.len()>=MAX_ENTRIES||self.history_bytes+statement.len()>MAX_BYTES{
            if let Some(old)=self.history.pop_front(){self.history_bytes-=old.len();}else{break;}
        }
        self.history_bytes+=statement.len();self.history.push_back(statement.into());
    }
}

fn sql_cli(mut args: impl Iterator<Item=std::ffi::OsString>) -> io::Result<()> {
    let mut path = None;
    use std::io::IsTerminal;
    let mut actions = Vec::new();
    let mut init:Option<PathBuf>=None;
    let mut no_init=false;
    let mut safe_mode=false;
    let (mut batch, mut no_stdin, mut positional) = (false, false, false);
    let mut interactive_override=None;
    let mut explicit_format=false;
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
            Some("-batch") => {batch=true;interactive_override=Some(false);}
            Some("-interactive") => {batch=false;interactive_override=Some(true);}
            Some("-no-init") => no_init=true,
            Some("-safe") => safe_mode=true,
            Some("-init") => {
                let file=args.next().ok_or_else(||invalid_cli("missing -init file"))?;
                init=Some(PathBuf::from(file));no_init=false;
            },
            Some("-no-stdin") => no_stdin = true,
            Some("-bail") => actions.push(ShellAction::Bail),
            Some(mode @ ("-csv" | "-tabs" | "-list" | "-json" | "-jsonlines" | "-trash" | "-ascii" | "-line" | "-markdown" | "-html" | "-latex" | "-quote" | "-column" | "-table" | "-box" | "-duckbox" | "-tcl")) =>
                {explicit_format=true;actions.push(ShellAction::Mode(mode[1..].into()));}
            Some("-header") => actions.push(ShellAction::Header(true)),
            Some("-noheader") => actions.push(ShellAction::Header(false)),
            Some(v) if v.starts_with('-') => return Err(invalid_cli(format!("unsupported option {v}"))),
            _ => {
                if path.is_some(){
                    let sql=arg.into_string().map_err(|_|invalid_cli("positional SQL requires UTF-8"))?;
                    if actions.iter().any(|a|matches!(a,ShellAction::Command(_))){
                        return Err(invalid_cli("only one positional SQL argument is supported"));
                    }
                    actions.push(ShellAction::Command(sql));no_stdin=true;
                }else{path=Some(PathBuf::from(arg));}
            }
        }
    }
    if path.as_deref()==Some(std::path::Path::new(":memory:")){path=None;}
    let interactive=interactive_override.unwrap_or_else(||io::stdin().is_terminal()&&io::stdout().is_terminal())&&!batch&&!no_stdin;
    let mut database = match path.as_deref() {
        Some(p) if p != std::path::Path::new(":memory:") => MvccDatabase::open(p, Limits::default())
            .map_err(|e| io::Error::other(format!("{e:?}")))?,
        _ => MvccDatabase::default(),
    };
    let mut db = database.connect();
    let mut stdout = io::stdout().lock();
    let mut stderr = io::stderr().lock();
    let mut state = ShellState { path, safe_mode, ..ShellState::default() };
    if interactive&&!explicit_format{state.output.set_mode("duckbox")?;}
    // An explicit -init is always loaded; the normal startup file is optional.
    // Machine-facing --memory and --unified bypass this SQL shell completely.
    if !no_init&&!state.safe_mode{
        let startup=init.or_else(||std::env::var_os("HOME").or_else(||std::env::var_os("USERPROFILE"))
            .map(|home|PathBuf::from(home).join(".duckdbrc")).filter(|p|p.is_file()));
        if let Some(file)=startup{
            let script=read_shell_script(std::fs::File::open(file)?)?;
            run_shell_script(&mut database,&mut db,&mut state,&script,&mut stdout,&mut stderr,0)?;
        }
    }
    for action in actions {
        if state.quit { break; }
        match action {
            ShellAction::Command(sql) =>
                run_shell_script(&mut database, &mut db, &mut state, &sql, &mut stdout, &mut stderr, 0)?,
            ShellAction::Mode(mode) => state.output.set_mode(&mode)?,
            ShellAction::Header(v) => state.output.header = v,
            ShellAction::Separator(v) => state.output.separator = v,
            ShellAction::Null(v) => state.output.null = Some(v),
            ShellAction::Bail => state.bail = true,
        }
    }
    if !no_stdin && !state.quit {
        let stdin=io::stdin();
        if !interactive {
            let script=read_shell_script(stdin.lock())?;
            run_shell_script(&mut database,&mut db,&mut state,&script,&mut stdout,&mut stderr,0)?;
        }else{
            if state.startup_text!="none"{
                writeln!(stdout,"RustedDuck {}",env!("CARGO_PKG_VERSION"))?;
                if state.startup_text=="all"{writeln!(stdout,"Enter .help for usage hints.")?;}
            }
            state.interactive_history=true;
            run_interactive(&mut database,&mut db,&mut state,&mut stdin.lock(),&mut stdout,&mut stderr)?;
        }
    }
    stdout.flush()?;stderr.flush()?;
    if let Some(code)=state.exit_code{
        // Drop the database and connection before returning an explicit exit code.
        drop(state);drop(db);drop(database);drop(stdout);drop(stderr);
        if code!=0{std::process::exit(i32::from(code));}
        return Ok(());
    }
    if state.failed { return Err(io::Error::other("one or more SQL statements failed")); }
    Ok(())
}

fn run_interactive(database:&mut MvccDatabase,db:&mut rustedduck::database::SqlConnection,
    state:&mut ShellState,input:&mut impl BufRead,out:&mut impl Write,err:&mut impl Write)->io::Result<()>{
    const MAX_PENDING:usize=1024*1024;
    let mut pending=String::new();
    while !state.quit{
        write!(out,"{}",if pending.trim().is_empty(){&state.prompt}else{&state.continuation})?;
        out.flush()?;
        // Limit bytes before allocation, including a single oversized line.
        // On overflow stop the session: an unparsed suffix must not execute
        // as a new SQL statement after the rejected prefix.
        let remaining=MAX_PENDING-pending.len();
        let mut line=Vec::new();
        let mut bounded=std::io::Read::take(&mut *input,(remaining+1) as u64);
        if bounded.read_until(b'\n',&mut line)?==0{
            if !pending.trim().is_empty(){run_shell_script(database,db,state,&pending,out,err,0)?;}
            break;
        }
        if line.len()>remaining{
            state.failed=true;writeln!(err,"ERROR interactive SQL input exceeds 1 MiB")?;
            return Err(invalid_cli("interactive SQL input exceeds 1 MiB"));
        }
        let line=std::str::from_utf8(&line).map_err(|_|invalid_cli("interactive SQL input requires UTF-8"))?;
        pending.push_str(line);
        let consumed=if state.singleline{pending.len()}else{split_shell_prefix(&pending,false).1};
        if consumed!=0{
            run_shell_script(database,db,state,&pending[..consumed],out,err,0)?;
            pending.drain(..consumed);
        }
    }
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

// Delimited input follows RFC 4180 quoting in CSV mode. Unquoted empty
// cells denote NULL; quoted empty strings remain empty. Strict row width
// and complete preflight prevent silently truncated imports.
fn parse_delimited(text:&str,separator:&str,csv:bool,null_marker:&str)->io::Result<Vec<Vec<Option<String>>>>{
    validate_separator(separator)?;
    let mut chars=text.chars().peekable();
    let sep=separator.chars().collect::<Vec<_>>();
    if sep.len()!=1{return Err(invalid_cli("import requires a single-character separator"));}
    let sep=sep[0];
    if csv&&sep=='"'{return Err(invalid_cli("CSV separator cannot be a quote"));}
    if csv&&(null_marker.contains(sep)||null_marker.contains('"')||null_marker.contains('\r')||null_marker.contains('\n')){
        return Err(invalid_cli("CSV NULL marker must be an unquoted field"));
    }
    // ASCII mode pairs the unit separator with the record separator.
    // CR and LF are ordinary field data in this mode.
    let ascii=!csv&&sep=='\x1f';
    if ascii&&(null_marker.contains('\x1f')||null_marker.contains('\x1e')){
        return Err(invalid_cli("ASCII NULL marker contains a field or record separator"));
    }
    let mut rows=Vec::new();let mut row=Vec::new();let mut field=String::new();
    let (mut quoted,mut inside,mut closed,mut touched)=(false,false,false,false);
    let finish=|row:&mut Vec<Option<String>>,field:&mut String,quoted:bool|{
        let value=std::mem::take(field);
        row.push(if value==null_marker&&!quoted{None}else{Some(value)});
    };
    while let Some(c)=chars.next(){
        touched=true;
        if inside{
            if c=='"'{
                if chars.peek()==Some(&'"'){chars.next();field.push('"');}
                else{inside=false;closed=true;}
            }else{field.push(c);}
            continue;
        }
        if c==sep{
            finish(&mut row,&mut field,quoted);quoted=false;closed=false;
        }else if (ascii&&c=='\x1e')||(!ascii&&matches!(c,'\r'|'\n')){
            if !ascii&&c=='\r'&&chars.peek()==Some(&'\n'){chars.next();}
            finish(&mut row,&mut field,quoted);rows.push(std::mem::take(&mut row));
            quoted=false;closed=false;touched=false;
        }else if closed{return Err(invalid_cli("unexpected character after closing CSV quote"));}
        else if csv&&c=='"'{
            if !field.is_empty(){return Err(invalid_cli("quote inside unquoted CSV field"));}
            quoted=true;inside=true;
        }else{field.push(c);}
    }
    if inside{return Err(invalid_cli("unterminated CSV field"));}
    if touched||!row.is_empty(){finish(&mut row,&mut field,quoted);rows.push(row);}
    Ok(rows)
}

fn import_delimited(db:&mut rustedduck::database::SqlConnection,text:&str,table:&str,
    separator:&str,csv:bool,skip:usize,null_marker:&str)->io::Result<usize>{
    use rustedduck::types::LogicalType as T;
    if db.in_transaction(){return Err(invalid_cli(".import requires an autocommit connection"));}
    let quote=|s:&str|format!("\"{}\"",s.replace('"',"\"\""));
    // The target is an identifier, not arbitrary SQL. Support one optional
    // schema component; dots within a quoted name are not interpreted.
    let target=table.split('.').map(quote).collect::<Vec<_>>();
    if target.is_empty()||target.len()>2||table.split('.').any(str::is_empty){
        return Err(invalid_cli("invalid import table name"));
    }
    let target=target.join(".");
    let mut rows=parse_delimited(text.strip_prefix('\u{feff}').unwrap_or(text),separator,csv,null_marker)?;
    if skip>rows.len(){return Err(invalid_cli("import skip exceeds record count"));}
    rows.drain(..skip);
    let count=rows.len();
    let map_error=|e:rustedduck::database::DatabaseError|io::Error::other(format!("{e:?}"));
    // Bind the target schema inside the same snapshot used for every insert.
    // A concurrent DROP/CREATE or ALTER must not reinterpret prebound fields.
    db.begin().map_err(map_error)?;
    let result=(||->io::Result<()>{
        let (types,_)=db.execute_typed(&format!("SELECT * FROM {target} LIMIT 0")).map_err(map_error)?;
        for (i,row) in rows.into_iter().enumerate(){
            if row.len()!=types.len(){return Err(invalid_cli(format!("record {} has {} fields; expected {}",i+skip+1,row.len(),types.len())));}
            let mut values=Vec::with_capacity(row.len());
            for (value,ty) in row.into_iter().zip(types.iter().copied()){
                let Some(v)=value else{values.push("NULL".into());continue;};
                let literal=match ty{
                    T::Boolean=>match v.trim().to_ascii_lowercase().as_str(){
                        "true"|"1"=>"1".into(),"false"|"0"=>"0".into(),
                        _=>return Err(invalid_cli("invalid boolean field")),
                    },
                    T::TinyInt|T::SmallInt|T::Integer|T::BigInt|T::HugeInt=>
                        v.trim().parse::<i128>().map_err(|_|invalid_cli("invalid signed integer field"))?.to_string(),
                    T::UTinyInt|T::USmallInt|T::UInteger|T::UBigInt|T::UHugeInt=>
                        v.trim().parse::<u128>().map_err(|_|invalid_cli("invalid unsigned integer field"))?.to_string(),
                    _=>format!("'{}'",v.replace('\'',"''")),
                };
                values.push(literal);
            }
            db.execute(&format!("INSERT INTO {target} VALUES ({})",values.join(","))).map_err(map_error)?;
        }
        db.commit().map_err(map_error)
    })();
    if let Err(e)=result{
        if db.in_transaction(){db.rollback().map_err(map_error)?;}
        return Err(e);
    }
    Ok(count)
}

// Guard shell-side external access after resolving command abbreviations.
// This is not a process sandbox; SQL-side external access requires its own engine policy.
fn shell_external_command(command:&str)->bool{
    matches!(command,".cd"|".excel"|".import"|".log"|".once"|".open"|".output"|".read"|".sh"|".shell"|".system"|".edit"|".web"|".pager"|".load_native"|".extension_info")
}
fn run_host_shell(raw:&str)->io::Result<std::process::ExitStatus>{
    // Only an explicit local .shell/.system command reaches the OS shell.
    // SQL values and query results never become command arguments.
    #[cfg(windows)]
    {std::process::Command::new("cmd.exe").args(["/D","/S","/C",raw]).status()}
    #[cfg(not(windows))]
    {std::process::Command::new("/bin/sh").args(["-c",raw]).status()}
}
fn run_dot(database: &mut MvccDatabase, db: &mut rustedduck::database::SqlConnection,
    state: &mut ShellState, command: &str, out: &mut impl Write, err: &mut impl Write,
    depth: usize) -> io::Result<()> {
    let mut args = dot_arguments(command)?;
    if let Some(command)=args.first_mut(){
        if command!=".header"{
            let candidates=SHELL_HELP.lines().filter_map(|line|line.split_whitespace().next()).collect::<Vec<_>>();
            if !candidates.contains(&command.as_str()){
                let mut matching=candidates.into_iter().filter(|c|c.starts_with(command.as_str()));
                if let Some(candidate)=matching.next(){
                    if matching.next().is_none(){*command=candidate.into();}
                }
            }
        }
    }
    if args.first().is_some_and(|s|s==".mode")&&args.len()>=2{
        const MODES:&[&str]=&["ascii","box","column","csv","duckbox","html","insert","json","jsonlines","latex","line","list","markdown","quote","table","tabs","tcl","trash"];
        if !MODES.contains(&args[1].as_str()){
            let mut matching=MODES.iter().copied().filter(|m|m.starts_with(&args[1]));
            if let Some(mode)=matching.next(){if matching.next().is_none(){args[1]=mode.into();}}
        }
    }
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    if state.safe_mode && args.first().is_some_and(|c|shell_external_command(c)){
        return Err(io::Error::new(io::ErrorKind::PermissionDenied,"external shell command disabled in safe mode"));
    }
    if !matches!(args.first().copied(),Some(".history")){
        state.remember(command);
    }
    match args.as_slice() {
        [".quit" | ".exit"] => state.quit = true,
        [".exit", code] => {
            state.exit_code=Some(code.parse::<u8>().map_err(|_|invalid_cli("exit code must be 0..255"))?);
            state.quit=true;
        }
        [".safe_mode"] => {
            state.safe_mode=true;
            state.redirected=None;state.once=None;
        }
        [".shell" | ".system" | ".sh", ..] => {
            let raw=command.trim().split_once(char::is_whitespace).map(|(_,tail)|tail.trim())
                .filter(|tail|!tail.is_empty()).ok_or_else(||invalid_cli("missing system command"))?;
            let status=run_host_shell(raw)?;
            if !status.success(){return Err(io::Error::other(format!("system command exited with {status}")));}
        }
        [".decimal_sep",sep]=>{
            if sep.chars().count()!=1{return Err(invalid_cli("decimal separator must be one character"));}
            if sep.chars().any(|c|c.is_control()||c.is_ascii_digit()){return Err(invalid_cli("invalid decimal separator"));}
            state.output.decimal_sep=(*sep).into();
        }
        [".thousand_sep",sep]=>{
            if sep.chars().count()>1||sep.chars().any(|c|c.is_control()||c.is_ascii_digit()){return Err(invalid_cli("invalid thousand separator"));}
            state.output.thousand_sep=(*sep).into();
        }
        [".singleline"] => state.singleline=true,
        [".multiline"] => state.singleline=false,
        [".prompt", main] | [".prompt", main, _] => {
            state.prompt=(*main).into();
            if let Some(continuation)=args.get(2){state.continuation=(*continuation).into();}
        }
        [".startup_text", mode @ ("none"|"version"|"all")] => state.startup_text=(*mode).into(),
        [".history"] | [".history", _] => {
            let count=if let Some(n)=args.get(1){n.parse::<usize>().map_err(|_|invalid_cli("invalid history count"))?}
                else{state.history.len()};
            let start=state.history.len().saturating_sub(count);
            let mut once=state.once.take();
            let target:&mut dyn Write=if let Some(file)=once.as_mut(){file}
                else if let Some(file)=state.redirected.as_mut(){file}else{out};
            for statement in state.history.iter().skip(start){writeln!(target,"{statement}")?;}
            target.flush()?;
        }
        [".version"] => writeln!(out, "RustedDuck {}", env!("CARGO_PKG_VERSION"))?,
        [".databases"] => writeln!(out, "main: {}", state.path.as_ref()
            .map(|p|p.to_string_lossy()).unwrap_or_else(||":memory:".into()))?,
        [".open"] | [".open", _] => {
            if db.in_transaction() { return Err(invalid_cli("finish or roll back the transaction before .open")); }
            let path = args.get(1).filter(|p| **p != ":memory:").map(|p| PathBuf::from(*p));
            if path.is_some() && path == state.path { return Ok(()); }
            let next = match &path {
                Some(p) => MvccDatabase::open(p, Limits::default()).map_err(|e|io::Error::other(format!("{e:?}")))?,
                None => MvccDatabase::default(),
            };
            *db = next.connect();
            *database = next;
            state.path = path;
            state.last = None;
        }
        [".import", rest @ ..] => {
            let mut separator = state.output.separator.clone();
            let mut csv = state.output.csv;
            let mut skip = 0usize;
            let mut positional = Vec::new();
            let mut i=0;
            while i<rest.len(){
                match rest[i]{
                    "--csv" => {separator=",".into();csv=true;}
                    "--ascii" => {separator="\x1f".into();csv=false;}
                    "--skip" => {
                        i+=1;skip=rest.get(i).ok_or_else(||invalid_cli("missing --skip count"))?
                            .parse().map_err(|_|invalid_cli("invalid --skip count"))?;
                    }
                    v if v.starts_with('-') => return Err(invalid_cli(format!("unsupported import option {v}"))),
                    v=>positional.push(v),
                }
                i+=1;
            }
            if positional.len()!=2 {return Err(invalid_cli("usage: .import [--csv|--ascii] [--skip N] FILE TABLE"));}
            let source=read_shell_script(std::fs::File::open(positional[0])?)?;
            let ascii=!csv&&separator=="\x1f";
            let null_marker=if ascii||csv{state.output.null.as_deref().unwrap_or(if ascii{"NULL"}else{""})}else{""};
            let n=import_delimited(db,&source,positional[1],&separator,csv,skip,null_marker)?;
            if !state.output.quiet_status {writeln!(out,"OK {n}")?;}
        }
        [".mode"] => writeln!(out, "current output mode: {}", state.output.mode_name())?,
        [".mode", mode] => state.output.set_mode(mode)?,
        [".mode", "insert", table] => {
            if table.is_empty() || table.split('.').any(str::is_empty){return Err(invalid_cli("invalid insert target"));}
            state.output.set_mode("insert")?;
            state.output.insert_table=(*table).into();
        }
        [".width", rest @ ..] => {
            let widths=rest.iter().map(|v|v.parse::<i32>().map_err(|_|invalid_cli("invalid column width")))
                .collect::<Result<Vec<_>,_>>()?;
            if widths.len()>256||widths.iter().any(|w|w.unsigned_abs()>4096){return Err(invalid_cli("column width limit"));}
            state.output.widths=widths;
        }
        [".maxrows", n] => {
            let n=n.parse::<i64>().map_err(|_|invalid_cli("invalid row limit"))?;
            state.output.max_rows=match n{
                -1=>None,0..=1_000_000=>Some(n as usize),
                _=>return Err(invalid_cli("maxrows must be -1 or 0..1000000")),
            };
        }
        [".maxwidth", n] => {
            let n=n.parse::<usize>().map_err(|_|invalid_cli("invalid width limit"))?;
            if n>16384{return Err(invalid_cli("maxwidth must be 0..16384"));}
            state.output.max_width=n;
        }
        [".columns"] => state.output.columnwise=true,
        [".rows"] => state.output.columnwise=false,
        [".last"] => {
            let last=state.last.as_ref().ok_or_else(||invalid_cli("no retained query result"))?;
            let mut format=state.output.clone();
            format.max_rows=None;format.max_width=16384;
            let mut once=state.once.take();
            let target:&mut dyn Write=if let Some(file)=once.as_mut(){file}
                else if let Some(file)=state.redirected.as_mut(){file}else{out};
            render_duckbox(&format,target,last)?;
        }
        [".changes", value] => state.output.changes=dot_bool(value)?,
        [".cd", path] => std::env::set_current_dir(path)?,
        [".about"] => writeln!(out,"RustedDuck {}\nNative Rust analytical database (experimental)",env!("CARGO_PKG_VERSION"))?,
        [".headers" | ".header", value] => state.output.header = dot_bool(value)?,
        [".bail", value] => state.bail = dot_bool(value)?,
        [".separator", value] => { validate_separator(value)?; state.output.separator = (*value).into(); }
        [".separator", column, row] => {
            validate_separator(column)?;
            if row.is_empty(){return Err(invalid_cli("row separator must not be empty"));}
            state.output.separator=(*column).into();state.output.row_separator=(*row).into();
        }
        [".nullvalue", value] => state.output.null = Some((*value).into()),
        [".echo", value] => state.echo = dot_bool(value)?,
        [".timer", value] => {state.timer=dot_bool(value)?;state.timer_digits=3;}
        [".timer", value, digits] => {
            let enabled=dot_bool(value)?;
            let digits=digits.parse::<usize>().map_err(|_|invalid_cli("invalid timer precision"))?;
            if digits>9{return Err(invalid_cli("timer precision must be 0..9"));}
            state.timer=enabled;state.timer_digits=digits;
        }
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
        [".help"] | [".help", "-all"] => writeln!(out,"{SHELL_HELP}")?,
        [".help", pattern] | [".help", "-all", pattern] => {
            let pattern=pattern.trim_start_matches('.');
            for line in SHELL_HELP.lines().filter(|line|line.trim_start_matches('.').starts_with(pattern)){
                writeln!(out,"{line}")?;
            }
        },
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

fn run_shell_script(database: &mut MvccDatabase, db: &mut rustedduck::database::SqlConnection,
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
            if depth==0{state.remember(statement);}
            if state.echo { writeln!(err, "{}", statement.trim())?; }
            let started = std::time::Instant::now();
            let mut once = state.once.take();
            let mut target: &mut dyn Write = if let Some(file) = once.as_mut() { file }
                else if let Some(file) = state.redirected.as_mut() { file } else { out };
            let result = run_sql_script_retained(db, statement, &state.output, &mut target, err, state.bail, &mut state.last);
            if state.timer { writeln!(err, "Run Time (s): real {:.*}", state.timer_digits, started.elapsed().as_secs_f64())?; }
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
    split_shell_prefix(script,true).0
}
fn split_shell_prefix(script:&str,finalize:bool)->(Vec<(&str,bool)>,usize){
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
            && script[..i].rsplit(|ch| ch == '\n' || ch == '\r').next().is_some_and(|line| line.trim().is_empty()) {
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
    if finalize{
        if content || depth != 0 || quote != 0 {result.push((&script[start..],false));}
        (result,script.len())
    }else{
        // Comments or whitespace that are complete need not be retained.
        // An open quote/block comment or unterminated statement stays pending.
        let consumed=if !content&&depth==0&&quote==0{script.len()}else{start};
        (result,consumed)
    }
}

fn run_sql_script(db: &mut rustedduck::database::SqlConnection, script: &str,
    format: &ShellOutput, out: &mut impl Write, err: &mut impl Write, bail: bool) -> io::Result<bool> {
    run_sql_script_retained(db,script,format,out,err,bail,&mut None)
}
fn run_sql_script_retained(db: &mut rustedduck::database::SqlConnection, script: &str,
    format: &ShellOutput, out: &mut impl Write, err: &mut impl Write, bail: bool,
    retained:&mut Option<DuckboxResult>) -> io::Result<bool> {
    let mut failed = false;
    for statement in split_sql(script) {
        let executed=if format.render=="duckbox"{db.execute_typed(statement.trim())}
            else{db.execute(statement.trim()).map(|r|(Vec::new(),r))};
        match executed {
            Ok((_,ResultSet::Affected(n))) => {
                if !format.quiet_status || format.changes { writeln!(out, "OK {n}")?; }
            }
            Ok((types,ResultSet::Rows { columns, rows })) => {
                if format.render=="duckbox"{
                    let result=DuckboxResult{types,columns,rows};
                    render_duckbox(format,out,&result)?;
                    *retained=Some(result);
                    continue;
                }
                // A stale Duckbox result must never masquerade as the latest query.
                *retained=None;
                if format.trash { continue; }
                if let Some(lines) = format.json {
                    json_rows(out, &columns, rows, lines)?;
                    continue;
                }
                render_shell_rows(format,out,&columns,rows)?;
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

// Machine-readable delimited transport must use the same domain encoding
// accepted by native INSERT. Human display strings are not reversible.
fn shell_transport_cell(value:Value,null:&str)->io::Result<String>{
    Ok(match value{
        Value::Map(_,_,bytes)=>rustedduck::blob::format(&bytes),
        Value::Nested(schema,bytes)=>{
            use rustedduck::nested::{NestedType as T,NestedValue as V};
            let t=T::decode_schema(schema).map_err(|e|invalid_cli(format!("nested schema: {e:?}")))?;
            let v=t.decode_value(&bytes).map_err(|e|invalid_cli(format!("nested value: {e:?}")))?;
            match (t,v){
                (T::Json,V::Json(s))=>s,
                (T::Enum(labels),V::Enum(i))=>labels.get(i as usize).ok_or_else(||invalid_cli("invalid ENUM index"))?.clone(),
                _=>rustedduck::blob::format(&bytes),
            }
        }
        other=>shell_cell(other,null),
    })
}
fn tcl_element(text:&str)->String{
    if text.is_empty(){return "{}".into();}
    let mut out=String::new();
    for c in text.chars(){
        match c{
            '\n'=>out.push_str(r"\n"),'\r'=>out.push_str(r"\r"),'\t'=>out.push_str(r"\t"),
            '\u{0b}'=>out.push_str(r"\v"),'\u{0c}'=>out.push_str(r"\f"),'\0'=>out.push_str(r"\u0000"),
            c if c.is_control()||c.is_whitespace()||matches!(c,'{'|'}'|'['|']'|'&str)->String{format!("'{}'",text.replace('\'',"''"))}
fn shell_sql_identifier(text:&str)->String{format!("\"{}\"",text.replace('"',"\"\""))}
fn shell_sql_cell(value:Value)->io::Result<String>{
    Ok(match value{
        Value::Null=>"NULL".into(),
        Value::Integer(v)=>v.to_string(),
        Value::Unsigned(v)|Value::Count(v)=>v.to_string(),
        Value::Boolean(v)=>if v{"TRUE".into()}else{"FALSE".into()},
        Value::Decimal(v)=>v.to_string(),
        Value::Float(k)=>{
            let v=Value::Float(k).as_float().expect("floating value");
            if v.is_finite(){format!("{v:e}")}else{shell_sql_quote(&v.to_string())}
        }
        v @ (Value::Map(..)|Value::Nested(..))=>shell_sql_quote(&shell_transport_cell(v,"NULL")?),
        Value::TextList(v)=>{
            let values=v.iter().map(|x|x.as_ref().map_or_else(||"NULL".into(),|s|shell_sql_quote(s))).collect::<Vec<_>>();
            shell_sql_quote(&format!("[{}]",values.join(",")))
        }
        other=>shell_sql_quote(&shell_cell(other,"NULL")),
    })
}
fn shell_html_escape(s:&str)->String{
    s.replace('&',"&amp;").replace('<',"&lt;").replace('>',"&gt;")
        .replace('"',"&quot;").replace('\'',"&#39;")
}
fn shell_markdown_escape(s:&str)->String{
    shell_html_escape(s).replace('\\',"\\\\").replace('|',"\\|").replace('\r',"").replace('\n',"<br>")
}
fn shell_latex_escape(s:&str)->String{
    let mut out=String::new();
    for c in s.chars(){
        match c{
            '\\'=>out.push_str(r"\textbackslash{}"),
            '~'=>out.push_str(r"\textasciitilde{}"),
            '^'=>out.push_str(r"\textasciicircum{}"),
            '\n'|'\r'=>out.push(' '),
            '&'|'%'|'$'|'#'|'_'|'{'|'}'=>{out.push('\\');out.push(c);}
            _=>out.push(c),
        }
    }
    out
}
fn shell_display_cell(s:&str)->String{
    let mut out=String::new();
    for c in s.chars(){
        if c.is_control(){out.extend(c.escape_default());}else{out.push(c);}
    }
    out
}
struct DuckboxResult{
    types:Vec<rustedduck::types::LogicalType>,
    columns:Vec<String>,
    rows:Vec<Vec<Value>>,
}
fn duckbox_type(t:rustedduck::types::LogicalType)->String{
    use rustedduck::types::LogicalType as T;
    use rustedduck::nested::NestedType as N;
    fn nested(t:&N)->String{
        match t{
            N::Scalar(t)=>duckbox_type(*t),
            N::List(t)=>format!("{}[]",nested(t)),
            N::Array(t,n)=>format!("{}[{n}]",nested(t)),
            N::Map(k,v)=>format!("MAP({}, {})",nested(k),nested(v)),
            N::Struct(fields)|N::Union(fields)=>{
                let kind=if matches!(t,N::Struct(_)){"STRUCT"}else{"UNION"};
                let fields=fields.iter().map(|f|format!("{} {}",shell_sql_identifier(&f.name),nested(&f.ty))).collect::<Vec<_>>();
                format!("{kind}({})",fields.join(", "))
            }
            N::Tuple(fields)=>format!("TUPLE({})",fields.iter().map(nested).collect::<Vec<_>>().join(", ")),
            N::Enum(labels)=>format!("ENUM({})",labels.iter().map(|s|shell_sql_quote(s)).collect::<Vec<_>>().join(", ")),
            N::Json=>"JSON".into(),
        }
    }
    match t{
        T::Decimal(d)=>format!("DECIMAL({},{})",d.width(),d.scale()),
        T::DecimalList(d)=>format!("{}[]",duckbox_type(T::Decimal(d))),
        T::DecimalArray(d,n)=>format!("{}[{n}]",duckbox_type(T::Decimal(d))),
        T::BigIntList=>"BIGINT[]".into(),T::BigIntArray(n)=>format!("BIGINT[{n}]"),
        T::UBigIntList=>"UBIGINT[]".into(),T::UBigIntArray(n)=>format!("UBIGINT[{n}]"),
        T::TextList=>"VARCHAR[]".into(),T::TextArray(n)=>format!("VARCHAR[{n}]"),
        T::BoolList=>"BOOLEAN[]".into(),T::BoolArray(n)=>format!("BOOLEAN[{n}]"),
        T::FloatList=>"FLOAT[]".into(),T::FloatArray(n)=>format!("FLOAT[{n}]"),
        T::DoubleList=>"DOUBLE[]".into(),T::DoubleArray(n)=>format!("DOUBLE[{n}]"),
        T::TimestampS=>"TIMESTAMP_S".into(),T::TimestampMs=>"TIMESTAMP_MS".into(),
        T::TimestampNs=>"TIMESTAMP_NS".into(),T::TimestampTz=>"TIMESTAMPTZ".into(),
        T::TimeTz=>"TIMETZ".into(),T::Nested(bytes)=>N::decode_schema(bytes).map(|t|nested(&t)).unwrap_or_else(|_|"NESTED".into()),
        T::Map(_,_)=>"MAP".into(),
        _=>format!("{t:?}").to_ascii_uppercase(),
    }
}
fn duckbox_numeric(t:rustedduck::types::LogicalType)->bool{
    use rustedduck::types::LogicalType as T;
    matches!(t,T::BigInt|T::TinyInt|T::SmallInt|T::Integer|T::UTinyInt|T::USmallInt|T::UInteger|
        T::UBigInt|T::HugeInt|T::UHugeInt|T::Float|T::Double|T::Decimal(_))
}
fn duckbox_clip(s:&str,width:usize)->String{
    if s.chars().count()<=width{return s.to_owned();}
    if width==0{return String::new();}
    s.chars().take(width-1).chain(std::iter::once('…')).collect()
}
fn duckbox_cell(f:&ShellOutput,value:&Value,t:rustedduck::types::LogicalType)->String{
    let cell=shell_cell(value.clone(),f.null_text());
    if !duckbox_numeric(t)||matches!(value,Value::Null){return shell_display_cell(&cell);}
    // Preserve exponent spelling and exact decimal digits: presentation only.
    let (mantissa,exponent)=cell.find(|c|c=='e'||c=='E').map(|i|cell.split_at(i)).unwrap_or((&cell,""));
    let (sign,rest)=if let Some(rest)=mantissa.strip_prefix('-'){("-",rest)}else{("",mantissa)};
    let (integer,fraction)=rest.split_once('.').map(|(i,f)|(i,Some(f))).unwrap_or((rest,None));
    if integer.is_empty()||!integer.bytes().all(|c|c.is_ascii_digit())||fraction.is_some_and(|f|!f.bytes().all(|c|c.is_ascii_digit())){
        return shell_display_cell(&cell);
    }
    let mut out=String::from(sign);
    for (i,c) in integer.chars().enumerate(){
        if i!=0&&(integer.len()-i)%3==0{out.push_str(&f.thousand_sep);}
        out.push(c);
    }
    if let Some(frac)=fraction{out.push_str(&f.decimal_sep);out.push_str(frac);}
    out.push_str(exponent);shell_display_cell(&out)
}
fn render_duckbox(f:&ShellOutput,out:&mut dyn Write,result:&DuckboxResult)->io::Result<()>{
    let count=result.rows.len();let n=result.columns.len();
    if result.types.len()!=n||result.rows.iter().any(|r|r.len()!=n){
        return Err(io::Error::other("Duckbox result/schema mismatch"));
    }
    if n==0{writeln!(out,"0 columns")?;return Ok(());}
    let visible=f.max_rows.unwrap_or(count).min(count);
    let hidden=visible<count;
    let head=if hidden{(visible+1)/2}else{visible};
    let tail=visible-head;
    let mut data=Vec::with_capacity(visible+usize::from(hidden));
    for r in &result.rows[..head]{data.push(Some(r));}
    if hidden{data.push(None);}
    if tail!=0{for r in &result.rows[count-tail..]{data.push(Some(r));}}
    if f.columnwise{
        for (c,name) in result.columns.iter().enumerate(){
            writeln!(out,"{} ({})",shell_display_cell(name),duckbox_type(result.types[c]))?;
            for row in &data{
                match row{
                    Some(row)=>writeln!(out,"  {}",duckbox_cell(f,&row[c],result.types[c]))?,
                    None=>writeln!(out,"  …")?,
                }
            }
        }
        writeln!(out,"{count} rows, {n} columns{}",if hidden{format!(" ({visible} shown)")}else{String::new()})?;
        return out.flush();
    }
    let width=if f.max_width==0{std::env::var("COLUMNS").ok().and_then(|v|v.parse::<usize>().ok()).unwrap_or(120).clamp(20,16384)}
        else{f.max_width.clamp(8,16384)};
    let headers=result.columns.iter().map(|s|shell_display_cell(s)).collect::<Vec<_>>();
    let types=result.types.iter().map(|&t|duckbox_type(t)).collect::<Vec<_>>();
    // Bound the visible column count first; reserve a column for the omission marker.
    let max_columns=((width.saturating_sub(1))/4).max(1);
    let omitted=n>max_columns;
    let shown=if omitted{max_columns.saturating_sub(1)}else{n};
    let mut cells=Vec::with_capacity(data.len());
    for row in data{
        let mut values=(0..shown).map(|c|match row{
            Some(row)=>duckbox_cell(f,&row[c],result.types[c]),
            None=>"…".into(),
        }).collect::<Vec<_>>();
        if omitted{values.push("…".into());}
        cells.push(values);
    }
    let mut heads=headers[..shown].to_vec();let mut kinds=types[..shown].to_vec();
    if omitted{heads.push("…".into());kinds.push(String::new());}
    let mut widths=(0..heads.len()).map(|c|{
        cells.iter().map(|row|row[c].chars().count())
            .chain([heads[c].chars().count(),kinds[c].chars().count(),1]).max().unwrap_or(1)
            .min(width)
    }).collect::<Vec<_>>();
    let available=width.saturating_sub(3*widths.len()+1).max(widths.len());
    // Allocate spare display width fairly without repeatedly scanning long cells.
    let natural=widths.clone();let sum:usize=widths.iter().sum();
    if sum>available{
        widths.fill(1);
        let mut spare=available.saturating_sub(widths.len());
        while spare>0{
            let mut changed=false;
            for (w,&want) in widths.iter_mut().zip(&natural){
                if *w<want&&spare>0{*w+=1;spare-=1;changed=true;}
            }
            if !changed{break;}
        }
    }
    let rule=|out:&mut dyn Write,left:&str,mid:&str,right:&str|->io::Result<()>{
        write!(out,"{left}")?;
        for (i,&w) in widths.iter().enumerate(){
            if i!=0{write!(out,"{mid}")?;}
            write!(out,"{}", "─".repeat(w+2))?;
        }
        writeln!(out,"{right}")
    };
    let row=|out:&mut dyn Write,values:&[String],numeric:bool|->io::Result<()>{
        write!(out,"│")?;
        for (c,(value,&w)) in values.iter().zip(&widths).enumerate(){
            let v=duckbox_clip(value,w);
            if numeric&&c<shown&&duckbox_numeric(result.types[c]){write!(out," {v:>w$} │")?;}
            else{write!(out," {v:<w$} │")?;}
        }
        writeln!(out)
    };
    rule(out,"┌","┬","┐")?;
    row(out,&heads,false)?;row(out,&kinds,false)?;
    rule(out,"├","┼","┤")?;
    for values in &cells{row(out,values,true)?;}
    rule(out,"└","┴","┘")?;
    writeln!(out,"{count} rows, {n} columns{}",if hidden{format!(" ({visible} shown)")}else{String::new()})?;
    out.flush()
}
fn render_shell_rows(f:&ShellOutput,out:&mut impl Write,columns:&[String],rows:Vec<Vec<Value>>)->io::Result<()>{
    if rows.iter().any(|r|r.len()!=columns.len()){return Err(io::Error::other("result row/schema mismatch"));}
    match f.render{
        "tcl"=>{
            if f.header{writeln!(out,"{}",columns.iter().map(|s|tcl_element(s)).collect::<Vec<_>>().join(" "))?;}
            for row in rows{
                writeln!(out,"{}",row.into_iter().map(|v|tcl_element(&shell_cell(v,f.null_text()))).collect::<Vec<_>>().join(" "))?;
            }
        }
        "delimited"=>{
            if f.csv&&(f.null_text().contains(f.separator.as_str())||f.null_text().contains('"')
                ||f.null_text().contains('\r')||f.null_text().contains('\n')){
                return Err(invalid_cli("CSV NULL marker must be an unquoted field"));
            }
            if f.header{f.row(out,columns)?;}
            for row in rows{f.value_row(out,row)?;}
        }
        "ascii"=>{
            // Raw ASCII has no escape syntax. Reject ambiguous fields before
            // writing any bytes instead of inventing an incompatible encoding.
            if f.separator!="\x1f"||f.row_separator!="\x1e"{
                return Err(invalid_cli("ASCII requires unit and record separators"));
            }
            let marker=f.null_text();
            let valid=|s:&str|!s.contains('\x1f')&&!s.contains('\x1e');
            if !valid(marker)||(f.header&&columns.iter().any(|s|!valid(s))){
                return Err(invalid_cli("ASCII field contains a separator"));
            }
            let cells=rows.into_iter().map(|row|{
                row.into_iter().map(|v|{
                    let is_null=matches!(&v,Value::Null);
                    let cell=shell_transport_cell(v,marker)?;
                    if !valid(&cell)||(!is_null&&cell==marker){
                        return Err(invalid_cli("ASCII field is ambiguous; use CSV or a distinct NULL marker"));
                    }
                    Ok(cell)
                }).collect::<io::Result<Vec<_>>>()
            }).collect::<io::Result<Vec<_>>>()?;
            if f.header{f.row(out,columns)?;}
            for row in cells{f.row(out,&row)?;}
        }
        "quote"|"insert"=>{
            let insert=f.render=="insert";
            let name=f.insert_table.split('.').map(shell_sql_identifier).collect::<Vec<_>>().join(".");
            let names=if insert&&f.header{format!(" ({})",columns.iter().map(|s|shell_sql_identifier(s)).collect::<Vec<_>>().join(","))}else{String::new()};
            if !insert&&f.header{writeln!(out,"{}",columns.iter().map(|s|shell_sql_quote(s)).collect::<Vec<_>>().join(","))?;}
            for row in rows{
                let cells=row.into_iter().map(shell_sql_cell).collect::<io::Result<Vec<_>>>()?;
                if insert{writeln!(out,"INSERT INTO {name}{names} VALUES({});",cells.join(","))?;}
                else{writeln!(out,"{}",cells.join(","))?;}
            }
        }
        "line"=>{
            let width=columns.iter().map(|c|c.chars().count()).max().unwrap_or(0);
            for (i,row) in rows.into_iter().enumerate(){
                if i>0{writeln!(out)?;}
                for (column,value) in columns.iter().zip(row){
                    writeln!(out,"{column:>width$} = {}",shell_cell(value,f.null_text()))?;
                }
            }
        }
        "html"=>{
            if f.header{writeln!(out,"<TR>{}</TR>",columns.iter().map(|s|format!("<TH>{}</TH>",shell_html_escape(s))).collect::<Vec<_>>().join(""))?;}
            for row in rows{
                write!(out,"<TR>")?;
                for v in row{write!(out,"<TD>{}</TD>",shell_html_escape(&shell_cell(v,f.null_text())))?;}
                writeln!(out,"</TR>")?;
            }
        }
        "latex"=>{
            writeln!(out,"\\begin{{tabular}}{{{}}}","l".repeat(columns.len()))?;
            if f.header{writeln!(out,"{} \\\\ \\hline",columns.iter().map(|s|shell_latex_escape(s)).collect::<Vec<_>>().join(" & "))?;}
            for row in rows{
                writeln!(out,"{} \\\\",row.into_iter().map(|v|shell_latex_escape(&shell_cell(v,f.null_text()))).collect::<Vec<_>>().join(" & "))?;
            }
            writeln!(out,"\\end{{tabular}}")?;
        }
        "markdown"|"column"|"table"|"box"=>{
            let markdown=f.render=="markdown";
            let clean=|s:&str|if markdown{shell_markdown_escape(s)}else{shell_display_cell(s)};
            let headings=columns.iter().map(|s|clean(s)).collect::<Vec<_>>();
            let cells=rows.into_iter().map(|row|row.into_iter().map(|v|clean(&shell_cell(v,f.null_text()))).collect::<Vec<_>>()).collect::<Vec<_>>();
            let widths=(0..columns.len()).map(|i|{
                let minimum=f.widths.get(i).copied().unwrap_or(0).unsigned_abs() as usize;
                cells.iter().map(|row|row[i].chars().count())
                    .chain(f.header.then(||headings[i].chars().count()))
                    .chain([minimum,if markdown{3}else{1}]).max().unwrap_or(1)
            }).collect::<Vec<_>>();
            let rule=|out:&mut dyn Write,left:&str,mid:&str,right:&str,fill:&str|->io::Result<()>{
                write!(out,"{left}")?;
                for (i,&w) in widths.iter().enumerate(){
                    if i>0{write!(out,"{mid}")?;}
                    write!(out,"{}",fill.repeat(w+2))?;
                }
                writeln!(out,"{right}")
            };
            let boxed=f.render=="box";
            let table=f.render=="table";
            let border=markdown||boxed||table;
            let vertical=if boxed{"│"}else{"|"};
            let render=|out:&mut dyn Write,row:&[String]|->io::Result<()>{
                if border{write!(out,"{vertical}")?;}
                for (i,(value,&width)) in row.iter().zip(&widths).enumerate(){
                    if border{write!(out," ")?;}else if i>0{write!(out,"  ")?;}
                    if f.widths.get(i).copied().unwrap_or(0)<0{write!(out,"{value:>width$}")?;}
                    else{write!(out,"{value:<width$}")?;}
                    if border{write!(out," {vertical}")?;}
                }
                writeln!(out)
            };
            if boxed{rule(out,"┌","┬","┐","─")?;}
            if table{rule(out,"+","+","+","-")?;}
            if f.header||markdown{
                let header=if f.header{headings}else{vec![String::new();columns.len()]};
                render(out,&header)?;
                if markdown{rule(out,"|","|","|","-")?;}
                else if boxed{rule(out,"├","┼","┤","─")?;}
                else if table{rule(out,"+","+","+","-")?;}
                else{writeln!(out,"{}",widths.iter().map(|w|"-".repeat(*w)).collect::<Vec<_>>().join("  "))?;}
            }
            for row in &cells{render(out,row)?;}
            if boxed{rule(out,"└","┴","┘","─")?;}
            if table{rule(out,"+","+","+","-")?;}
        }
        _=>return Err(invalid_cli("unknown render mode")),
    }
    out.flush()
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
                        Value::TextList(items)=>format!("[{}]",items.iter().map(|s|s.as_ref().map_or_else(||"NULL".into(),|s|shell_sql_quote(s))).collect::<Vec<_>>().join(", ")),
    }
}

#[cfg(test)]
mod sql_cli_tests {
    use super::*;
    #[test]
    fn oversized_interactive_input_never_executes_suffix(){
        let mut database=MvccDatabase::default();let mut db=database.connect();
        db.execute("CREATE TABLE t(id INTEGER)").unwrap();
        let mut state=ShellState::default();state.prompt.clear();state.continuation.clear();
        let mut bytes=b"SELECT '".to_vec();
        bytes.extend(std::iter::repeat(b'x').take(1024*1024));
        bytes.extend_from_slice(b"';\nINSERT INTO t VALUES (1);\n");
        let mut input=io::Cursor::new(bytes);
        let(mut out,mut err)=(Vec::new(),Vec::new());
        assert!(run_interactive(&mut database,&mut db,&mut state,&mut input,&mut out,&mut err).is_err());
        assert!(state.failed);
        assert!(input.position()<=1024*1024+1);
        let ResultSet::Rows{rows,..}=db.execute("SELECT id FROM t").unwrap()else{panic!("rows");};
        assert!(rows.is_empty());
    }
    #[test]
    fn tcl_output_and_localized_numbers(){
        assert_eq!(tcl_element(""),"{}");
        assert_eq!(tcl_element("a b{$}\n"),r"a\u0020b\{\$\}\n");
        let mut f=ShellOutput::default();f.thousand_sep=".".into();f.decimal_sep=",".into();
        assert_eq!(duckbox_cell(&f,&Value::Integer(-1234567),rustedduck::types::LogicalType::BigInt),"-1.234.567");
        let mut out=Vec::new();f.set_mode("tcl").unwrap();
        render_shell_rows(&f,&mut out,&["x".into()],vec![vec![Value::Text("a b".into())]]).unwrap();
        assert_eq!(out,b"x\na\\u0020b\n");
    }
    #[test]
    fn safe_mode_is_one_way_and_blocks_abbreviated_external_commands(){
        let mut database=MvccDatabase::default();let mut db=database.connect();
        let mut state=ShellState::default();let(mut out,mut err)=(Vec::new(),Vec::new());
        run_shell_script(&mut database,&mut db,&mut state,
            ".safe_mode\n.out forbidden-output\n.system echo forbidden\nSELECT 1 AS n;",&mut out,&mut err,0).unwrap();
        assert!(state.safe_mode);assert!(state.failed);
        assert!(state.redirected.is_none());
        assert_eq!(String::from_utf8_lossy(&err).matches("disabled in safe mode").count(),2);
    }
    #[test]
    fn interactive_input_preserves_multiline_sql_and_history(){
        let mut database=MvccDatabase::default();let mut db=database.connect();
        let mut state=ShellState::default();state.interactive_history=true;
        state.output.set_mode("jsonlines").unwrap();
        state.prompt.clear();state.continuation.clear();
        let mut input=io::Cursor::new(b"SELECT\n  1 AS n;\nSELECT 'a;\nb' AS s;\n.singleline\nSELECT 3 AS n\n.history 1\n.quit\n");
        let (mut out,mut err)=(Vec::new(),Vec::new());
        run_interactive(&mut database,&mut db,&mut state,&mut input,&mut out,&mut err).unwrap();
        let output=String::from_utf8(out).unwrap();
        assert!(output.contains("{\"n\":1}"));
        assert!(output.contains("{\"s\":\"a;\\nb\"}"));
        assert!(output.contains("{\"n\":3}"));
        assert!(output.contains("SELECT 3 AS n"));
        assert!(err.is_empty());
    }
    #[test]
    fn shell_prefix_does_not_execute_unterminated_sql(){
        let s="SELECT 1; SELECT 'a;\nb";
        let (parts,consumed)=split_shell_prefix(s,false);
        assert_eq!(parts.len(),1);
        assert_eq!(&s[..consumed],"SELECT 1;");
        assert_eq!(split_shell_prefix("/* unfinished",false).1,0);
        assert_eq!(split_shell_prefix(".mode csv\n",false).1,10);
    }
    #[test]
    fn duckbox_limits_display_and_last_reuses_bound_result(){
        let mut database=MvccDatabase::default();
        let mut db=database.connect();
        let mut state=ShellState::default();let(mut out,mut err)=(Vec::new(),Vec::new());
        run_shell_script(&mut database,&mut db,&mut state,
            ".mode duckbox\n.maxrows 2\n.maxwidth 32\nCREATE TABLE t(id INTEGER);\nINSERT INTO t VALUES (1),(2),(3),(4);\nSELECT id FROM t ORDER BY id;",
            &mut out,&mut err,0).unwrap();
        let first=String::from_utf8(out).unwrap();
        assert!(first.contains("INTEGER"));
        assert!(first.contains("4 rows, 1 columns (2 shown)"));
        assert!(first.contains('…'));assert!(err.is_empty());
        let mut out=Vec::new();
        run_shell_script(&mut database,&mut db,&mut state,".last",&mut out,&mut err,0).unwrap();
        let full=String::from_utf8(out).unwrap();
        assert!(full.contains("│  2 │")||full.contains("2 │"));
        assert!(!full.contains("shown"));
        assert!(state.last.as_ref().is_some_and(|r|r.rows.len()==4));
    }
    #[test]
    fn output_formats_escape_and_preserve_sql_types(){
        let cols=vec!["id".into(),"text".into(),"missing".into()];
        let values=||vec![vec![Value::Integer(7),Value::Text("a'|<b>&".into()),Value::Null]];
        let mut f=ShellOutput::default();let mut out=Vec::new();
        f.set_mode("quote").unwrap();
        render_shell_rows(&f,&mut out,&cols,values()).unwrap();
        assert_eq!(out,b"'id','text','missing'\n7,'a''|<b>&',NULL\n");
        out.clear();f.set_mode("insert").unwrap();f.insert_table="main.t".into();
        render_shell_rows(&f,&mut out,&cols,values()).unwrap();
        assert_eq!(out,b"INSERT INTO \"main\".\"t\" (\"id\",\"text\",\"missing\") VALUES(7,'a''|<b>&',NULL);\n");
        out.clear();f.set_mode("html").unwrap();
        render_shell_rows(&f,&mut out,&cols,values()).unwrap();
        assert!(String::from_utf8_lossy(&out).contains("a&#39;|&lt;b&gt;&amp;"));
        out.clear();f.set_mode("markdown").unwrap();
        render_shell_rows(&f,&mut out,&cols,values()).unwrap();
        assert!(String::from_utf8_lossy(&out).contains("\\|&lt;b&gt;"));
        out.clear();f.set_mode("ascii").unwrap();
        render_shell_rows(&f,&mut out,&cols,values()).unwrap();
        assert_eq!(out,b"id\x1ftext\x1fmissing\x1e7\x1fa'|<b>&\x1fNULL\x1e");
        out.clear();f.set_mode("box").unwrap();
        render_shell_rows(&f,&mut out,&cols,values()).unwrap();
        assert!(String::from_utf8_lossy(&out).starts_with("┌"));
    }
    #[test]
    fn csv_nested_and_map_transport_roundtrip(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TYPE mood AS ENUM('a,b','O''Brien'); CREATE TABLE src(id BIGINT,m mood,j JSON,k MAP(BIGINT,VARCHAR)); CREATE TABLE dst(id BIGINT,m mood,j JSON,k MAP(BIGINT,VARCHAR))").unwrap();
        c.execute("INSERT INTO src(id,m,j) VALUES (1,'O''Brien','{\"x\":true}'),(2,'a,b','null'),(3,NULL,NULL)").unwrap();
        c.execute("CREATE TABLE inputs(k BIGINT[],v VARCHAR[]); INSERT INTO inputs VALUES ([1,2],['a,b','O''Brien'])").unwrap();
        c.execute("CREATE TABLE mapped(k MAP(BIGINT,VARCHAR)); INSERT INTO mapped SELECT map(k,v) FROM inputs").unwrap();
        let ResultSet::Rows{rows,..}=c.execute("SELECT k FROM mapped").unwrap()else{panic!("rows");};
        let payload=shell_transport_cell(rows[0][0].clone(),"").unwrap();
        c.execute(&format!("INSERT INTO src VALUES (4,'a,b','{{}}',{})",shell_sql_quote(&payload))).unwrap();
        let mut f=ShellOutput::default();f.set_mode("csv").unwrap();f.header=false;
        let (mut out,mut err)=(Vec::new(),Vec::new());
        assert!(!run_sql_script(&mut c,"SELECT * FROM src ORDER BY id;",&f,&mut out,&mut err,true).unwrap());
        assert!(err.is_empty());
        assert_eq!(import_delimited(&mut c,std::str::from_utf8(&out).unwrap(),"dst",",",true,0,"").unwrap(),4);
        assert_eq!(c.execute("SELECT * FROM src ORDER BY id").unwrap(),c.execute("SELECT * FROM dst ORDER BY id").unwrap());
    }
    #[test]
    fn ascii_null_marker_roundtrip_and_ambiguity_preflight(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE src(id INTEGER,s VARCHAR); CREATE TABLE dst(id INTEGER,s VARCHAR); INSERT INTO src VALUES (1,NULL),(2,''),(3,'NULL')").unwrap();
        let mut f=ShellOutput::default();f.set_mode("ascii").unwrap();f.header=false;
        let (mut out,mut err)=(Vec::new(),Vec::new());
        assert!(run_sql_script(&mut c,"SELECT * FROM src ORDER BY id;",&f,&mut out,&mut err,true).is_err());
        assert!(out.is_empty());
        f.null=Some("<nil>".into());
        assert!(!run_sql_script(&mut c,"SELECT * FROM src ORDER BY id;",&f,&mut out,&mut err,true).unwrap());
        assert_eq!(out,b"1\x1f<nil>\x1e2\x1f\x1e3\x1fNULL\x1e");
        assert_eq!(import_delimited(&mut c,std::str::from_utf8(&out).unwrap(),"dst","\x1f",false,0,"<nil>").unwrap(),3);
        assert_eq!(c.execute("SELECT * FROM src ORDER BY id").unwrap(),c.execute("SELECT * FROM dst ORDER BY id").unwrap());
        out.clear();
        assert!(render_shell_rows(&f,&mut out,&["s".into()],vec![vec![Value::Text("a\x1eb".into())]]).is_err());
        assert!(out.is_empty());
    }
    #[test]
    fn csv_custom_null_marker_distinguishes_literal_and_null(){
        let mut f=ShellOutput::default();f.set_mode("csv").unwrap();f.header=false;f.null=Some("NULL".into());
        let mut out=Vec::new();
        render_shell_rows(&f,&mut out,&["s".into()],vec![vec![Value::Null],vec![Value::Text("NULL".into())],vec![Value::Text("".into())]]).unwrap();
        assert_eq!(out,b"NULL\n\"NULL\"\n\"\"\n");
        assert_eq!(parse_delimited(std::str::from_utf8(&out).unwrap(),",",true,"NULL").unwrap(),
            vec![vec![None],vec![Some("NULL".into())],vec![Some("".into())]]);
    }
    #[test]
    fn ascii_export_import_uses_record_separator_and_preserves_line_breaks(){
        let database=MvccDatabase::default();
        let mut db=database.connect();
        db.execute("CREATE TABLE src(id INTEGER,s VARCHAR)").unwrap();
        db.execute("CREATE TABLE dst(id INTEGER,s VARCHAR)").unwrap();
        db.execute("INSERT INTO src VALUES (1,'a\nb'),(2,'c\rd')").unwrap();
        let mut format=ShellOutput::default();
        format.set_mode("ascii").unwrap();
        let (mut out,mut err)=(Vec::new(),Vec::new());
        assert!(!run_sql_script(&mut db,"SELECT * FROM src ORDER BY id;",&format,&mut out,&mut err,true).unwrap());
        assert!(err.is_empty());
        assert_eq!(out,b"id\x1fs\x1e1\x1fa\nb\x1e2\x1fc\rd\x1e");
        assert_eq!(import_delimited(&mut db,std::str::from_utf8(&out).unwrap(),"dst","\x1f",false,1,"NULL").unwrap(),2);
        assert_eq!(db.execute("SELECT * FROM dst ORDER BY id").unwrap(),db.execute("SELECT * FROM src ORDER BY id").unwrap());
        assert_eq!(parse_delimited("a\x1fb\x1ec\x1fd","\x1f",false,"NULL").unwrap().len(),2);
    }
    #[test]
    fn import_binding_and_conversion_failures_close_private_transaction(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id INTEGER,s VARCHAR)").unwrap();
        assert!(import_delimited(&mut c,"1,a","missing",",",true,0,"").is_err());
        assert!(!c.in_transaction());
        assert!(import_delimited(&mut c,"1,a\nnot_an_integer,b","t",",",true,0,"").is_err());
        assert!(!c.in_transaction());
        assert!(import_delimited(&mut c,"1,a\n2,b,extra","t",",",true,0,"").is_err());
        assert!(!c.in_transaction());
        let ResultSet::Rows{rows,..}=c.execute("SELECT * FROM t").unwrap()else{panic!("rows");};
        assert!(rows.is_empty());
        assert_eq!(import_delimited(&mut c,"3,ok","t",",",true,0,"").unwrap(),1);
    }
    #[test]
    fn csv_import_is_atomic_and_preserves_quoted_fields(){
        let database=MvccDatabase::default();
        let mut db=database.connect();
        db.execute("CREATE TABLE t(id INTEGER PRIMARY KEY,s VARCHAR)").unwrap();
        assert_eq!(import_delimited(&mut db,"id,s\r\n1,\"a,b\"\r\n2,\"\"\r\n3,\r\n4,\"line\nbreak\"","t",",",true,1,"").unwrap(),4);
        let ResultSet::Rows{rows,..}=db.execute("SELECT s FROM t ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Text("a,b".into())],vec![Value::Text("".into())],
            vec![Value::Null],vec![Value::Text("line\nbreak".into())]]);
        assert!(import_delimited(&mut db,"5,ok\n1,duplicate","t",",",true,0,"").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT id FROM t ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows.len(),4);
        assert!(parse_delimited("1,\"broken",",",true,"").is_err());
    }
    #[test]
    fn open_memory_resets_catalog_but_not_shell_settings(){
        let mut database=MvccDatabase::default();let mut db=database.connect();
        let mut state=ShellState::default();let (mut out,mut err)=(Vec::new(),Vec::new());
        run_shell_script(&mut database,&mut db,&mut state,
            ".mode json\nCREATE TABLE t(id INTEGER);\n.open :memory:\nSELECT 1 AS id;", &mut out,&mut err,0).unwrap();
        assert_eq!(out,b"[{\"id\":1}]\n");
        assert!(db.catalog_objects().unwrap().is_empty());
        assert!(err.is_empty());
    }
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
        let mut database = MvccDatabase::default();
        let mut db = database.connect();
        let mut state = ShellState::default();
        let (mut out, mut err) = (Vec::new(), Vec::new());
        run_shell_script(&mut database, &mut db, &mut state,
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
        let mut database = MvccDatabase::default();
        let mut db = database.connect();
        let mut state = ShellState::default();
        let (mut out, mut err) = (Vec::new(), Vec::new());
        run_shell_script(&mut database, &mut db, &mut state,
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
    fn shell_dot_commands_recognize_cr_only_and_crlf_lines() {
        for newline in ["\r", "\r\n", "\n"] {
            let script = format!(".mode json{newline}SELECT 1 AS n;{newline}.quit{newline}SELECT 2;");
            let parts = split_shell(&script);
            assert_eq!(parts.len(), 4);
            assert_eq!(parts[0], (".mode json", true));
            assert_eq!(parts[2], (".quit", true));
            let mut database = MvccDatabase::default();
            let mut db = database.connect();
            let mut state = ShellState::default();
            let (mut out, mut err) = (Vec::new(), Vec::new());
            run_shell_script(&mut database, &mut db, &mut state, &script, &mut out, &mut err, 0).unwrap();
            assert!(err.is_empty());
            assert_eq!(out, b"[{\"n\":1}]\n");
        }
    }
    #[test]
    fn csv_text_lists_roundtrip_sql_quoting_and_null_elements() {
        let database = MvccDatabase::default();
        let mut db = database.connect();
        db.execute("CREATE TABLE source(id INTEGER, s VARCHAR[])").unwrap();
        db.execute("CREATE TABLE target(id INTEGER, s VARCHAR[])").unwrap();
        db.execute("INSERT INTO source VALUES (1,'[''a,b'', ''O''''Brien'', NULL, '''']'),(2,'[]'),(3,NULL)").unwrap();
        let mut format = ShellOutput::default();
        format.mode(",", true);
        format.header = false;
        let (mut out, mut err) = (Vec::new(), Vec::new());
        assert!(!run_sql_script(&mut db, "SELECT * FROM source ORDER BY id;", &format, &mut out, &mut err, true).unwrap());
        assert!(err.is_empty());
        assert_eq!(import_delimited(&mut db, std::str::from_utf8(&out).unwrap(), "target", ",", true, 0,"").unwrap(), 3);
        assert_eq!(db.execute("SELECT * FROM target ORDER BY id").unwrap(), db.execute("SELECT * FROM source ORDER BY id").unwrap());
    }
    #[test]
    fn csv_export_import_preserves_empty_text_and_null() {
        let database = MvccDatabase::default();
        let mut db = database.connect();
        db.execute("CREATE TABLE source(id INTEGER, s VARCHAR)").unwrap();
        db.execute("CREATE TABLE target(id INTEGER, s VARCHAR)").unwrap();
        db.execute("INSERT INTO source VALUES (1,''),(2,NULL),(3,'a,b')").unwrap();
        let mut format = ShellOutput::default();
        format.mode(",", true);
        format.header = false;
        let (mut out, mut err) = (Vec::new(), Vec::new());
        assert!(!run_sql_script(&mut db, "SELECT * FROM source ORDER BY id;", &format, &mut out, &mut err, true).unwrap());
        assert!(err.is_empty());
        assert_eq!(out, b"1,\"\"\n2,\n3,\"a,b\"\n");
        assert_eq!(import_delimited(&mut db, std::str::from_utf8(&out).unwrap(), "target", ",", true, 0,"").unwrap(), 3);
        assert_eq!(db.execute("SELECT * FROM target ORDER BY id").unwrap(), db.execute("SELECT * FROM source ORDER BY id").unwrap());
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
        let mut database = MvccDatabase::default();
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
|';'|'"'|'\\'|'#')=>{
                if c.is_control()||c.is_whitespace(){
                    if (c as u32)<=0xffff{out.push_str(&format!(r"\u{:04x}",c as u32));}
                    else{out.push_str(&format!(r"\U{:08x}",c as u32));}
                }else{out.push('\\');out.push(c);}
            }
            c=>out.push(c),
        }
    }
    out
}
fn shell_sql_quote(text:&str)->String{format!("'{}'",text.replace('\'',"''"))}
fn shell_sql_identifier(text:&str)->String{format!("\"{}\"",text.replace('"',"\"\""))}
fn shell_sql_cell(value:Value)->io::Result<String>{
    Ok(match value{
        Value::Null=>"NULL".into(),
        Value::Integer(v)=>v.to_string(),
        Value::Unsigned(v)|Value::Count(v)=>v.to_string(),
        Value::Boolean(v)=>if v{"TRUE".into()}else{"FALSE".into()},
        Value::Decimal(v)=>v.to_string(),
        Value::Float(k)=>{
            let v=Value::Float(k).as_float().expect("floating value");
            if v.is_finite(){format!("{v:e}")}else{shell_sql_quote(&v.to_string())}
        }
        v @ (Value::Map(..)|Value::Nested(..))=>shell_sql_quote(&shell_transport_cell(v,"NULL")?),
        Value::TextList(v)=>{
            let values=v.iter().map(|x|x.as_ref().map_or_else(||"NULL".into(),|s|shell_sql_quote(s))).collect::<Vec<_>>();
            shell_sql_quote(&format!("[{}]",values.join(",")))
        }
        other=>shell_sql_quote(&shell_cell(other,"NULL")),
    })
}
fn shell_html_escape(s:&str)->String{
    s.replace('&',"&amp;").replace('<',"&lt;").replace('>',"&gt;")
        .replace('"',"&quot;").replace('\'',"&#39;")
}
fn shell_markdown_escape(s:&str)->String{
    shell_html_escape(s).replace('\\',"\\\\").replace('|',"\\|").replace('\r',"").replace('\n',"<br>")
}
fn shell_latex_escape(s:&str)->String{
    let mut out=String::new();
    for c in s.chars(){
        match c{
            '\\'=>out.push_str(r"\textbackslash{}"),
            '~'=>out.push_str(r"\textasciitilde{}"),
            '^'=>out.push_str(r"\textasciicircum{}"),
            '\n'|'\r'=>out.push(' '),
            '&'|'%'|'$'|'#'|'_'|'{'|'}'=>{out.push('\\');out.push(c);}
            _=>out.push(c),
        }
    }
    out
}
fn shell_display_cell(s:&str)->String{
    let mut out=String::new();
    for c in s.chars(){
        if c.is_control(){out.extend(c.escape_default());}else{out.push(c);}
    }
    out
}
struct DuckboxResult{
    types:Vec<rustedduck::types::LogicalType>,
    columns:Vec<String>,
    rows:Vec<Vec<Value>>,
}
fn duckbox_type(t:rustedduck::types::LogicalType)->String{
    use rustedduck::types::LogicalType as T;
    use rustedduck::nested::NestedType as N;
    fn nested(t:&N)->String{
        match t{
            N::Scalar(t)=>duckbox_type(*t),
            N::List(t)=>format!("{}[]",nested(t)),
            N::Array(t,n)=>format!("{}[{n}]",nested(t)),
            N::Map(k,v)=>format!("MAP({}, {})",nested(k),nested(v)),
            N::Struct(fields)|N::Union(fields)=>{
                let kind=if matches!(t,N::Struct(_)){"STRUCT"}else{"UNION"};
                let fields=fields.iter().map(|f|format!("{} {}",shell_sql_identifier(&f.name),nested(&f.ty))).collect::<Vec<_>>();
                format!("{kind}({})",fields.join(", "))
            }
            N::Tuple(fields)=>format!("TUPLE({})",fields.iter().map(nested).collect::<Vec<_>>().join(", ")),
            N::Enum(labels)=>format!("ENUM({})",labels.iter().map(|s|shell_sql_quote(s)).collect::<Vec<_>>().join(", ")),
            N::Json=>"JSON".into(),
        }
    }
    match t{
        T::Decimal(d)=>format!("DECIMAL({},{})",d.width(),d.scale()),
        T::DecimalList(d)=>format!("{}[]",duckbox_type(T::Decimal(d))),
        T::DecimalArray(d,n)=>format!("{}[{n}]",duckbox_type(T::Decimal(d))),
        T::BigIntList=>"BIGINT[]".into(),T::BigIntArray(n)=>format!("BIGINT[{n}]"),
        T::UBigIntList=>"UBIGINT[]".into(),T::UBigIntArray(n)=>format!("UBIGINT[{n}]"),
        T::TextList=>"VARCHAR[]".into(),T::TextArray(n)=>format!("VARCHAR[{n}]"),
        T::BoolList=>"BOOLEAN[]".into(),T::BoolArray(n)=>format!("BOOLEAN[{n}]"),
        T::FloatList=>"FLOAT[]".into(),T::FloatArray(n)=>format!("FLOAT[{n}]"),
        T::DoubleList=>"DOUBLE[]".into(),T::DoubleArray(n)=>format!("DOUBLE[{n}]"),
        T::TimestampS=>"TIMESTAMP_S".into(),T::TimestampMs=>"TIMESTAMP_MS".into(),
        T::TimestampNs=>"TIMESTAMP_NS".into(),T::TimestampTz=>"TIMESTAMPTZ".into(),
        T::TimeTz=>"TIMETZ".into(),T::Nested(bytes)=>N::decode_schema(bytes).map(|t|nested(&t)).unwrap_or_else(|_|"NESTED".into()),
        T::Map(_,_)=>"MAP".into(),
        _=>format!("{t:?}").to_ascii_uppercase(),
    }
}
fn duckbox_numeric(t:rustedduck::types::LogicalType)->bool{
    use rustedduck::types::LogicalType as T;
    matches!(t,T::BigInt|T::TinyInt|T::SmallInt|T::Integer|T::UTinyInt|T::USmallInt|T::UInteger|
        T::UBigInt|T::HugeInt|T::UHugeInt|T::Float|T::Double|T::Decimal(_))
}
fn duckbox_clip(s:&str,width:usize)->String{
    if s.chars().count()<=width{return s.to_owned();}
    if width==0{return String::new();}
    s.chars().take(width-1).chain(std::iter::once('…')).collect()
}
fn render_duckbox(f:&ShellOutput,out:&mut dyn Write,result:&DuckboxResult)->io::Result<()>{
    let count=result.rows.len();let n=result.columns.len();
    if result.types.len()!=n||result.rows.iter().any(|r|r.len()!=n){
        return Err(io::Error::other("Duckbox result/schema mismatch"));
    }
    if n==0{writeln!(out,"0 columns")?;return Ok(());}
    let visible=f.max_rows.unwrap_or(count).min(count);
    let hidden=visible<count;
    let head=if hidden{(visible+1)/2}else{visible};
    let tail=visible-head;
    let mut data=Vec::with_capacity(visible+usize::from(hidden));
    for r in &result.rows[..head]{data.push(Some(r));}
    if hidden{data.push(None);}
    if tail!=0{for r in &result.rows[count-tail..]{data.push(Some(r));}}
    if f.columnwise{
        for (c,name) in result.columns.iter().enumerate(){
            writeln!(out,"{} ({})",shell_display_cell(name),duckbox_type(result.types[c]))?;
            for row in &data{
                match row{
                    Some(row)=>writeln!(out,"  {}",shell_display_cell(&shell_cell(row[c].clone(),f.null_text())))?,
                    None=>writeln!(out,"  …")?,
                }
            }
        }
        writeln!(out,"{count} rows, {n} columns{}",if hidden{format!(" ({visible} shown)")}else{String::new()})?;
        return out.flush();
    }
    let width=if f.max_width==0{std::env::var("COLUMNS").ok().and_then(|v|v.parse::<usize>().ok()).unwrap_or(120).clamp(20,16384)}
        else{f.max_width.clamp(8,16384)};
    let headers=result.columns.iter().map(|s|shell_display_cell(s)).collect::<Vec<_>>();
    let types=result.types.iter().map(|&t|duckbox_type(t)).collect::<Vec<_>>();
    // Bound the visible column count first; reserve a column for the omission marker.
    let max_columns=((width.saturating_sub(1))/4).max(1);
    let omitted=n>max_columns;
    let shown=if omitted{max_columns.saturating_sub(1)}else{n};
    let mut cells=Vec::with_capacity(data.len());
    for row in data{
        let mut values=(0..shown).map(|c|match row{
            Some(row)=>shell_display_cell(&shell_cell(row[c].clone(),f.null_text())),
            None=>"…".into(),
        }).collect::<Vec<_>>();
        if omitted{values.push("…".into());}
        cells.push(values);
    }
    let mut heads=headers[..shown].to_vec();let mut kinds=types[..shown].to_vec();
    if omitted{heads.push("…".into());kinds.push(String::new());}
    let mut widths=(0..heads.len()).map(|c|{
        cells.iter().map(|row|row[c].chars().count())
            .chain([heads[c].chars().count(),kinds[c].chars().count(),1]).max().unwrap_or(1)
            .min(width)
    }).collect::<Vec<_>>();
    let available=width.saturating_sub(3*widths.len()+1).max(widths.len());
    // Allocate spare display width fairly without repeatedly scanning long cells.
    let natural=widths.clone();let sum:usize=widths.iter().sum();
    if sum>available{
        widths.fill(1);
        let mut spare=available.saturating_sub(widths.len());
        while spare>0{
            let mut changed=false;
            for (w,&want) in widths.iter_mut().zip(&natural){
                if *w<want&&spare>0{*w+=1;spare-=1;changed=true;}
            }
            if !changed{break;}
        }
    }
    let rule=|out:&mut dyn Write,left:&str,mid:&str,right:&str|->io::Result<()>{
        write!(out,"{left}")?;
        for (i,&w) in widths.iter().enumerate(){
            if i!=0{write!(out,"{mid}")?;}
            write!(out,"{}", "─".repeat(w+2))?;
        }
        writeln!(out,"{right}")
    };
    let row=|out:&mut dyn Write,values:&[String],numeric:bool|->io::Result<()>{
        write!(out,"│")?;
        for (c,(value,&w)) in values.iter().zip(&widths).enumerate(){
            let v=duckbox_clip(value,w);
            if numeric&&c<shown&&duckbox_numeric(result.types[c]){write!(out," {v:>w$} │")?;}
            else{write!(out," {v:<w$} │")?;}
        }
        writeln!(out)
    };
    rule(out,"┌","┬","┐")?;
    row(out,&heads,false)?;row(out,&kinds,false)?;
    rule(out,"├","┼","┤")?;
    for values in &cells{row(out,values,true)?;}
    rule(out,"└","┴","┘")?;
    writeln!(out,"{count} rows, {n} columns{}",if hidden{format!(" ({visible} shown)")}else{String::new()})?;
    out.flush()
}
fn render_shell_rows(f:&ShellOutput,out:&mut impl Write,columns:&[String],rows:Vec<Vec<Value>>)->io::Result<()>{
    if rows.iter().any(|r|r.len()!=columns.len()){return Err(io::Error::other("result row/schema mismatch"));}
    match f.render{
        "tcl"=>{
            if f.header{writeln!(out,"{}",columns.iter().map(|s|tcl_element(s)).collect::<Vec<_>>().join(" "))?;}
            for row in rows{
                writeln!(out,"{}",row.into_iter().map(|v|tcl_element(&shell_cell(v,f.null_text()))).collect::<Vec<_>>().join(" "))?;
            }
        }
        "delimited"=>{
            if f.csv&&(f.null_text().contains(f.separator.as_str())||f.null_text().contains('"')
                ||f.null_text().contains('\r')||f.null_text().contains('\n')){
                return Err(invalid_cli("CSV NULL marker must be an unquoted field"));
            }
            if f.header{f.row(out,columns)?;}
            for row in rows{f.value_row(out,row)?;}
        }
        "ascii"=>{
            // Raw ASCII has no escape syntax. Reject ambiguous fields before
            // writing any bytes instead of inventing an incompatible encoding.
            if f.separator!="\x1f"||f.row_separator!="\x1e"{
                return Err(invalid_cli("ASCII requires unit and record separators"));
            }
            let marker=f.null_text();
            let valid=|s:&str|!s.contains('\x1f')&&!s.contains('\x1e');
            if !valid(marker)||(f.header&&columns.iter().any(|s|!valid(s))){
                return Err(invalid_cli("ASCII field contains a separator"));
            }
            let cells=rows.into_iter().map(|row|{
                row.into_iter().map(|v|{
                    let is_null=matches!(&v,Value::Null);
                    let cell=shell_transport_cell(v,marker)?;
                    if !valid(&cell)||(!is_null&&cell==marker){
                        return Err(invalid_cli("ASCII field is ambiguous; use CSV or a distinct NULL marker"));
                    }
                    Ok(cell)
                }).collect::<io::Result<Vec<_>>>()
            }).collect::<io::Result<Vec<_>>>()?;
            if f.header{f.row(out,columns)?;}
            for row in cells{f.row(out,&row)?;}
        }
        "quote"|"insert"=>{
            let insert=f.render=="insert";
            let name=f.insert_table.split('.').map(shell_sql_identifier).collect::<Vec<_>>().join(".");
            let names=if insert&&f.header{format!(" ({})",columns.iter().map(|s|shell_sql_identifier(s)).collect::<Vec<_>>().join(","))}else{String::new()};
            if !insert&&f.header{writeln!(out,"{}",columns.iter().map(|s|shell_sql_quote(s)).collect::<Vec<_>>().join(","))?;}
            for row in rows{
                let cells=row.into_iter().map(shell_sql_cell).collect::<io::Result<Vec<_>>>()?;
                if insert{writeln!(out,"INSERT INTO {name}{names} VALUES({});",cells.join(","))?;}
                else{writeln!(out,"{}",cells.join(","))?;}
            }
        }
        "line"=>{
            let width=columns.iter().map(|c|c.chars().count()).max().unwrap_or(0);
            for (i,row) in rows.into_iter().enumerate(){
                if i>0{writeln!(out)?;}
                for (column,value) in columns.iter().zip(row){
                    writeln!(out,"{column:>width$} = {}",shell_cell(value,f.null_text()))?;
                }
            }
        }
        "html"=>{
            if f.header{writeln!(out,"<TR>{}</TR>",columns.iter().map(|s|format!("<TH>{}</TH>",shell_html_escape(s))).collect::<Vec<_>>().join(""))?;}
            for row in rows{
                write!(out,"<TR>")?;
                for v in row{write!(out,"<TD>{}</TD>",shell_html_escape(&shell_cell(v,f.null_text())))?;}
                writeln!(out,"</TR>")?;
            }
        }
        "latex"=>{
            writeln!(out,"\\begin{{tabular}}{{{}}}","l".repeat(columns.len()))?;
            if f.header{writeln!(out,"{} \\\\ \\hline",columns.iter().map(|s|shell_latex_escape(s)).collect::<Vec<_>>().join(" & "))?;}
            for row in rows{
                writeln!(out,"{} \\\\",row.into_iter().map(|v|shell_latex_escape(&shell_cell(v,f.null_text()))).collect::<Vec<_>>().join(" & "))?;
            }
            writeln!(out,"\\end{{tabular}}")?;
        }
        "markdown"|"column"|"table"|"box"=>{
            let markdown=f.render=="markdown";
            let clean=|s:&str|if markdown{shell_markdown_escape(s)}else{shell_display_cell(s)};
            let headings=columns.iter().map(|s|clean(s)).collect::<Vec<_>>();
            let cells=rows.into_iter().map(|row|row.into_iter().map(|v|clean(&shell_cell(v,f.null_text()))).collect::<Vec<_>>()).collect::<Vec<_>>();
            let widths=(0..columns.len()).map(|i|{
                let minimum=f.widths.get(i).copied().unwrap_or(0).unsigned_abs() as usize;
                cells.iter().map(|row|row[i].chars().count())
                    .chain(f.header.then(||headings[i].chars().count()))
                    .chain([minimum,if markdown{3}else{1}]).max().unwrap_or(1)
            }).collect::<Vec<_>>();
            let rule=|out:&mut dyn Write,left:&str,mid:&str,right:&str,fill:&str|->io::Result<()>{
                write!(out,"{left}")?;
                for (i,&w) in widths.iter().enumerate(){
                    if i>0{write!(out,"{mid}")?;}
                    write!(out,"{}",fill.repeat(w+2))?;
                }
                writeln!(out,"{right}")
            };
            let boxed=f.render=="box";
            let table=f.render=="table";
            let border=markdown||boxed||table;
            let vertical=if boxed{"│"}else{"|"};
            let render=|out:&mut dyn Write,row:&[String]|->io::Result<()>{
                if border{write!(out,"{vertical}")?;}
                for (i,(value,&width)) in row.iter().zip(&widths).enumerate(){
                    if border{write!(out," ")?;}else if i>0{write!(out,"  ")?;}
                    if f.widths.get(i).copied().unwrap_or(0)<0{write!(out,"{value:>width$}")?;}
                    else{write!(out,"{value:<width$}")?;}
                    if border{write!(out," {vertical}")?;}
                }
                writeln!(out)
            };
            if boxed{rule(out,"┌","┬","┐","─")?;}
            if table{rule(out,"+","+","+","-")?;}
            if f.header||markdown{
                let header=if f.header{headings}else{vec![String::new();columns.len()]};
                render(out,&header)?;
                if markdown{rule(out,"|","|","|","-")?;}
                else if boxed{rule(out,"├","┼","┤","─")?;}
                else if table{rule(out,"+","+","+","-")?;}
                else{writeln!(out,"{}",widths.iter().map(|w|"-".repeat(*w)).collect::<Vec<_>>().join("  "))?;}
            }
            for row in &cells{render(out,row)?;}
            if boxed{rule(out,"└","┴","┘","─")?;}
            if table{rule(out,"+","+","+","-")?;}
        }
        _=>return Err(invalid_cli("unknown render mode")),
    }
    out.flush()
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
                        Value::TextList(items)=>format!("[{}]",items.iter().map(|s|s.as_ref().map_or_else(||"NULL".into(),|s|shell_sql_quote(s))).collect::<Vec<_>>().join(", ")),
    }
}

#[cfg(test)]
mod sql_cli_tests {
    use super::*;
    #[test]
    fn oversized_interactive_input_never_executes_suffix(){
        let mut database=MvccDatabase::default();let mut db=database.connect();
        db.execute("CREATE TABLE t(id INTEGER)").unwrap();
        let mut state=ShellState::default();state.prompt.clear();state.continuation.clear();
        let mut bytes=b"SELECT '".to_vec();
        bytes.extend(std::iter::repeat(b'x').take(1024*1024));
        bytes.extend_from_slice(b"';\nINSERT INTO t VALUES (1);\n");
        let mut input=io::Cursor::new(bytes);
        let(mut out,mut err)=(Vec::new(),Vec::new());
        assert!(run_interactive(&mut database,&mut db,&mut state,&mut input,&mut out,&mut err).is_err());
        assert!(state.failed);
        assert!(input.position()<=1024*1024+1);
        let ResultSet::Rows{rows,..}=db.execute("SELECT id FROM t").unwrap()else{panic!("rows");};
        assert!(rows.is_empty());
    }
    #[test]
    fn interactive_input_preserves_multiline_sql_and_history(){
        let mut database=MvccDatabase::default();let mut db=database.connect();
        let mut state=ShellState::default();state.interactive_history=true;
        state.output.set_mode("jsonlines").unwrap();
        state.prompt.clear();state.continuation.clear();
        let mut input=io::Cursor::new(b"SELECT\n  1 AS n;\nSELECT 'a;\nb' AS s;\n.singleline\nSELECT 3 AS n\n.history 1\n.quit\n");
        let (mut out,mut err)=(Vec::new(),Vec::new());
        run_interactive(&mut database,&mut db,&mut state,&mut input,&mut out,&mut err).unwrap();
        let output=String::from_utf8(out).unwrap();
        assert!(output.contains("{\"n\":1}"));
        assert!(output.contains("{\"s\":\"a;\\nb\"}"));
        assert!(output.contains("{\"n\":3}"));
        assert!(output.contains("SELECT 3 AS n"));
        assert!(err.is_empty());
    }
    #[test]
    fn shell_prefix_does_not_execute_unterminated_sql(){
        let s="SELECT 1; SELECT 'a;\nb";
        let (parts,consumed)=split_shell_prefix(s,false);
        assert_eq!(parts.len(),1);
        assert_eq!(&s[..consumed],"SELECT 1;");
        assert_eq!(split_shell_prefix("/* unfinished",false).1,0);
        assert_eq!(split_shell_prefix(".mode csv\n",false).1,10);
    }
    #[test]
    fn duckbox_limits_display_and_last_reuses_bound_result(){
        let mut database=MvccDatabase::default();
        let mut db=database.connect();
        let mut state=ShellState::default();let(mut out,mut err)=(Vec::new(),Vec::new());
        run_shell_script(&mut database,&mut db,&mut state,
            ".mode duckbox\n.maxrows 2\n.maxwidth 32\nCREATE TABLE t(id INTEGER);\nINSERT INTO t VALUES (1),(2),(3),(4);\nSELECT id FROM t ORDER BY id;",
            &mut out,&mut err,0).unwrap();
        let first=String::from_utf8(out).unwrap();
        assert!(first.contains("INTEGER"));
        assert!(first.contains("4 rows, 1 columns (2 shown)"));
        assert!(first.contains('…'));assert!(err.is_empty());
        let mut out=Vec::new();
        run_shell_script(&mut database,&mut db,&mut state,".last",&mut out,&mut err,0).unwrap();
        let full=String::from_utf8(out).unwrap();
        assert!(full.contains("│  2 │")||full.contains("2 │"));
        assert!(!full.contains("shown"));
        assert!(state.last.as_ref().is_some_and(|r|r.rows.len()==4));
    }
    #[test]
    fn output_formats_escape_and_preserve_sql_types(){
        let cols=vec!["id".into(),"text".into(),"missing".into()];
        let values=||vec![vec![Value::Integer(7),Value::Text("a'|<b>&".into()),Value::Null]];
        let mut f=ShellOutput::default();let mut out=Vec::new();
        f.set_mode("quote").unwrap();
        render_shell_rows(&f,&mut out,&cols,values()).unwrap();
        assert_eq!(out,b"'id','text','missing'\n7,'a''|<b>&',NULL\n");
        out.clear();f.set_mode("insert").unwrap();f.insert_table="main.t".into();
        render_shell_rows(&f,&mut out,&cols,values()).unwrap();
        assert_eq!(out,b"INSERT INTO \"main\".\"t\" (\"id\",\"text\",\"missing\") VALUES(7,'a''|<b>&',NULL);\n");
        out.clear();f.set_mode("html").unwrap();
        render_shell_rows(&f,&mut out,&cols,values()).unwrap();
        assert!(String::from_utf8_lossy(&out).contains("a&#39;|&lt;b&gt;&amp;"));
        out.clear();f.set_mode("markdown").unwrap();
        render_shell_rows(&f,&mut out,&cols,values()).unwrap();
        assert!(String::from_utf8_lossy(&out).contains("\\|&lt;b&gt;"));
        out.clear();f.set_mode("ascii").unwrap();
        render_shell_rows(&f,&mut out,&cols,values()).unwrap();
        assert_eq!(out,b"id\x1ftext\x1fmissing\x1e7\x1fa'|<b>&\x1fNULL\x1e");
        out.clear();f.set_mode("box").unwrap();
        render_shell_rows(&f,&mut out,&cols,values()).unwrap();
        assert!(String::from_utf8_lossy(&out).starts_with("┌"));
    }
    #[test]
    fn csv_nested_and_map_transport_roundtrip(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TYPE mood AS ENUM('a,b','O''Brien'); CREATE TABLE src(id BIGINT,m mood,j JSON,k MAP(BIGINT,VARCHAR)); CREATE TABLE dst(id BIGINT,m mood,j JSON,k MAP(BIGINT,VARCHAR))").unwrap();
        c.execute("INSERT INTO src(id,m,j) VALUES (1,'O''Brien','{\"x\":true}'),(2,'a,b','null'),(3,NULL,NULL)").unwrap();
        c.execute("CREATE TABLE inputs(k BIGINT[],v VARCHAR[]); INSERT INTO inputs VALUES ([1,2],['a,b','O''Brien'])").unwrap();
        c.execute("CREATE TABLE mapped(k MAP(BIGINT,VARCHAR)); INSERT INTO mapped SELECT map(k,v) FROM inputs").unwrap();
        let ResultSet::Rows{rows,..}=c.execute("SELECT k FROM mapped").unwrap()else{panic!("rows");};
        let payload=shell_transport_cell(rows[0][0].clone(),"").unwrap();
        c.execute(&format!("INSERT INTO src VALUES (4,'a,b','{{}}',{})",shell_sql_quote(&payload))).unwrap();
        let mut f=ShellOutput::default();f.set_mode("csv").unwrap();f.header=false;
        let (mut out,mut err)=(Vec::new(),Vec::new());
        assert!(!run_sql_script(&mut c,"SELECT * FROM src ORDER BY id;",&f,&mut out,&mut err,true).unwrap());
        assert!(err.is_empty());
        assert_eq!(import_delimited(&mut c,std::str::from_utf8(&out).unwrap(),"dst",",",true,0,"").unwrap(),4);
        assert_eq!(c.execute("SELECT * FROM src ORDER BY id").unwrap(),c.execute("SELECT * FROM dst ORDER BY id").unwrap());
    }
    #[test]
    fn ascii_null_marker_roundtrip_and_ambiguity_preflight(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE src(id INTEGER,s VARCHAR); CREATE TABLE dst(id INTEGER,s VARCHAR); INSERT INTO src VALUES (1,NULL),(2,''),(3,'NULL')").unwrap();
        let mut f=ShellOutput::default();f.set_mode("ascii").unwrap();f.header=false;
        let (mut out,mut err)=(Vec::new(),Vec::new());
        assert!(run_sql_script(&mut c,"SELECT * FROM src ORDER BY id;",&f,&mut out,&mut err,true).is_err());
        assert!(out.is_empty());
        f.null=Some("<nil>".into());
        assert!(!run_sql_script(&mut c,"SELECT * FROM src ORDER BY id;",&f,&mut out,&mut err,true).unwrap());
        assert_eq!(out,b"1\x1f<nil>\x1e2\x1f\x1e3\x1fNULL\x1e");
        assert_eq!(import_delimited(&mut c,std::str::from_utf8(&out).unwrap(),"dst","\x1f",false,0,"<nil>").unwrap(),3);
        assert_eq!(c.execute("SELECT * FROM src ORDER BY id").unwrap(),c.execute("SELECT * FROM dst ORDER BY id").unwrap());
        out.clear();
        assert!(render_shell_rows(&f,&mut out,&["s".into()],vec![vec![Value::Text("a\x1eb".into())]]).is_err());
        assert!(out.is_empty());
    }
    #[test]
    fn csv_custom_null_marker_distinguishes_literal_and_null(){
        let mut f=ShellOutput::default();f.set_mode("csv").unwrap();f.header=false;f.null=Some("NULL".into());
        let mut out=Vec::new();
        render_shell_rows(&f,&mut out,&["s".into()],vec![vec![Value::Null],vec![Value::Text("NULL".into())],vec![Value::Text("".into())]]).unwrap();
        assert_eq!(out,b"NULL\n\"NULL\"\n\"\"\n");
        assert_eq!(parse_delimited(std::str::from_utf8(&out).unwrap(),",",true,"NULL").unwrap(),
            vec![vec![None],vec![Some("NULL".into())],vec![Some("".into())]]);
    }
    #[test]
    fn ascii_export_import_uses_record_separator_and_preserves_line_breaks(){
        let database=MvccDatabase::default();
        let mut db=database.connect();
        db.execute("CREATE TABLE src(id INTEGER,s VARCHAR)").unwrap();
        db.execute("CREATE TABLE dst(id INTEGER,s VARCHAR)").unwrap();
        db.execute("INSERT INTO src VALUES (1,'a\nb'),(2,'c\rd')").unwrap();
        let mut format=ShellOutput::default();
        format.set_mode("ascii").unwrap();
        let (mut out,mut err)=(Vec::new(),Vec::new());
        assert!(!run_sql_script(&mut db,"SELECT * FROM src ORDER BY id;",&format,&mut out,&mut err,true).unwrap());
        assert!(err.is_empty());
        assert_eq!(out,b"id\x1fs\x1e1\x1fa\nb\x1e2\x1fc\rd\x1e");
        assert_eq!(import_delimited(&mut db,std::str::from_utf8(&out).unwrap(),"dst","\x1f",false,1,"NULL").unwrap(),2);
        assert_eq!(db.execute("SELECT * FROM dst ORDER BY id").unwrap(),db.execute("SELECT * FROM src ORDER BY id").unwrap());
        assert_eq!(parse_delimited("a\x1fb\x1ec\x1fd","\x1f",false,"NULL").unwrap().len(),2);
    }
    #[test]
    fn import_binding_and_conversion_failures_close_private_transaction(){
        let db=MvccDatabase::default();let mut c=db.connect();
        c.execute("CREATE TABLE t(id INTEGER,s VARCHAR)").unwrap();
        assert!(import_delimited(&mut c,"1,a","missing",",",true,0,"").is_err());
        assert!(!c.in_transaction());
        assert!(import_delimited(&mut c,"1,a\nnot_an_integer,b","t",",",true,0,"").is_err());
        assert!(!c.in_transaction());
        assert!(import_delimited(&mut c,"1,a\n2,b,extra","t",",",true,0,"").is_err());
        assert!(!c.in_transaction());
        let ResultSet::Rows{rows,..}=c.execute("SELECT * FROM t").unwrap()else{panic!("rows");};
        assert!(rows.is_empty());
        assert_eq!(import_delimited(&mut c,"3,ok","t",",",true,0,"").unwrap(),1);
    }
    #[test]
    fn csv_import_is_atomic_and_preserves_quoted_fields(){
        let database=MvccDatabase::default();
        let mut db=database.connect();
        db.execute("CREATE TABLE t(id INTEGER PRIMARY KEY,s VARCHAR)").unwrap();
        assert_eq!(import_delimited(&mut db,"id,s\r\n1,\"a,b\"\r\n2,\"\"\r\n3,\r\n4,\"line\nbreak\"","t",",",true,1,"").unwrap(),4);
        let ResultSet::Rows{rows,..}=db.execute("SELECT s FROM t ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Text("a,b".into())],vec![Value::Text("".into())],
            vec![Value::Null],vec![Value::Text("line\nbreak".into())]]);
        assert!(import_delimited(&mut db,"5,ok\n1,duplicate","t",",",true,0,"").is_err());
        let ResultSet::Rows{rows,..}=db.execute("SELECT id FROM t ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows.len(),4);
        assert!(parse_delimited("1,\"broken",",",true,"").is_err());
    }
    #[test]
    fn open_memory_resets_catalog_but_not_shell_settings(){
        let mut database=MvccDatabase::default();let mut db=database.connect();
        let mut state=ShellState::default();let (mut out,mut err)=(Vec::new(),Vec::new());
        run_shell_script(&mut database,&mut db,&mut state,
            ".mode json\nCREATE TABLE t(id INTEGER);\n.open :memory:\nSELECT 1 AS id;", &mut out,&mut err,0).unwrap();
        assert_eq!(out,b"[{\"id\":1}]\n");
        assert!(db.catalog_objects().unwrap().is_empty());
        assert!(err.is_empty());
    }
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
        let mut database = MvccDatabase::default();
        let mut db = database.connect();
        let mut state = ShellState::default();
        let (mut out, mut err) = (Vec::new(), Vec::new());
        run_shell_script(&mut database, &mut db, &mut state,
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
        let mut database = MvccDatabase::default();
        let mut db = database.connect();
        let mut state = ShellState::default();
        let (mut out, mut err) = (Vec::new(), Vec::new());
        run_shell_script(&mut database, &mut db, &mut state,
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
    fn shell_dot_commands_recognize_cr_only_and_crlf_lines() {
        for newline in ["\r", "\r\n", "\n"] {
            let script = format!(".mode json{newline}SELECT 1 AS n;{newline}.quit{newline}SELECT 2;");
            let parts = split_shell(&script);
            assert_eq!(parts.len(), 4);
            assert_eq!(parts[0], (".mode json", true));
            assert_eq!(parts[2], (".quit", true));
            let mut database = MvccDatabase::default();
            let mut db = database.connect();
            let mut state = ShellState::default();
            let (mut out, mut err) = (Vec::new(), Vec::new());
            run_shell_script(&mut database, &mut db, &mut state, &script, &mut out, &mut err, 0).unwrap();
            assert!(err.is_empty());
            assert_eq!(out, b"[{\"n\":1}]\n");
        }
    }
    #[test]
    fn csv_text_lists_roundtrip_sql_quoting_and_null_elements() {
        let database = MvccDatabase::default();
        let mut db = database.connect();
        db.execute("CREATE TABLE source(id INTEGER, s VARCHAR[])").unwrap();
        db.execute("CREATE TABLE target(id INTEGER, s VARCHAR[])").unwrap();
        db.execute("INSERT INTO source VALUES (1,'[''a,b'', ''O''''Brien'', NULL, '''']'),(2,'[]'),(3,NULL)").unwrap();
        let mut format = ShellOutput::default();
        format.mode(",", true);
        format.header = false;
        let (mut out, mut err) = (Vec::new(), Vec::new());
        assert!(!run_sql_script(&mut db, "SELECT * FROM source ORDER BY id;", &format, &mut out, &mut err, true).unwrap());
        assert!(err.is_empty());
        assert_eq!(import_delimited(&mut db, std::str::from_utf8(&out).unwrap(), "target", ",", true, 0,"").unwrap(), 3);
        assert_eq!(db.execute("SELECT * FROM target ORDER BY id").unwrap(), db.execute("SELECT * FROM source ORDER BY id").unwrap());
    }
    #[test]
    fn csv_export_import_preserves_empty_text_and_null() {
        let database = MvccDatabase::default();
        let mut db = database.connect();
        db.execute("CREATE TABLE source(id INTEGER, s VARCHAR)").unwrap();
        db.execute("CREATE TABLE target(id INTEGER, s VARCHAR)").unwrap();
        db.execute("INSERT INTO source VALUES (1,''),(2,NULL),(3,'a,b')").unwrap();
        let mut format = ShellOutput::default();
        format.mode(",", true);
        format.header = false;
        let (mut out, mut err) = (Vec::new(), Vec::new());
        assert!(!run_sql_script(&mut db, "SELECT * FROM source ORDER BY id;", &format, &mut out, &mut err, true).unwrap());
        assert!(err.is_empty());
        assert_eq!(out, b"1,\"\"\n2,\n3,\"a,b\"\n");
        assert_eq!(import_delimited(&mut db, std::str::from_utf8(&out).unwrap(), "target", ",", true, 0,"").unwrap(), 3);
        assert_eq!(db.execute("SELECT * FROM target ORDER BY id").unwrap(), db.execute("SELECT * FROM source ORDER BY id").unwrap());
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
        let mut database = MvccDatabase::default();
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
