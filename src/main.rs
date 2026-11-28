//! Minimal line-oriented SQL shell; one complete statement per line.
use rustedduck::database::{Database,DatabaseError,Limits,ResultSet,Value};
use std::path::PathBuf;
use std::io::{self,BufRead,Write};

fn main()->io::Result<()>{
    let mut args=std::env::args_os().skip(1);
    let path=args.next().map(PathBuf::from);
    if args.next().is_some(){return Err(io::Error::new(io::ErrorKind::InvalidInput,"usage: rustedduck [database-file]"));}
    let mut db=match &path{
        Some(p)=>match Database::open(p,Limits::default()){
            Ok(db)=>db,
            Err(DatabaseError::Io(e)) if e.kind()==io::ErrorKind::NotFound=>Database::default(),
            Err(e)=>return Err(io::Error::other(format!("{e:?}"))),
        },
        None=>Database::default(),
    };
    let mut dirty=false;
    let stdin=io::stdin();let mut stdout=io::stdout().lock();
    for line in stdin.lock().lines(){
        let line=line?;let text=line.trim();
        if text.is_empty(){continue;}
        if text==".quit"||text==".exit"{break;}
        if text==".checkpoint"{
            match &path{
                Some(p)=>match db.checkpoint(p){
                    Ok(())=>{dirty=false;writeln!(stdout,"OK checkpoint")?;}
                    Err(e)=>writeln!(stdout,"ERROR {e:?}")?,
                },
                None=>writeln!(stdout,"ERROR no database file configured")?,
            }
            stdout.flush()?;continue;
        }
        match db.execute(text){
            Ok(ResultSet::Affected(n))=>{dirty=true;writeln!(stdout,"OK {n}")?;}
            Ok(ResultSet::Rows{columns,rows})=>{
                writeln!(stdout,"{}",columns.join("\t"))?;
                for row in rows{
                    let cells:Vec<String>=row.into_iter().map(|v|match v{
                        Value::Null=>"NULL".into(),Value::Integer(n)=>n.to_string(),Value::Count(n)=>n.to_string(),
                    }).collect();
                    writeln!(stdout,"{}",cells.join("\t"))?;
                }
            }
            Err(e)=>writeln!(stdout,"ERROR {e:?}")?,
        }
        stdout.flush()?;
    }
    if dirty{
        if let Some(p)=&path{db.checkpoint(p).map_err(|e|io::Error::other(format!("checkpoint failed: {e:?}")))?;}
    }
    Ok(())
}
