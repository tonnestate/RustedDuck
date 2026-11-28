//! Minimal line-oriented SQL shell; one complete statement per line.
use rustedduck::database::{Database,ResultSet,Value};
use std::io::{self,BufRead,Write};

fn main()->io::Result<()>{
    let mut db=Database::default();
    let stdin=io::stdin();let mut stdout=io::stdout().lock();
    for line in stdin.lock().lines(){
        let line=line?;let text=line.trim();
        if text.is_empty(){continue;}
        if text==".quit"||text==".exit"{break;}
        match db.execute(text){
            Ok(ResultSet::Affected(n))=>writeln!(stdout,"OK {n}")?,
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
    }Ok(())
}
