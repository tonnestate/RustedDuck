//! Statement-local, non-recursive CTEs. The scope restores shadowed
//! catalog entries on every Result path; SELECTs cannot mutate them.
//! Simple identity CTEs reuse immutable codecs and disk directories.
use super::{cache_limit,error,insert_input_from_value,Database,DatabaseError,Entry,
    LogicalType,ResultSet,Statement};
use crate::sql::{self,Cte,Item,Select};
use crate::wide;
use std::collections::BTreeSet;

const MAX_CTE_CELLS:usize=8_388_608;

fn identity(s:&Select)->bool{
    s.ctes.is_empty()&&s.set_ops.is_empty()&&s.relations.len()==1
        &&s.joins.is_empty()&&s.equalities.is_empty()
        &&s.items.len()==1&&matches!(&s.items[0],Item::Star)
        &&s.aliases.iter().all(Option::is_none)
        &&s.distinct.is_none()&&s.filter.is_none()&&s.groups.is_empty()
        &&s.order.is_empty()&&s.limit.is_none()&&s.offset==0
}
fn names(columns:Vec<String>,aliases:Option<Vec<String>>)->Result<Vec<String>,DatabaseError>{
    let out=if let Some(a)=aliases{
        if a.len()!=columns.len(){return Err(error("CTE alias width mismatch"));}
        a
    }else{columns};
    if out.is_empty()||out.len()>256||out.iter().collect::<BTreeSet<_>>().len()!=out.len(){
        return Err(error("invalid or duplicate CTE column name; use explicit aliases"));
    }
    for n in &out{
        let mut b=n.bytes();
        if !b.next().is_some_and(|v|v.is_ascii_lowercase()||v==b'_')||
            !b.all(|v|v.is_ascii_lowercase()||v.is_ascii_digit()||v==b'_'){
            return Err(error("CTE output requires supported identifiers; use aliases"));
        }
    }
    Ok(out)
}
fn charge(cells:&mut usize,n:usize,width:usize)->Result<(),DatabaseError>{
    *cells=cells.checked_add(n.checked_mul(width).ok_or_else(||error("CTE size overflow"))?)
        .ok_or_else(||error("CTE size overflow"))?;
    if *cells>MAX_CTE_CELLS{return Err(error("CTE temporary cell limit"));}
    Ok(())
}
impl Database{
    // Type inference and evaluation must see exactly the same scope,
    // including empty relations with declared types (e.g. CTAS).
    pub(super) fn select_typed(&mut self,s:Select)->Result<(Vec<LogicalType>,ResultSet),DatabaseError>{
        self.with_ctes(s,|db,source|{
            let types=db.ctas_types(&source)?;
            let result=db.select(source)?;
            Ok((types,result))
        })
    }
    pub(super) fn with_ctes<T>(&mut self,mut s:Select,
        run:impl FnOnce(&mut Self,Select)->Result<T,DatabaseError>)->Result<T,DatabaseError>
    {
        let ctes=std::mem::take(&mut s.ctes);
        let mut backups=Vec::new();
        let result=(||{
            let mut cells=0;
            for cte in ctes{
                let name=cte.name.clone();
                let entry=self.cte_entry(cte,&mut cells)?;
                let old=self.catalog.insert(name.clone(),entry);
                backups.push((name,old));
            }
            run(self,s)
        })();
        // Includes definition errors, invalid body bindings, output
        // limits and all other ordinary failure paths.
        for (name,old) in backups.into_iter().rev(){
            self.catalog.remove(&name);
            if let Some(entry)=old{self.catalog.insert(name,entry);}
        }
        result
    }
    fn cte_entry(&mut self,cte:Cte,cells:&mut usize)->Result<Entry,DatabaseError>{
        let Cte{name:_,columns,source}=cte;
        if identity(&source){
            let table=&source.relations[0].table;
            let old=self.catalog.get(table).ok_or_else(||error(format!("unknown table {table}")))?;
            let names=names(old.names.clone(),columns)?;
            // Charge metadata coordinates, not shared row payloads.
            charge(cells,old.table.block_count().max(1),wide::width(&old.types))?;
            return Ok(Entry{
                names,types:old.types.clone(),table:old.table.query_view(cache_limit())?,
                rows:old.rows,dictionary:old.dictionary.clone(),
                defaults:vec![None;wide::width(&old.types)],not_null:old.not_null.clone(),
                checks:Vec::new(),keys:old.keys.clone(),foreign:Vec::new(),
            });
        }
        let (types,result)=self.select_typed(source)?;
        let ResultSet::Rows{columns:headings,rows}=result else{return Err(error("CTE requires rows"));};
        let names=names(headings,columns)?;
        if names.len()!=types.len()||rows.iter().any(|r|r.len()!=types.len()){
            return Err(error("CTE schema mismatch"));
        }
        charge(cells,rows.len().max(1),wide::width(&types))?;
        let rows=rows.into_iter().map(|r|r.into_iter().map(insert_input_from_value)
            .collect::<Result<Vec<_>,_>>()).collect::<Result<Vec<_>,_>>()?;
        // Build through the existing typed compressed insertion path,
        // in an isolated catalog with no FK/transaction/WAL side effects.
        let mut stage=Database::new(self.limits);
        let temp="_cte_value".to_owned();
        stage.execute_statement(Statement::Create(temp.clone(),
            names.into_iter().zip(types).map(|(n,t)|(n,t,None,false)).collect(),
            Vec::new(),Vec::new(),Vec::new()))?;
        stage.execute_statement(Statement::Insert(temp.clone(),None,rows,sql::ConflictAction::Error))?;
        stage.catalog.remove(&temp).ok_or_else(||error("missing CTE result"))
    }
}
