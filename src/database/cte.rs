//! Statement-local CTEs, including bounded delta recursion. The scope restores shadowed
//! catalog entries on every Result path; SELECTs cannot mutate them.
//! Simple identity CTEs reuse immutable codecs and disk directories.
use super::{cache_limit,error,insert_input_from_value,Database,DatabaseError,Entry,
    LogicalType,ResultSet,Statement};
use crate::sql::{self,Cte,Item,Select};
use crate::wide;
use std::collections::{BTreeSet,HashSet};
use super::Value;
use crate::sql::SetKind;

const MAX_CTE_CELLS:usize=8_388_608;
const MAX_ROUNDS:usize=1024;
const MAX_RECURSIVE_CANDIDATE_CELLS:usize=8_388_608;
fn references(s:&Select,name:&str)->usize{
    s.relations.iter().filter(|r|r.table==name).count()+s.set_ops.iter().map(|(_,rhs)|references(rhs,name)).sum::<usize>()
}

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
        if cte.recursive&&references(&cte.source,&cte.name)!=0{return self.recursive_entry(cte,cells);}
        let Cte{name:_,columns,source,recursive:_}=cte;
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
        self.build_cte(names,types,rows)
    }

    fn build_cte(&self,names:Vec<String>,types:Vec<LogicalType>,rows:Vec<Vec<Value>>)->Result<Entry,DatabaseError>{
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

    // The anchor fixes the logical domains. The recursive relation is
    // the current frontier only, not the accumulated result.
    fn recursive_entry(&mut self,cte:Cte,cells:&mut usize)->Result<Entry,DatabaseError>{
        let Cte{name,columns,mut source,..}=cte;
        if source.set_ops.len()!=1||!source.order.is_empty()||source.limit.is_some()||source.offset!=0{
            return Err(error("recursive CTE requires anchor UNION [ALL] recursive term"));
        }
        let (op,term)=source.set_ops.pop().expect("checked recursive shape");
        if op.kind!=SetKind::Union||op.by_name||references(&source,&name)!=0||
            references(&term,&name)!=1||!term.set_ops.is_empty()||!term.ctes.is_empty(){
            return Err(error("recursive CTE requires one self reference in the recursive SELECT"));
        }
        let (types,result)=self.select_typed(source)?;
        let ResultSet::Rows{columns:headings,rows}=result else{return Err(error("recursive anchor requires rows"));};
        let names=names(headings,columns)?;
        if names.len()!=types.len(){return Err(error("recursive anchor width mismatch"));}
        let width=wide::width(&types);
        let mut work=0;
        let mut all=Vec::<Vec<Value>>::new();
        let mut seen=HashSet::<Vec<Value>>::new();
        let mut delta=Vec::new();
        let max_rows=self.limits.max_table_rows;
        let mut append=|rows:Vec<Vec<Value>>,all:&mut Vec<Vec<Value>>,delta:&mut Vec<Vec<Value>>,work:&mut usize|
            ->Result<(),DatabaseError>{
            *work=work.checked_add(rows.len().checked_mul(width).ok_or_else(||error("recursive work overflow"))?)
                .ok_or_else(||error("recursive work overflow"))?;
            if *work>MAX_RECURSIVE_CANDIDATE_CELLS{return Err(error("recursive candidate cell limit"));}
            for row in rows{
                let row=super::set_ops::normalize_row(row,&types)?;
                if !op.all&&!seen.insert(row.clone()){continue;}
                if all.len()>=max_rows||all.len()>=MAX_CTE_CELLS/width.max(1){
                    return Err(error("recursive CTE result limit"));
                }
                all.push(row.clone());delta.push(row);
            }
            Ok(())
        };
        // Do not capture the database in the closure while using
        // mutable SELECT execution below.
        append(rows,&mut all,&mut delta,&mut work)?;
        let mut backup=self.catalog.remove(&name);
        let result=(||{
            for round in 0..=MAX_ROUNDS{
                // Install an empty typed frontier too: this binds the
                // recursive term even when the anchor returns no rows.
                let empty=delta.is_empty();
                let frontier=self.build_cte(names.clone(),types.clone(),std::mem::take(&mut delta))?;
                self.catalog.insert(name.clone(),frontier);
                if round==0{
                    let recursive_types=self.ctas_types(&term)?;
                    if super::set_ops::common_schema(&types,&recursive_types)?!=types{
                        return Err(error("recursive term requires lossless conversion to anchor types; use CAST"));
                    }
                }
                if empty{break;}
                if round==MAX_ROUNDS{return Err(error("recursive CTE iteration limit"));}
                let ResultSet::Rows{rows,..}=self.select(term.clone())?else{return Err(error("recursive term requires rows"));};
                append(rows,&mut all,&mut delta,&mut work)?;
            }
            charge(cells,all.len().max(1),width)?;
            self.build_cte(names,types.clone(),all)
        })();
        self.catalog.remove(&name);
        if let Some(old)=backup.take(){self.catalog.insert(name,old);}
        result
    }
}
