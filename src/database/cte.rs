//! Statement-local CTEs, including bounded delta recursion. The scope restores shadowed
//! catalog entries on every Result path; SELECTs cannot mutate them.
//! Simple identity CTEs reuse immutable codecs and disk directories.
use super::{cache_limit,error,insert_input_from_value,Database,DatabaseError,Entry,
    LogicalType,ResultSet,Statement};
use crate::sql::{self,Cte,Item,Select};
use crate::wide;
use std::collections::{BTreeSet,HashSet,HashMap};
use super::Value;
use crate::sql::SetKind;

const MAX_CTE_CELLS:usize=8_388_608;
const MAX_ROUNDS:usize=1024;
const MAX_RECURSIVE_CANDIDATE_CELLS:usize=8_388_608;
fn references(s:&Select,name:&str)->usize{
    s.relations.iter().filter(|r|r.table==name).count()+s.set_ops.iter().map(|(_,rhs)|references(rhs,name)).sum::<usize>()
}

type Row=Vec<Value>;
struct Keyed{
    columns:Vec<usize>,
    index:HashMap<Row,usize>,
}
impl Keyed{
    fn key(&self,row:&Row)->Row{self.columns.iter().map(|&i|row[i].clone()).collect()}
}
struct RecursionState{
    rows:Vec<Row>,
    seen:HashSet<Row>,
    keyed:Option<Keyed>,
    all:bool,
    max_rows:usize,
    width:usize,
    work:usize,
}
impl RecursionState{
    fn new(key:Option<Vec<usize>>,all:bool,max_rows:usize,width:usize)->Self{
        Self{rows:Vec::new(),seen:HashSet::new(),keyed:key.map(|columns|Keyed{columns,index:HashMap::new()}),
            all,max_rows:max_rows.min(MAX_CTE_CELLS/width.max(1)),width,work:0}
    }
    fn admit(&mut self,rows:Vec<Row>,types:&[LogicalType])->Result<Vec<Row>,DatabaseError>{
        self.work=self.work.checked_add(rows.len().checked_mul(self.width).ok_or_else(||error("recursive work overflow"))?)
            .ok_or_else(||error("recursive work overflow"))?;
        if self.work>MAX_RECURSIVE_CANDIDATE_CELLS{return Err(error("recursive candidate cell limit"));}
        let mut delta=Vec::new();
        if let Some(keyed)=&mut self.keyed{
            // Finalize each key's last payload for this epoch before
            // comparing with its old state. A transient update followed
            // by restoration is NOT a changed key under UNION.
            let mut slots=HashMap::<Row,usize>::new();
            let mut final_rows=Vec::<(Row,Row)>::new();
            for row in rows{
                let row=super::set_ops::normalize_row(row,types)?;
                if self.all{delta.push(row.clone());}
                let key=keyed.key(&row);
                if let Some(&slot)=slots.get(&key){final_rows[slot].1=row;}
                else{slots.insert(key.clone(),final_rows.len());final_rows.push((key,row));}
            }
            for (key,row) in final_rows{
                if let Some(&slot)=keyed.index.get(&key){
                    if self.rows[slot]!=row{
                        if !self.all{delta.push(row.clone());}
                        self.rows[slot]=row;
                    }
                }else{
                    if self.rows.len()>=self.max_rows{return Err(error("recursive CTE result limit"));}
                    keyed.index.insert(key,self.rows.len());
                    if !self.all{delta.push(row.clone());}
                    self.rows.push(row);
                }
            }
        }else{
            for row in rows{
                let row=super::set_ops::normalize_row(row,types)?;
                if !self.all&&!self.seen.insert(row.clone()){continue;}
                if self.rows.len()>=self.max_rows{return Err(error("recursive CTE result limit"));}
                self.rows.push(row.clone());delta.push(row);
            }
        }
        Ok(delta)
    }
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
        if cte.recursive&&(cte.key.is_some()||references(&cte.source,&cte.name)!=0||references(&cte.source,&format!("recurring.{}",cte.name))!=0){return self.recursive_entry(cte,cells);}
        let Cte{name:_,columns,source,recursive:_,key:_}=cte;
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
    // the current frontier only; recurring.<name> is the accumulated
    // snapshot at the start of the round, never a partial update.
    fn recursive_entry(&mut self,cte:Cte,cells:&mut usize)->Result<Entry,DatabaseError>{
        let Cte{name,columns,mut source,key,..}=cte;
        let recurring=format!("recurring.{name}");
        if source.set_ops.len()!=1||!source.order.is_empty()||source.limit.is_some()||source.offset!=0{
            return Err(error("recursive CTE requires anchor UNION [ALL] recursive term"));
        }
        let (op,term)=source.set_ops.pop().expect("checked recursive shape");
        let use_recurring=references(&term,&recurring);
        if op.kind!=SetKind::Union||op.by_name||references(&source,&name)!=0||
            references(&source,&recurring)!=0||references(&term,&name)!=1||use_recurring>1||
            !term.set_ops.is_empty()||!term.ctes.is_empty(){
            return Err(error("recursive CTE requires one frontier reference and at most one recurring reference"));
        }
        let (types,result)=self.select_typed(source)?;
        let ResultSet::Rows{columns:headings,rows}=result else{return Err(error("recursive anchor requires rows"));};
        let names=names(headings,columns)?;
        if names.len()!=types.len(){return Err(error("recursive anchor width mismatch"));}
        let key=key.map(|keys|{
            let mut indices=Vec::new();
            for k in keys{
                let i=names.iter().position(|n|n==&k).ok_or_else(||error("unknown recursive key column"))?;
                if indices.contains(&i){return Err(error("duplicate recursive key column"));}
                indices.push(i);
            }
            Ok::<_,DatabaseError>(indices)
        }).transpose()?;
        let width=wide::width(&types);
        let mut state=RecursionState::new(key,op.all,self.limits.max_table_rows,width);
        let mut delta=state.admit(rows,&types)?;
        let backup=self.catalog.remove(&name);
        let recurring_backup=self.catalog.remove(&recurring);
        let result=(||{
            for round in 0..=MAX_ROUNDS{
                let empty=delta.is_empty();
                let frontier=self.build_cte(names.clone(),types.clone(),std::mem::take(&mut delta))?;
                self.catalog.insert(name.clone(),frontier);
                // Only materialize the accumulated view if the term
                // actually reads it. Both inputs use the same epoch.
                if use_recurring!=0{
                    let snapshot=self.build_cte(names.clone(),types.clone(),state.rows.clone())?;
                    self.catalog.insert(recurring.clone(),snapshot);
                }
                if round==0{
                    let recursive_types=self.ctas_types(&term)?;
                    if super::set_ops::common_schema(&types,&recursive_types)?!=types{
                        return Err(error("recursive term requires lossless conversion to anchor types; use CAST"));
                    }
                }
                if empty{break;}
                if round==MAX_ROUNDS{return Err(error("recursive CTE iteration limit"));}
                let ResultSet::Rows{rows,..}=self.select(term.clone())?else{return Err(error("recursive term requires rows"));};
                delta=state.admit(rows,&types)?;
            }
            charge(cells,state.rows.len().max(1),width)?;
            self.build_cte(names,types.clone(),state.rows)
        })();
        self.catalog.remove(&name);self.catalog.remove(&recurring);
        if let Some(old)=backup{self.catalog.insert(name,old);}
        if let Some(old)=recurring_backup{self.catalog.insert(recurring,old);}
        result
    }
}

#[cfg(test)]
mod keyed_state_tests{
    use super::*;
    fn row(k:i128,v:i128)->Row{vec![Value::Integer(k),Value::Integer(v)]}
    #[test]
    fn keyed_union_compares_final_epoch_not_transient_payload(){
        let types=[LogicalType::BigInt;2];
        let mut s=RecursionState::new(Some(vec![0]),false,10,2);
        assert_eq!(s.admit(vec![row(1,2),row(1,3)],&types).unwrap(),vec![row(1,3)]);
        assert!(s.admit(vec![row(1,4),row(1,3)],&types).unwrap().is_empty());
        assert_eq!(s.admit(vec![row(1,2),row(2,7)],&types).unwrap(),vec![row(1,2),row(2,7)]);
        assert_eq!(s.rows,vec![row(1,2),row(2,7)]);
    }
    #[test]
    fn keyed_union_all_forwards_every_candidate_even_unchanged(){
        let types=[LogicalType::BigInt;2];
        let mut s=RecursionState::new(Some(vec![0]),true,10,2);
        let candidates=vec![row(1,2),row(1,3),row(1,3)];
        assert_eq!(s.admit(candidates.clone(),&types).unwrap(),candidates);
        assert_eq!(s.rows,vec![row(1,3)]);
        assert_eq!(s.admit(vec![row(1,3)],&types).unwrap(),vec![row(1,3)]);
    }
}
