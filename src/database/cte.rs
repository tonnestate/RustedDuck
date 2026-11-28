//! Statement-local CTEs, including bounded delta recursion. The scope restores shadowed
//! catalog entries on every Result path; SELECTs cannot mutate them.
//! Simple identity CTEs reuse immutable codecs and disk directories.
use super::{cache_limit,error,insert_input_from_value,Database,DatabaseError,Entry,
    LogicalType,ResultSet,Statement};
use crate::sql::{self,Cte,Item,Select};
use crate::wide;
use std::collections::{BTreeMap,BTreeSet,HashSet,HashMap};
use crate::predicate::PredicateBlock;
use crate::query::{BLOCK_ROWS,QueryError};
use super::Value;
use crate::sql::{Agg,SetKind};
use std::cmp::Ordering;

const MAX_CTE_CELLS:usize=8_388_608;
const MAX_ROUNDS:usize=1024;
const MAX_RECURSIVE_CANDIDATE_CELLS:usize=8_388_608;
const MAX_RECURRING_RECODE_CELLS:usize=64*1024*1024;
fn references(s:&Select,name:&str)->usize{
    s.relations.iter().filter(|r|r.table==name).count()+s.set_ops.iter().map(|(_,rhs)|references(rhs,name)).sum::<usize>()
}

type Row=Vec<Value>;
struct Keyed{
    columns:Vec<usize>,
    index:HashMap<Row,usize>,
    // MIN/MAX are closed over the anchor's logical type. No
    // widened result domain or hidden aggregate state is necessary.
    payload:Vec<(usize,Agg)>,
}
// Merge one candidate into the accumulated payload. Unspecified
// payloads are LAST (including NULL), MIN/MAX ignore NULL. Comparison
// is in the logical domain, not in dictionary or wide physical lanes.
fn merge_payload(prior:&Row,mut candidate:Row,aggregates:&[(usize,Agg)])->Row{
    for &(i,kind) in aggregates{
        let old=&prior[i];let new=&candidate[i];
        if *old!=Value::Null&&( *new==Value::Null ||
            super::compare_values(old,new,kind==Agg::Max,false)==Ordering::Less){
            candidate[i]=old.clone();
        }
    }
    candidate
}
impl Keyed{
    fn key(&self,row:&Row)->Row{self.columns.iter().map(|&i|row[i].clone()).collect()}
}
struct RecursionState{
    rows:Vec<Row>,
    // Stable slots whose final logical payload changed in this epoch.
    dirty:Vec<usize>,
    seen:HashSet<Row>,
    keyed:Option<Keyed>,
    all:bool,
    max_rows:usize,
    width:usize,
    work:usize,
}
impl RecursionState{
    fn new(key:Option<Vec<usize>>,all:bool,max_rows:usize,width:usize)->Self{
        Self{rows:Vec::new(),dirty:Vec::new(),seen:HashSet::new(),keyed:key.map(|columns|Keyed{columns,index:HashMap::new(),payload:Vec::new()}),
            all,max_rows:max_rows.min(MAX_CTE_CELLS/width.max(1)),width,work:0}
    }
    fn admit(&mut self,rows:Vec<Row>,types:&[LogicalType])->Result<Vec<Row>,DatabaseError>{
        self.work=self.work.checked_add(rows.len().checked_mul(self.width).ok_or_else(||error("recursive work overflow"))?)
            .ok_or_else(||error("recursive work overflow"))?;
        if self.work>MAX_RECURSIVE_CANDIDATE_CELLS{return Err(error("recursive candidate cell limit"));}
        self.dirty.clear();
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
                if let Some(&slot)=slots.get(&key){
                    let merged=merge_payload(&final_rows[slot].1,row,&keyed.payload);
                    final_rows[slot].1=merged;
                }else{
                    // Fold the previous epoch state exactly once,
                    // then every candidate including duplicates.
                    let row=if let Some(&slot)=keyed.index.get(&key){
                        merge_payload(&self.rows[slot],row,&keyed.payload)
                    }else{row};
                    slots.insert(key.clone(),final_rows.len());final_rows.push((key,row));
                }
            }
            for (key,row) in final_rows{
                if let Some(&slot)=keyed.index.get(&key){
                    if self.rows[slot]!=row{
                        if !self.all{delta.push(row.clone());}
                        self.rows[slot]=row;
                        self.dirty.push(slot);
                    }
                }else{
                    if self.rows.len()>=self.max_rows{return Err(error("recursive CTE result limit"));}
                    keyed.index.insert(key,self.rows.len());
                    if !self.all{delta.push(row.clone());}
                    self.dirty.push(self.rows.len());
                    self.rows.push(row);
                }
            }
        }else{
            for row in rows{
                let row=super::set_ops::normalize_row(row,types)?;
                if !self.all&&!self.seen.insert(row.clone()){continue;}
                if self.rows.len()>=self.max_rows{return Err(error("recursive CTE result limit"));}
                self.dirty.push(self.rows.len());
                self.rows.push(row.clone());delta.push(row);
            }
        }
        Ok(delta)
    }
}

// Apply only the final dirty slots to a private, memory-only relation.
// Full blocks have stable coordinates; new slots extend the last
// block or start the next. No SQL scan or key lookup is needed here.
// Dictionary codes are append-only for the lifetime of the relation.
fn sync_recurring(entry:&mut Entry,state:&RecursionState,work:&mut usize)->Result<(),DatabaseError>{
    if entry.table.disk_count()!=0||entry.rows>state.rows.len()||entry.table.column_count()!=state.width{
        return Err(error("invalid recurring block layout"));
    }
    let width=state.width;
    let mut patches=BTreeMap::<usize,BTreeMap<usize,Vec<Option<i64>>>>::new();
    for &slot in &state.dirty{
        let row=state.rows.get(slot).ok_or_else(||error("invalid recurring slot"))?;
        if row.len()!=entry.types.len(){return Err(error("recurring row width mismatch"));}
        let mut physical=Vec::with_capacity(width);
        for (&ty,value) in entry.types.iter().zip(row){
            let sql::InsertCell::Value(input)=insert_input_from_value(value.clone())?else{
                return Err(error("invalid recurring cell"));
            };
            physical.extend(entry.dictionary.encode(ty,input).map_err(DatabaseError::Sql)?);
        }
        if physical.len()!=width{return Err(error("recurring physical width mismatch"));}
        patches.entry(slot/BLOCK_ROWS).or_default().insert(slot%BLOCK_ROWS,physical);
    }
    for (id,patch) in patches{
        let start=id.checked_mul(BLOCK_ROWS).ok_or(QueryError::Overflow)?;
        let n=state.rows.len().saturating_sub(start).min(BLOCK_ROWS);
        let old=entry.table.blocks.get(id);
        let old_n=old.map_or(0,|b|b.row_count());
        if n==0||old_n>n||id>entry.table.blocks.len()||
            patch.keys().any(|&i|i>=n)||(old_n..n).any(|i|!patch.contains_key(&i)){
            return Err(error("invalid recurring slot patch"));
        }
        let mut columns=Vec::with_capacity(width);
        let mut changed=n!=old_n;
        for lane in 0..width{
            let previous=old.and_then(|b|b.column(lane));
            if let Some(c)=previous{
                if n==old_n&&patch.iter().all(|(&i,v)|c.get(i)==v[lane]){
                    columns.push(c.clone());continue;
                }
            }
            changed=true;
            *work=work.checked_add(n).ok_or(QueryError::Overflow)?;
            if *work>MAX_RECURRING_RECODE_CELLS{return Err(error("recurring column recode cell limit"));}
            let values=(0..n).map(|i|{
                if let Some(v)=patch.get(&i){v[lane]}
                else{previous.expect("existing recurring column").get(i)}
            }).collect();
            columns.push(crate::representation::choose(values));
        }
        if !changed{continue;}
        let block=PredicateBlock::from_columns(n,columns,cache_limit()).map_err(QueryError::from)?;
        if id==entry.table.blocks.len(){entry.table.blocks.push(block);}
        else{entry.table.blocks[id]=block;}
    }
    entry.rows=state.rows.len();
    Ok(())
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
        let Cte{name:_,columns,source,recursive:_,key:_,payload:_}=cte;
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
        let Cte{name,columns,mut source,key,payload,..}=cte;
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
        if !payload.is_empty(){
            let keyed=state.keyed.as_mut().ok_or_else(||error("recursive aggregate requires USING KEY"))?;
            let mut bound=BTreeSet::new();
            for (name,kind) in payload{
                let i=names.iter().position(|n|n==&name).ok_or_else(||error("unknown recursive payload column"))?;
                if keyed.columns.contains(&i)||!bound.insert(i){
                    return Err(error("recursive aggregate cannot target a key or duplicate payload"));
                }
                keyed.payload.push((i,kind));
            }
        }
        let mut delta=state.admit(rows,&types)?;
        let backup=self.catalog.remove(&name);
        let recurring_backup=self.catalog.remove(&recurring);
        let mut recode_work=0;
        let result=(||{
            for round in 0..=MAX_ROUNDS{
                let empty=delta.is_empty();
                let frontier=self.build_cte(names.clone(),types.clone(),std::mem::take(&mut delta))?;
                self.catalog.insert(name.clone(),frontier);
                // Allocate the recurring relation once. Each next
                // epoch patches only the slots admitted after the
                // preceding SELECT; the SELECT sees a complete snapshot.
                if use_recurring!=0{
                    if round==0{
                        let snapshot=self.build_cte(names.clone(),types.clone(),Vec::new())?;
                        self.catalog.insert(recurring.clone(),snapshot);
                    }
                    let snapshot=self.catalog.get_mut(&recurring).ok_or_else(||error("missing recurring state"))?;
                    sync_recurring(snapshot,&state,&mut recode_work)?;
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
            if use_recurring!=0{
                // The last synchronized recurring entry already holds
                // the final state; transfer it without another recode.
                self.catalog.remove(&recurring).ok_or_else(||error("missing final recurring state"))
            }else{
                self.build_cte(names,types.clone(),state.rows)
            }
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
    fn aggregate_payloads_fold_prior_and_all_candidates(){
        let types=[LogicalType::BigInt;4];
        let r=|a,b,c,d|vec![Value::Integer(a),b,c,d];
        let v=Value::Integer;
        let mut s=RecursionState::new(Some(vec![0]),false,10,4);
        s.keyed.as_mut().unwrap().payload=vec![(1,Agg::Min),(2,Agg::Max)];
        let initial=r(1,v(8),Value::Null,v(1));
        assert_eq!(s.admit(vec![initial],&types).unwrap().len(),1);
        let expected=r(1,v(3),v(9),Value::Null);
        assert_eq!(s.admit(vec![r(1,v(3),v(9),v(2)),r(1,v(7),Value::Null,Value::Null)],&types).unwrap(),vec![expected.clone()]);
        assert_eq!(s.rows,vec![expected.clone()]);
        assert!(s.admit(vec![r(1,Value::Null,v(4),Value::Null)],&types).unwrap().is_empty());
        assert!(s.dirty.is_empty());
        assert_eq!(s.rows,vec![expected]);
    }
    #[test]
    fn aggregate_union_all_forwards_raw_inputs_and_syncs_final_values(){
        let db=Database::default();
        let types=vec![LogicalType::BigInt,LogicalType::UHugeInt];
        let mut s=RecursionState::new(Some(vec![0]),true,10,3);
        s.keyed.as_mut().unwrap().payload=vec![(1,Agg::Max)];
        let mut e=db.build_cte(vec!["k".into(),"v".into()],types.clone(),Vec::new()).unwrap();
        let mut work=0;
        let high=vec![Value::Integer(1),Value::Unsigned(u128::MAX)];
        let low=vec![Value::Integer(1),Value::Unsigned(0)];
        let candidates=vec![high.clone(),low.clone()];
        assert_eq!(s.admit(candidates.clone(),&types).unwrap(),candidates);
        sync_recurring(&mut e,&s,&mut work).unwrap();
        let before=work;
        assert_eq!(s.admit(vec![low.clone()],&types).unwrap(),vec![low]);
        sync_recurring(&mut e,&s,&mut work).unwrap();
        assert_eq!(work,before);
        assert_eq!(s.rows,vec![high.clone()]);
        assert_eq!(super::super::wide_select::read_value_at(&e.table.blocks[0],types[1],&e.dictionary,1,0),high[1]);
    }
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
    fn recurring_patches_preserve_slots_and_only_recode_changed_lanes(){
        let db=Database::default();
        let types=vec![LogicalType::BigInt;2];
        let mut s=RecursionState::new(Some(vec![0]),false,10_000,2);
        let mut e=db.build_cte(vec!["k".into(),"v".into()],types.clone(),Vec::new()).unwrap();
        let mut work=0;
        s.admit((0..BLOCK_ROWS+1).map(|i|row(i as i128,7)).collect(),&types).unwrap();
        sync_recurring(&mut e,&s,&mut work).unwrap();
        assert_eq!(e.table.block_count(),2);
        let before=work;
        s.admit(vec![row(0,9),row(BLOCK_ROWS as i128,7)],&types).unwrap();
        sync_recurring(&mut e,&s,&mut work).unwrap();
        assert_eq!(work-before,BLOCK_ROWS);
        assert_eq!(e.table.blocks[0].column(0).unwrap().get(0),Some(0));
        assert_eq!(e.table.blocks[0].column(1).unwrap().get(0),Some(9));
        assert_eq!(e.table.blocks[1].column(1).unwrap().get(0),Some(7));
        let before=work;
        s.admit(vec![row((BLOCK_ROWS+1) as i128,8)],&types).unwrap();
        sync_recurring(&mut e,&s,&mut work).unwrap();
        assert_eq!(work-before,4);
        assert_eq!(e.table.blocks[1].row_count(),2);
        assert_eq!(e.table.blocks[1].column(1).unwrap().get(1),Some(8));
        let before=work;
        assert!(s.admit(vec![row(0,10),row(0,9)],&types).unwrap().is_empty());
        sync_recurring(&mut e,&s,&mut work).unwrap();
        assert_eq!(work,before);
        assert_eq!(e.rows,BLOCK_ROWS+2);
    }
    #[test]
    fn recurring_all_updates_last_payload_but_preserves_frontier_multiplicity(){
        let db=Database::default();
        let types=vec![LogicalType::BigInt;2];
        let mut s=RecursionState::new(Some(vec![0]),true,100,2);
        let mut e=db.build_cte(vec!["k".into(),"v".into()],types.clone(),Vec::new()).unwrap();
        let mut work=0;
        assert_eq!(s.admit(vec![row(1,2),row(1,3)],&types).unwrap().len(),2);
        sync_recurring(&mut e,&s,&mut work).unwrap();
        assert_eq!(e.rows,1);
        assert_eq!(e.table.blocks[0].column(1).unwrap().get(0),Some(3));
        let before=work;
        assert_eq!(s.admit(vec![row(1,4),row(1,3)],&types).unwrap().len(),2);
        sync_recurring(&mut e,&s,&mut work).unwrap();
        assert_eq!(work,before);
    }
    #[test]
    fn recurring_append_only_text_and_wide_coordinates(){
        let db=Database::default();
        let types=vec![LogicalType::Varchar,LogicalType::UHugeInt];
        let mut s=RecursionState::new(None,true,100,3);
        let mut e=db.build_cte(vec!["s".into(),"v".into()],types.clone(),Vec::new()).unwrap();
        let mut work=0;
        let a=vec![Value::Text("z".into()),Value::Unsigned(u128::MAX)];
        let b=vec![Value::Text("a".into()),Value::Unsigned(0)];
        s.admit(vec![a.clone()],&types).unwrap();sync_recurring(&mut e,&s,&mut work).unwrap();
        s.admit(vec![b.clone(),vec![Value::Null,Value::Null]],&types).unwrap();
        sync_recurring(&mut e,&s,&mut work).unwrap();
        let block=&e.table.blocks[0];
        let read=|i|vec![super::super::wide_select::read_value_at(block,types[0],&e.dictionary,0,i),
            super::super::wide_select::read_value_at(block,types[1],&e.dictionary,1,i)];
        assert_eq!(read(0),a);assert_eq!(read(1),b);assert_eq!(read(2),vec![Value::Null,Value::Null]);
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
