//! External repartitioning for windows with independent partition domains.
//! Each stage evaluates complete partitions with the native window kernel.
//! Intermediate rows retain their source ordinal and previously evaluated
//! values. QUALIFY runs only after every window stage has finished.
use super::*;
use crate::database::{SortKey,compare_rows};
use crate::sql::{Scalar,WindowSpec};
use spill::{SpillBuilder,SortResult};
use hash_spill::{Cursor,OrderedRows};

fn call(item:&Item)->Option<(WindowSpec,&[Scalar])>{
    if let Item::Expression(Scalar::BinaryCall(crate::blob::Function::Window(spec),args))=item{Some((*spec,args))}
    else{None}
}
pub(super) struct Domain{keys:Vec<Name>,items:Vec<usize>}
pub(super) fn domains(q:&Select)->Option<Vec<Domain>>{
    if q.relations.len()!=1||q.qualify.as_ref().is_some_and(has_subquery)||q.distinct.is_some()||grouped(q){return None;}
    let alias=&q.relations[0].alias;
    let mut groups=Vec::<Domain>::new();
    for (i,item) in q.items.iter().enumerate(){
        let Some((spec,args))=call(item)else{
            if !matches!(item,Item::Column(_)|Item::Star){return None;}
            continue;
        };
        let payload=spec.kind.payload_count();
        let start=payload+usize::from(spec.offset_arg)+usize::from(spec.default_arg)+usize::from(spec.filtered);
        let end=start.checked_add(usize::from(spec.partitions))?;
        if end>args.len()||args[..payload].iter().any(|a|!matches!(a,Scalar::Column(_)))||
            args[payload..start].iter().any(|a|!stream_scalar(a))||args[start..].iter().any(|a|!matches!(a,Scalar::Column(_))){return None;}
        let mut keys=Vec::new();
        for arg in &args[start..end]{
            let Scalar::Column(n)=arg else{return None;};
            if n.qualifier.as_ref().is_some_and(|a|a!=alias){return None;}
            keys.push(Name{qualifier:Some(alias.clone()),column:n.column.clone()});
        }
        // Partition-key order and repeated keys do not alter membership.
        keys.sort_by(|a,b|a.column.cmp(&b.column));keys.dedup();
        if let Some(group)=groups.iter_mut().find(|g|g.keys==keys){group.items.push(i);}
        else{groups.push(Domain{keys,items:vec![i]});}
    }
    (!groups.is_empty()).then_some(groups)
}
pub(super) fn projection(q:&Select,schema:&Schema)->Result<Vec<usize>,DatabaseError>{
    let alias=&q.relations[0].alias;let mut needed=BTreeSet::new();
    for item in &q.items{
        match item{
            Item::Star=>needed.extend(0..schema.fields().len()),
            Item::Column(n)=>{needed.insert(bind_name(n,schema,alias)?);}
            _=>{
                let (_,args)=call(item).ok_or_else(||error("unsupported window projection"))?;
                for arg in args{scalar_columns(arg,schema,alias,&mut needed)?;}
            }
        }
    }
    if needed.is_empty(){if schema.fields().is_empty(){return Err(error("empty window schema"));}needed.insert(0);}
    Ok(needed.into_iter().collect())
}
struct Stage{query:Select,keys:Vec<SortKey>,types:Vec<T>}
pub(super) struct PartitionWindowPlan{
    base:ArrowSqlScan,table:String,stages:Vec<Stage>,visible:Vec<usize>,
    qualify:Option<Condition>,columns:Vec<String>,types:Vec<T>,
    output_order:Vec<SortKey>,limits:Limits,
}
fn internal_schema(types:&[T])->Result<SchemaRef,DatabaseError>{
    // Spool fields are private positions, not SQL identifiers.
    let names=(0..types.len()).map(|i|format!("rd_window_{i}")).collect::<Vec<_>>();
    arrow_schema(&names,types,&vec![true;types.len()]).map_err(arrow_error)
}
impl PartitionWindowPlan{
    pub(super) fn new(base:ArrowSqlScan,query:Select,table:&str,domains:Vec<Domain>,
        columns:Vec<String>,types:Vec<T>,output_order:Vec<SortKey>,limits:Limits)->Result<Self,DatabaseError>{
        let alias=&query.relations[0].alias;
        let width=base.types.len();
        let mut visible=Vec::new();let mut item_positions=vec![None;query.items.len()];
        for (i,item) in query.items.iter().enumerate(){
            match item{
                Item::Star=>visible.extend((0..width).map(Some)),
                Item::Column(n)=>visible.push(Some(bind_name(n,base.output.as_ref(),alias)?)),
                _=>{item_positions[i]=Some(visible.len());visible.push(None);}
            }
        }
        if visible.len()!=types.len()||columns.len()!=types.len(){return Err(error("window output width mismatch"));}
        let mut stages=Vec::new();let mut next=width+1; // source ordinal at width
        for domain in domains{
            let keys=domain.keys.iter().map(|n|bind_name(n,base.output.as_ref(),alias).map(|i|(i,false,true))).collect::<Result<Vec<_>,_>>()?;
            let mut stage=query.clone();stage.qualify=None;stage.filter=None;stage.order.clear();stage.offset=0;stage.limit=None;
            stage.items=domain.items.iter().map(|&i|query.items[i].clone()).collect();
            stage.aliases=vec![None;stage.items.len()];stage.distinct_args=vec![false;stage.items.len()];
            let mut stage_types=Vec::new();
            for i in domain.items{
                let pos=item_positions[i].ok_or_else(||error("missing window output slot"))?;
                visible[pos]=Some(next);next+=1;stage_types.push(types[pos]);
            }
            stages.push(Stage{query:stage,keys,types:stage_types});
        }
        let visible=visible.into_iter().collect::<Option<Vec<_>>>().ok_or_else(||error("unbound window output slot"))?;
        Ok(Self{base,table:table.into(),stages,visible,qualify:query.qualify,columns,types,output_order,limits})
    }
    pub(super) fn execute(mut self)->Result<SortResult,DatabaseError>{
        let width=self.base.types.len();let source_schema=self.base.output.clone();let source_types=self.base.types.clone();
        let mut spool_types=source_types.clone();spool_types.push(T::BigInt);
        let run_rows=self.limits.max_factor_rows.min(65_536);
        let keys_for=|stage:&Stage|{let mut keys=stage.keys.clone();keys.push((width,false,false));keys};
        let mut input=SpillBuilder::new(internal_schema(&spool_types)?,spool_types.clone(),keys_for(&self.stages[0]),run_rows);
        let mut ordinal=0i64;
        while let Some((rows,_))=self.base.next_rows_inner(false)?{
            for mut row in rows{
                row.push(Value::Integer(i128::from(ordinal)));
                ordinal=ordinal.checked_add(1).ok_or_else(||error("streamed window ordinal overflow"))?;
                input.push(row)?;
            }
        }
        let mut source=Cursor::new(input.finish()?);
        let row_limit=self.limits.max_table_rows.min(self.limits.max_result_rows);
        for (i,stage) in self.stages.iter().enumerate(){
            spool_types.extend_from_slice(&stage.types);
            let order=self.stages.get(i+1).map_or_else(||vec![(width,false,false)],keys_for);
            let mut output=SpillBuilder::new(internal_schema(&spool_types)?,spool_types.clone(),order,run_rows);
            let mut pending=source.next()?;
            while let Some(first)=pending.take(){
                let mut rows=Vec::new();let mut bytes=0usize;let mut current=Some(first);
                while let Some(row)=current.take(){
                    bytes=bytes.saturating_add(row.iter().map(row_charge).fold(64usize,usize::saturating_add));
                    if rows.len()>=row_limit||bytes>MAX_BATCH_BYTES/4{return Err(error("streamed window partition resource limit"));}
                    if !matches!(row.get(width),Some(Value::Integer(_))){return Err(error("streamed window ordinal missing"));}
                    rows.push(row);
                    if let Some(next)=source.next()?{
                        if compare_rows(&rows[0],&next,&stage.keys).is_eq(){current=Some(next);}
                        else{pending=Some(next);break;}
                    }
                }
                // Only base columns enter the native catalog. Earlier
                // stage outputs are carried separately, so they cannot
                // shadow original input names or alter later bindings.
                let base_rows=rows.iter().map(|r|r[..width].to_vec()).collect::<Vec<_>>();
                let mut db=Database::new(self.limits);
                let batches=base_rows.chunks(crate::query::BLOCK_ROWS).map(|r|batch_from_rows(source_schema.clone(),&source_types,r));
                import_scan_table(&mut db,&self.table,RecordBatchIterator::new(batches,source_schema.clone()))?;
                let (types,result)=db.select_typed(stage.query.clone())?;
                let ResultSet::Rows{rows:computed,..}=result else{return Err(error("streamed window requires rows"));};
                if types!=stage.types||computed.len()!=rows.len(){return Err(error("streamed window result shape changed"));}
                // No outer ORDER BY, QUALIFY or LIMIT in a stage: the
                // native kernel emits its rows in original input order.
                for (mut row,values) in rows.into_iter().zip(computed){row.extend(values);output.push(row)?;}
            }
            drop(source);source=Cursor::new(output.finish()?);
        }
        let mut output=OrderedRows::new(&self.columns,&self.types,self.output_order.clone(),self.limits)?;
        let mut db=Database::new(self.limits);
        // QUALIFY may refer to calls from different partition domains.
        // Validate its names even for an empty source.
        if let Some(predicate)=&self.qualify{
            db.qualify_window_rows(predicate.clone(),&self.columns,&self.types,Vec::new())?;
        }
        loop{
            let mut rows=Vec::new();let mut bytes=0usize;
            while rows.len()<crate::query::BLOCK_ROWS.min(self.limits.max_result_rows.max(1)){
                let Some(row)=source.next()?else{break;};
                let mut projected=self.visible.iter().map(|&i|row[i].clone()).collect::<Vec<_>>();
                projected.push(row[width].clone());
                bytes=bytes.saturating_add(projected.iter().map(row_charge).fold(64usize,usize::saturating_add));
                if bytes>MAX_BATCH_BYTES/4{return Err(error("streamed window output batch limit"));}
                rows.push(projected);
            }
            if rows.is_empty(){break;}
            if let Some(predicate)=&self.qualify{rows=db.qualify_window_rows(predicate.clone(),&self.columns,&self.types,rows)?;}
            for mut row in rows{
                let Some(Value::Integer(n))=row.pop()else{return Err(error("streamed window result ordinal missing"));};
                output.push(row,i64::try_from(n).map_err(|_|error("window ordinal overflow"))?)?;
            }
        }
        drop(source);output.finish()
    }
}
