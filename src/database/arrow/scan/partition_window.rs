//! Repartition streamed rows by a common window PARTITION BY key.
//! Native window execution handles all admitted frame/peer semantics.
//! An internal source ordinal restores original row order afterwards.
use super::*;
use crate::database::{SortKey,compare_rows};
use crate::sql::{Scalar,WindowSpec};
use spill::{SpillBuilder,SortResult,SpillMerge};

fn call(item:&Item)->Option<(WindowSpec,&[Scalar])>{
    if let Item::Expression(Scalar::BinaryCall(crate::blob::Function::Window(spec),args))=item{Some((*spec,args))}
    else{None}
}
// Restrict to a common partition domain. Different order keys and
// frames are fine because the native evaluator computes each group.
pub(super) fn keys(q:&Select)->Option<Vec<Name>>{
    if q.qualify.is_some()||q.distinct.is_some()||grouped(q){return None;}
    let mut keys:Option<Vec<Name>>=None;
    for item in &q.items{
        let Some((spec,args))=call(item)else{
            if !matches!(item,Item::Column(_)|Item::Star){return None;}
            continue;
        };
        let payload=spec.kind.payload_count();
        let start=payload+usize::from(spec.offset_arg)+usize::from(spec.default_arg)+usize::from(spec.filtered);
        let end=start.checked_add(usize::from(spec.partitions))?;
        if end>args.len()||args[..payload].iter().any(|a|!matches!(a,Scalar::Column(_)))||
            args[payload..start].iter().any(|a|!stream_scalar(a))||args[start..].iter().any(|a|!matches!(a,Scalar::Column(_))){return None;}
        let current=args[start..end].iter().map(|a|if let Scalar::Column(n)=a{n.clone()}else{unreachable!()}).collect::<Vec<_>>();
        if let Some(old)=keys.as_ref(){
            if old.len()!=current.len()||old.iter().zip(&current).any(|(a,b)|a.column!=b.column||
                a.qualifier.as_ref().is_some_and(|x|x!=&q.relations[0].alias)||
                b.qualifier.as_ref().is_some_and(|x|x!=&q.relations[0].alias)){return None;}
        }else{keys=Some(current);}
    }
    keys
}
enum Cursor{Memory(std::vec::IntoIter<Vec<Value>>),Disk(SpillMerge)}
impl Cursor{
    fn new(result:SortResult)->Self{
        match result{SortResult::Memory(r)=>Self::Memory(r.into_iter()),SortResult::Disk(r)=>Self::Disk(r)}
    }
    fn next(&mut self)->Result<Option<Vec<Value>>,DatabaseError>{
        match self{Self::Memory(r)=>Ok(r.next()),Self::Disk(r)=>r.pop()}
    }
}
fn ordinal_schema(columns:&[String],types:&[T])->Result<(SchemaRef,Vec<T>),DatabaseError>{
    let mut columns=columns.to_vec();columns.push("__rd_window_sequence".into());
    let mut types=types.to_vec();types.push(T::BigInt);
    let schema=arrow_schema(&columns,&types,&vec![true;types.len()]).map_err(arrow_error)?;
    Ok((schema,types))
}
pub(super) struct PartitionWindowPlan{
    base:ArrowSqlScan,query:Select,table:String,partition:Vec<SortKey>,
    columns:Vec<String>,types:Vec<T>,output_order:Vec<SortKey>,limits:Limits,
}
impl PartitionWindowPlan{
    pub(super) fn new(base:ArrowSqlScan,query:Select,table:&str,keys:Vec<Name>,
        columns:Vec<String>,types:Vec<T>,output_order:Vec<SortKey>,limits:Limits)->Result<Self,DatabaseError>{
        let alias=&query.relations[0].alias;
        let partition=keys.iter().map(|n|bind_name(n,base.output.as_ref(),alias).map(|i|(i,false,true))).collect::<Result<Vec<_>,_>>()?;
        Ok(Self{base,query,table:table.into(),partition,columns,types,output_order,limits})
    }
    pub(super) fn execute(mut self)->Result<SortResult,DatabaseError>{
        let input_types=self.base.types.clone();
        let input_schema=self.base.output.clone();
        let (tagged_schema,tagged_types)=ordinal_schema(&self.base.columns,&input_types)?;
        let mut keys=self.partition.clone();keys.push((input_types.len(),false,false));
        let run_rows=self.limits.max_factor_rows.min(65_536);
        let mut input=SpillBuilder::new(tagged_schema,tagged_types,keys,run_rows);
        let mut ordinal=0i64;
        while let Some((rows,_))=self.base.next_rows_inner(false)?{
            for mut row in rows{
                row.push(Value::Integer(i128::from(ordinal)));
                ordinal=ordinal.checked_add(1).ok_or_else(||error("streamed window ordinal overflow"))?;
                input.push(row)?;
            }
        }
        let mut input=Cursor::new(input.finish()?);
        let (output_schema,output_types)=ordinal_schema(&self.columns,&self.types)?;
        let mut output_keys=self.output_order.clone();output_keys.push((self.types.len(),false,false));
        let mut output=SpillBuilder::new(output_schema,output_types,output_keys,run_rows);
        let mut pending=input.next()?;
        // Bound each complete partition independently. The native
        // window kernel also enforces its own cell/work constraints.
        let row_limit=self.limits.max_table_rows.min(self.limits.max_result_rows);
        while let Some(first)=pending.take(){
            let mut rows=Vec::new();let mut ordinals=Vec::new();let mut bytes=0usize;
            let mut current=Some(first);
            while let Some(mut row)=current.take(){
                bytes=bytes.saturating_add(row.iter().map(row_charge).fold(64usize,usize::saturating_add));
                if rows.len()>=row_limit||bytes>MAX_BATCH_BYTES/4{return Err(error("streamed window partition resource limit"));}
                let seq=row.pop().ok_or_else(||error("streamed window ordinal missing"))?;
                ordinals.push(seq);rows.push(row);
                let next=input.next()?;
                if let Some(next)=next{
                    if compare_rows(&rows[0],&next,&self.partition).is_eq(){current=Some(next);}
                    else{pending=Some(next);break;}
                }
            }
            let mut db=Database::new(self.limits);
            let batches=rows.chunks(crate::query::BLOCK_ROWS).map(|r|batch_from_rows(input_schema.clone(),&input_types,r));
            import_scan_table(&mut db,&self.table,RecordBatchIterator::new(batches,input_schema.clone()))?;
            let (types,result)=db.select_typed(self.query.clone())?;
            let ResultSet::Rows{columns,rows:computed}=result else{return Err(error("streamed window requires rows"));};
            if types!=self.types||columns!=self.columns||computed.len()!=ordinals.len(){return Err(error("streamed window result shape changed"));}
            // The native executor has no outer ORDER/QUALIFY/LIMIT
            // here, so its outputs retain the partition input order.
            for (mut row,seq) in computed.into_iter().zip(ordinals){row.push(seq);output.push(row)?;}
        }
        output.finish()
    }
}
