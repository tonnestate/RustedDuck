//! DISTINCT arguments can be much larger than their group state.
//! Deduplicate (group key, argument) in external hash buckets, mark
//! first occurrences, restore input order, then use native accumulators.
use super::*;
use hash_spill::{HashRows,OrderedRows,OutputCursor,SetBucket,Tagged};
use spill::SortResult;

fn key(row:&[Value],width:usize,argument:usize)->Result<Vec<Value>,DatabaseError>{
    let mut keys=row.get(..width).ok_or_else(||error("aggregate spill group key width"))?.to_vec();
    keys.push(row.get(argument).ok_or_else(||error("aggregate spill argument missing"))?.clone());
    Ok(keys)
}

pub(super) fn execute(scan:&mut ArrowSqlScan,mut plan:GroupPlan)->Result<SortResult,DatabaseError>{
    let limits=scan.limits;
    let mut names=scan.scan_columns.clone();let mut types=scan.scan_types.clone();
    let mut current:Option<OutputCursor>=None;
    let args=plan.ops.iter().enumerate().filter(|(_,op)|op.distinct).map(|(i,op)|{
        Ok((i,op.input.ok_or_else(||error("DISTINCT aggregate argument required"))?))
    }).collect::<Result<Vec<_>,DatabaseError>>()?;
    if args.is_empty(){return Err(error("missing external aggregate distinct plan"));}
    for (op,argument) in args{
        let mut input=HashRows::new(&names,&types,limits)?;
        loop{
            let rows=if let Some(cursor)=current.as_mut(){cursor.next_batch()?}
                else{scan.next_unsorted(false,false)?.map(|(rows,_)|rows)};
            let Some(rows)=rows else{break;};
            for row in rows{
                let key=key(&row,plan.key_count,argument)?;
                input.push_key(row,key,0,false)?;
            }
        }
        // Each stage has consumed the preceding spool completely.
        // Release its files before creating the next output runs.
        drop(current.take());
        let mut input=input.finish()?;
        let mark=types.len();
        names.push(format!("__rd_distinct_mark_{op}"));types.push(T::Boolean);
        let mut output=OrderedRows::new(&names,&types,Vec::new(),limits)?;
        let mut bucket=SetBucket::new(limits);
        let union=sql::SetOp{kind:sql::SetKind::Union,all:false,by_name:false};
        while let Some(mut row)=input.next()?{
            let key=key(&row.row,plan.key_count,argument)?;
            // SQL aggregate DISTINCT ignores NULL arguments, not NULL
            // grouping keys. The exact logical key includes both.
            let keep=if key.last()==Some(&Value::Null){false}else{
                bucket.keep(union,&Tagged{hash:row.hash,side:0,ordinal:row.ordinal,row:key})?
            };
            row.row.push(Value::Boolean(keep));
            output.push(row.row,row.ordinal)?;
        }
        drop(input);
        current=Some(OutputCursor::new(output.finish()?,types.len()));
        plan.ops[op].external_mark=Some(mark);
        // The global empty group may already have been initialized.
        for group in &mut plan.groups{group.supports[op]=None;}
    }
    let mut input=HashRows::new(&names,&types,limits)?;
    let mut current=current.ok_or_else(||error("missing aggregate spill marks"))?;
    while let Some(rows)=current.next_batch()?{
        for row in rows{input.push(row,plan.key_count,0)?;}
    }
    drop(current);
    let mut input=input.finish()?;
    let mut output=OrderedRows::new(&scan.columns,&scan.types,scan.sort.clone(),limits)?;
    let mut hash=None;
    while let Some(row)=input.next()?{
        if hash.is_some()&&hash!=Some(row.hash){
            for (values,ordinal) in plan.drain()?{output.push(values,ordinal)?;}
        }
        hash=Some(row.hash);
        plan.fold_at(row.row,limits,row.ordinal)?;
    }
    // Includes the global empty group (COUNT=0, other aggregates NULL).
    for (values,ordinal) in plan.drain()?{output.push(values,ordinal)?;}
    drop(input);
    output.finish()
}
