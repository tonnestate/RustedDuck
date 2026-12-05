//! Deterministic expression-index keys evaluated by the same native
//! scalar expression DAG as SQL. Stored expressions reference a small
//! dependency vector, not mutable column names or absolute lane IDs.
//! No expression is inferred to be an ordinary column conflict target.
use super::*;
use crate::expression::{Arithmetic,ExpressionProgram};
use crate::sql::Scalar;
const MAX_TUPLES:usize=1_048_576;
const MAX_CELLS:usize=8_388_608;
const MAX_WORK:usize=64*1024*1024;

pub(super) fn type_name(ty:LogicalType)->Option<&'static str>{
    Some(match ty{
        LogicalType::TinyInt=>"TINYINT",LogicalType::SmallInt=>"SMALLINT",
        LogicalType::Integer=>"INTEGER",LogicalType::BigInt=>"BIGINT",
        LogicalType::UTinyInt=>"UTINYINT",LogicalType::USmallInt=>"USMALLINT",
        LogicalType::UInteger=>"UINTEGER",LogicalType::UBigInt=>"UBIGINT",
        LogicalType::Boolean=>"BOOLEAN",_=>return None,
    })
}
pub(super) fn render(e:&Scalar,bind:&mut impl FnMut(&Name)->Result<usize,DatabaseError>)
    ->Result<String,DatabaseError>{
    Ok(match e{
        Scalar::Column(name)=>format!("c{}",bind(name)?),
        Scalar::Literal(value)=>value.map_or_else(||"NULL".into(),|v|v.to_string()),
        Scalar::Boolean(value)=>value.to_string(),
        Scalar::Binary(op,a,b)=>{
            let op=match op{Arithmetic::Add=>"+",Arithmetic::Subtract=>"-",Arithmetic::Multiply=>"*"};
            format!("({} {op} {})",render(a,bind)?,render(b,bind)?)
        }
        Scalar::Cast(e,ty,try_cast)=>{
            let ty=type_name(*ty).ok_or_else(||error("unsupported index CAST domain"))?;
            format!("{}({} AS {ty})",if *try_cast{"TRY_CAST"}else{"CAST"},render(e,bind)?)
        }
        Scalar::Not(a)=>format!("(NOT {})",render(a,bind)?),
        Scalar::Logic(and,a,b)=>format!("({} {} {})",render(a,bind)?,if *and{"AND"}else{"OR"},render(b,bind)?),
        _=>return Err(error("unsupported or non-deterministic index expression")),
    })
}

// Compare fully bound expressions rather than their dependency sets.
// Order-independent matching does not imply reassociation or algebraic
// equivalence: checked arithmetic and casts remain observable.
pub(super) fn target_signature(sources:&[String],names:&[String])->Result<Vec<String>,DatabaseError>{
    let mut keys=Vec::with_capacity(sources.len());
    for source in sources{
        let scalar=sql::parse_index_expression(source).map_err(DatabaseError::Sql)?;
        keys.push(render(&scalar,&mut |name|{
            if name.qualifier.is_some(){return Err(error("qualified conflict target unsupported"));}
            names.iter().position(|n|n==&name.column).ok_or_else(||error("unknown conflict target column"))
        })?);
    }
    keys.sort();
    if keys.windows(2).any(|p|p[0]==p[1]){return Err(error("duplicate conflict target expression"));}
    Ok(keys)
}
pub(super) fn key_signature(key:&KeyConstraint)->Result<Vec<String>,DatabaseError>{
    let mut keys=if let Some(sources)=&key.expressions{
        sources.iter().map(|source|{
            let scalar=sql::parse_index_expression(source).map_err(DatabaseError::Sql)?;
            render(&scalar,&mut |name|{
                let pos=name.column.strip_prefix('c').and_then(|n|n.parse::<usize>().ok())
                    .filter(|&n|n<key.columns.len()).ok_or_else(||error("invalid stored conflict expression"))?;
                Ok(key.columns[pos])
            })
        }).collect::<Result<Vec<_>,_>>()?
    }else{key.columns.iter().map(|i|format!("c{i}")).collect()};
    keys.sort();Ok(keys)
}

pub(super) fn normalize(expressions:&[Scalar],names:&[String])->Result<(Vec<usize>,Vec<String>),DatabaseError>{
    let mut columns=Vec::new();
    let mut bind=|name:&Name|{
        if name.qualifier.is_some(){return Err(error("qualified index expression column unsupported"));}
        let logical=names.iter().position(|n|n==&name.column).ok_or_else(||error("unknown index expression column"))?;
        if let Some(pos)=columns.iter().position(|&i|i==logical){return Ok(pos);}
        let pos=columns.len();columns.push(logical);Ok(pos)
    };
    let sources=expressions.iter().map(|e|render(e,&mut bind)).collect::<Result<Vec<_>,_>>()?;
    if columns.is_empty()||sources.iter().any(|s|s.len()>sql::MAX_CHECK_BYTES){
        return Err(error("index expressions require a column and bounded source"));
    }
    Ok((columns,sources))
}

pub(super) fn compile(types:&[LogicalType],key:&KeyConstraint)->Result<(Vec<usize>,ExpressionProgram),DatabaseError>{
    let dep_types=key.columns.iter().map(|&i|types.get(i).copied().ok_or_else(||error("index dependency out of bounds")))
        .collect::<Result<Vec<_>,_>>()?;
    if dep_types.iter().any(|&ty|type_name(ty).is_none()){
        return Err(error("expression indexes currently require scalar integer or BOOLEAN dependencies"));
    }
    let position=|name:&Name|->Result<usize,DatabaseError>{
        if name.qualifier.is_some(){return Err(error("invalid stored index dependency"));}
        let pos=name.column.strip_prefix('c').and_then(|n|n.parse::<usize>().ok())
            .filter(|&n|n<dep_types.len()).ok_or_else(||error("invalid stored index dependency"))?;
        if name.column!=format!("c{pos}"){return Err(error("noncanonical index dependency"));}
        Ok(pos)
    };
    let mut used=BTreeSet::new();
    let sources=key.expressions.as_ref().ok_or_else(||error("missing expression index"))?;
    let mut expressions=Vec::with_capacity(sources.len());
    for source in sources{
        let scalar=sql::parse_index_expression(source).map_err(DatabaseError::Sql)?;
        // Validate the admitted AST on recovery as well as creation.
        render(&scalar,&mut |name|{let pos=position(name)?;used.insert(pos);Ok(pos)})?;
        let (expr,ty)=super::scalar::bind_scalar(&scalar,&dep_types,&|name|
            Ok(ColumnRef{relation:0,column:position(name)?}))?;
        if type_name(ty).is_none(){return Err(error("unsupported index expression result domain"));}
        expressions.push(expr);
    }
    if used.len()!=dep_types.len(){return Err(error("unused stored index dependency"));}
    let program=ExpressionProgram::compile(dep_types.len(),&expressions).map_err(QueryError::from)?;
    let lanes=key.columns.iter().map(|&i|wide::start(types,i)).collect();
    Ok((lanes,program))
}
pub(super) fn evaluate(block:&PredicateBlock,lanes:&[usize],program:&ExpressionProgram,work:&mut usize)
    ->Result<Vec<Column>,DatabaseError>{
    let cost=block.row_count().saturating_mul(program.instruction_count().max(1));
    *work=work.checked_sub(cost).ok_or_else(||error("expression index work limit"))?;
    let columns=lanes.iter().map(|&i|block.column(i).expect("bound index lane").clone()).collect();
    let view=PredicateBlock::from_columns(block.row_count(),columns,cache_limit()).map_err(QueryError::from)?;
    Ok(program.execute(&view,None).map_err(QueryError::from)?)
}

/// Validate changed tuples against each other and against immutable
/// admitted tuples. On CREATE/recovery every block is dirty. A
/// nonunique index still validates checked arithmetic before mutation.
pub(super) fn validate(table:&Table,append:&[PredicateBlock],types:&[LogicalType],
    key:&KeyConstraint,dirty:Option<&BTreeSet<usize>>)->Result<(),DatabaseError>{
    let (lanes,program)=compile(types,key)?;
    let count=table.block_count().checked_add(append.len()).ok_or(QueryError::Overflow)?;
    let mut changed=BTreeSet::<Vec<i64>>::new();let mut work=MAX_WORK;
    let width=program.output_count();
    for id in 0..count{
        if dirty.is_some_and(|set|!set.contains(&id)){continue;}
        let block=key_block(table,append,id)?;
        let columns=evaluate(&block,&lanes,&program,&mut work)?;
        if !key.unique{continue;}
        for row in 0..block.row_count(){
            let Some(tuple)=columns.iter().map(|c|c.get(row)).collect::<Option<Vec<_>>>()else{continue;};
            if changed.contains(&tuple){return Err(error("UNIQUE expression index violation"));}
            if changed.len()>=MAX_TUPLES||(changed.len()+1).saturating_mul(width)>MAX_CELLS{
                return Err(error("expression index exact tuple budget"));
            }
            changed.insert(tuple);
        }
    }
    if changed.is_empty()||dirty.is_none(){return Ok(());}
    let dirty=dirty.expect("partial admission");
    for id in 0..count{
        if dirty.contains(&id){continue;}
        let block=key_block(table,append,id)?;
        let columns=evaluate(&block,&lanes,&program,&mut work)?;
        for row in 0..block.row_count(){
            if let Some(tuple)=columns.iter().map(|c|c.get(row)).collect::<Option<Vec<_>>>(){
                if changed.contains(&tuple){return Err(error("UNIQUE expression index violation"));}
            }
        }
    }
    Ok(())
}
