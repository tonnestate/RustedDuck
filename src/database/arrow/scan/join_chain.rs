//! Compose bounded external equijoins without materializing a prefix
//! into a native table. Every stage retains private coordinates for
//! still-visible original relations. Final WHERE runs after all ON
//! stages and null-extension, never on a prematurely filtered prefix.
use super::*;
use std::sync::Mutex;
use sql::{JoinType,Relation,Scalar};

pub(in crate::database) fn candidate(q:&Select)->bool{
    if !(3..=16).contains(&q.relations.len()){return false;}
    let mut shape=q.clone();shape.joins.fill(JoinType::Inner);
    join_sources_for(&shape,true).is_some()
}
fn relation(table:String,alias:String)->Relation{
    Relation{table,alias,json_source:None,series_source:None,unnest_source:None,ppr_source:None,derived:None}
}
fn private(side:usize,col:usize)->String{format!("rd_chain_{side}_{col}")}

// This is an internal single-consumer adapter, not a repeatable public
// provider registration. The child scan owns its snapshots/spill files.
struct PrefixSource{schema:SchemaRef,scan:Mutex<Option<ArrowSqlScan>>}
impl PrefixSource{
    fn new(scan:ArrowSqlScan)->Self{Self{schema:scan.schema(),scan:Mutex::new(Some(scan))}}
}
struct ProjectedPrefix{scan:ArrowSqlScan,projection:Vec<usize>,schema:SchemaRef}
impl Iterator for ProjectedPrefix{
    type Item=Result<RecordBatch,ArrowError>;
    fn next(&mut self)->Option<Self::Item>{
        self.scan.next().map(|batch|{
            let batch=batch?;
            let arrays=self.projection.iter().map(|&i|batch.column(i).clone()).collect();
            RecordBatch::try_new(self.schema.clone(),arrays)
        })
    }
}
impl RecordBatchReader for ProjectedPrefix{fn schema(&self)->SchemaRef{self.schema.clone()}}
impl ArrowScanSource for PrefixSource{
    fn schema(&self)->SchemaRef{self.schema.clone()}
    fn scan(&self,request:&ArrowScanRequest)->Result<Box<dyn RecordBatchReader+Send>,ArrowError>{
        validate_projection(self.schema.as_ref(),&request.projection)?;
        let scan=self.scan.lock().map_err(|_|invalid("JOIN prefix lock poisoned"))?.take()
            .ok_or_else(||invalid("JOIN prefix already consumed"))?;
        let schema=project_schema(self.schema.as_ref(),&request.projection);
        Ok(Box::new(ProjectedPrefix{scan,projection:request.projection.clone(),schema}))
    }
}

fn remap_scalar(e:&mut Scalar,bind:&impl Fn(&Name)->Result<Name,DatabaseError>)->Result<(),DatabaseError>{
    match e{
        Scalar::Column(n)=>*n=bind(n)?,
        Scalar::Cast(a,..)|Scalar::Not(a)|Scalar::TemporalPart(_,a,_)=>remap_scalar(a,bind)?,
        Scalar::Binary(_,a,b)|Scalar::Logic(_,a,b)|Scalar::TemporalDiff(_,a,b,_)=>{remap_scalar(a,bind)?;remap_scalar(b,bind)?;}
        Scalar::BinaryCall(_,args)|Scalar::ListCall(_,args)|Scalar::TemporalCall(_,args)=>{for a in args{remap_scalar(a,bind)?;}}
        Scalar::Literal(_)|Scalar::WideLiteral(_)|Scalar::RealLiteral(_)|Scalar::TextLiteral(_)|Scalar::Boolean(_)=>{},
        _=>return Err(error("unsupported JOIN chain scalar")),
    }
    Ok(())
}
fn remap_condition(c:&mut Condition,bind:&impl Fn(&Name)->Result<Name,DatabaseError>)->Result<(),DatabaseError>{
    use Condition::*;
    match c{
        Compare(n,..)|RealCompare(n,..)|TextCompare(n,..)|IsNull(n)|Truth(n)=>*n=bind(n)?,
        Regex(r)=>r.column=bind(&r.column)?,Pattern(r)=>r.column=bind(&r.column)?,
        ColumnCompare(a,_,b)=>{*a=bind(a)?;*b=bind(b)?;}
        And(a,b)|Or(a,b)=>{remap_condition(a,bind)?;remap_condition(b,bind)?;}
        Not(a)=>remap_condition(a,bind)?,Constant(_)=>{},
        _=>return Err(error("unsupported JOIN chain predicate")),
    }
    Ok(())
}
pub(in crate::database) fn open(sources:Vec<Arc<dyn ArrowScanSource>>,q:&Select,limits:Limits)->Result<Option<ArrowSqlScan>,DatabaseError>{
    if !candidate(q)||sources.len()!=q.relations.len(){return Ok(None);}
    let n=sources.len();
    let schemas=sources.iter().map(|s|s.schema()).collect::<Vec<_>>();
    for schema in &schemas{registration_schema(schema.as_ref())?;}
    let aliases=q.relations.iter().map(|r|r.alias.clone()).collect::<Vec<_>>();
    if aliases.iter().enumerate().any(|(i,a)|aliases[..i].contains(a)){return Err(error("duplicate JOIN chain relation alias"));}
    let visible=|side:usize|side==0||!q.joins[side-1].existence();
    let locate=|name:&Name,until:usize,include_new:bool|->Result<(usize,usize),DatabaseError>{
        let mut found=None;
        for side in 0..=until{
            if !visible(side)&&!(include_new&&side==until){continue;}
            if name.qualifier.as_ref().is_some_and(|a|a!=&aliases[side]){continue;}
            if let Some(col)=schemas[side].fields().iter().position(|f|f.name().eq_ignore_ascii_case(&name.column)){
                if found.is_some(){return Err(error("ambiguous JOIN chain column"));}
                found=Some((side,col));
            }
        }
        found.ok_or_else(||error(format!("unknown JOIN chain column {}",name.column)))
    };
    let mut conditions=vec![Vec::<(Name,Compare,Name)>::new();n];
    for (a,op,b) in q.equalities.iter().map(|(a,b)|(a,Compare::Eq,b))
        .chain(q.range_comparisons.iter().map(|(a,op,b)|(a,*op,b))){
        // Native outer-chain lowering requires extracted ON names to
        // identify their original relations unambiguously.
        if a.qualifier.is_none()||b.qualifier.is_none(){return Ok(None);}
        let as_=aliases.iter().position(|x|Some(x)==a.qualifier.as_ref()).ok_or_else(||error("unknown JOIN chain ON qualifier"))?;
        let bs=aliases.iter().position(|x|Some(x)==b.qualifier.as_ref()).ok_or_else(||error("unknown JOIN chain ON qualifier"))?;
        let stage=as_.max(bs);
        if as_==bs||stage==0{return Ok(None);}
        locate(a,stage,true)?;locate(b,stage,true)?;
        conditions[stage].push((a.clone(),op,b.clone()));
    }
    if q.join_expressions.iter().any(|(i,..)|*i==0||*i>=n)||q.join_predicates.iter().any(|(i,_)|*i==0||*i>=n){
        return Err(error("invalid JOIN chain ON stage"));
    }
    // Bind the original public projection against empty native
    // relations, preserving labels and exact logical result types.
    let mut original=q.clone();original.order.clear();original.limit=None;original.offset=0;original.main_tables.clear();
    let mut db=Database::new(limits);
    for (i,schema) in schemas.iter().enumerate(){
        let name=format!("rd_chain_input_{i}");original.relations[i].table=name.clone();
        import_scan_table(&mut db,&name,RecordBatchIterator::new(std::iter::empty::<Result<RecordBatch,ArrowError>>(),schema.clone()))?;
    }
    let (result_types,result)=db.select_typed(original)?;
    let ResultSet::Rows{columns:headings,..}=result else{return Err(error("JOIN chain requires rows"));};

    let mut prefix=sources[0].clone();
    let mut prefix_alias=aliases[0].clone();
    let mut next_alias="rd_chain_prefix".to_owned();
    while aliases.contains(&next_alias){next_alias.push('_');if next_alias.len()>255{return Err(error("JOIN chain prefix name limit"));}}
    for stage in 1..n{
        let mut s=q.clone();s.main_tables.clear();s.relations=vec![
            relation("rd_chain_left".into(),prefix_alias.clone()),q.relations[stage].clone()];
        s.joins=vec![q.joins[stage-1]];s.equalities.clear();s.range_comparisons.clear();
        s.join_expressions.clear();s.join_predicates.clear();s.filter=None;s.order.clear();
        s.offset=0;s.limit=None;s.distinct=None;s.items.clear();s.aliases.clear();s.distinct_args.clear();
        let bind_stage=|name:&Name|->Result<Name,DatabaseError>{
            let (side,col)=locate(name,stage,true)?;
            if side==stage||stage==1{
                return Ok(Name{qualifier:Some(aliases[side].clone()),column:schemas[side].field(col).name().to_ascii_lowercase()});
            }
            Ok(Name{qualifier:Some(prefix_alias.clone()),column:private(side,col)})
        };
        for (a,op,b) in &conditions[stage]{
            let (a,b)=(bind_stage(a)?,bind_stage(b)?);
            if *op==Compare::Eq{s.equalities.push((a,b));}else{s.range_comparisons.push((a,*op,b));}
        }
        for (_,a,op,b) in q.join_expressions.iter().filter(|(i,..)|*i==stage){
            let (mut a,mut b)=(a.clone(),b.clone());
            remap_scalar(&mut a,&bind_stage)?;remap_scalar(&mut b,&bind_stage)?;
            s.join_expressions.push((1,a,*op,b));
        }
        for (_,p) in q.join_predicates.iter().filter(|(i,_)|*i==stage){
            let mut p=p.clone();remap_scalar(&mut p,&bind_stage)?;s.join_predicates.push((1,p));
        }
        if s.equalities.is_empty()&&s.range_comparisons.is_empty()&&s.join_expressions.is_empty()&&s.join_predicates.is_empty()&&s.joins[0]!=JoinType::Inner{
            s.join_predicates.push((1,Scalar::Boolean(true)));
        }
        let mut width=0usize;
        for side in 0..=stage{
            if !visible(side){continue;}
            for (col,f) in schemas[side].fields().iter().enumerate(){
                width=width.saturating_add(wide::width(&[logical_type(f).map_err(arrow_error)?]));
                let name=Name{qualifier:Some(aliases[side].clone()),column:f.name().to_ascii_lowercase()};
                s.items.push(Item::Column(bind_stage(&name)?));s.aliases.push(Some(private(side,col)));s.distinct_args.push(false);
            }
        }
        if width>256{return Err(error("JOIN chain prefix physical width limit"));}
        let Some(scan)=ArrowSqlScan::open_partition_join(prefix.as_ref(),sources[stage].as_ref(),&s,limits)?else{return Ok(None);};
        prefix=Arc::new(PrefixSource::new(scan));prefix_alias=next_alias.clone();
    }
    let alias=prefix_alias;
    let bind_final=|name:&Name|->Result<Name,DatabaseError>{
        let (side,col)=locate(name,n-1,false)?;
        Ok(Name{qualifier:Some(alias.clone()),column:private(side,col)})
    };
    let mut final_q=q.clone();final_q.main_tables.clear();
    final_q.relations=vec![relation("rd_chain_result".into(),alias.clone())];
    final_q.joins.clear();final_q.equalities.clear();final_q.range_comparisons.clear();
    final_q.join_expressions.clear();final_q.join_predicates.clear();
    if let Some(c)=final_q.filter.as_mut(){remap_condition(c,&bind_final)?;}
    let mut items=Vec::new();
    for item in &q.items{
        match item{
            Item::Star=>{
                for side in 0..n{if visible(side){
                    for col in 0..schemas[side].fields().len(){items.push(Item::Column(Name{qualifier:Some(alias.clone()),column:private(side,col)}));}
                }}
            }
            Item::Column(n)=>items.push(Item::Column(bind_final(n)?)),
            Item::Expression(e)=>{let mut e=e.clone();remap_scalar(&mut e,&bind_final)?;items.push(Item::Expression(e));}
            Item::Regex(r)=>{let mut r=r.clone();r.column=bind_final(&r.column)?;items.push(Item::Regex(r));}
            Item::Pattern(r)=>{let mut r=r.clone();r.column=bind_final(&r.column)?;items.push(Item::Pattern(r));}
            Item::TextTransform(r)=>{let mut r=r.clone();r.column=bind_final(&r.column)?;items.push(Item::TextTransform(r));}
            _=>return Ok(None),
        }
    }
    if items.len()!=headings.len(){return Err(error("JOIN chain output width mismatch"));}
    // Qualified ORDER BY on a projected original column becomes a
    // positional key. Hidden source keys remain explicitly unsupported.
    for o in &mut final_q.order{
        if let sql::OrderKey::Column(name)=&o.key{
            if name.qualifier.is_none()&&headings.contains(&name.column){continue;}
            let key=bind_final(name)?;
            let pos=items.iter().position(|i|matches!(i,Item::Column(n) if *n==key)).ok_or_else(||error("hidden JOIN chain sort key"))?;
            o.key=sql::OrderKey::Position(pos);
        }
    }
    final_q.items=items;final_q.aliases=headings.iter().cloned().map(Some).collect();
    final_q.distinct_args=vec![false;final_q.items.len()];
    let Some(scan)=ArrowSqlScan::open(prefix.as_ref(),prefix.schema(),"rd_chain_result",&final_q,limits)?else{return Ok(None);};
    if scan.types!=result_types||scan.columns!=headings{return Err(error("JOIN chain result schema changed"));}
    Ok(Some(scan))
}
