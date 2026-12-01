//! Window projections over the existing typed SELECT path.
//! A shared permutation per identical window definition is sufficient;
//! no Cartesian expansion of the input or separate database is needed.
use super::*;
use crate::sql::{Scalar,WindowKind,WindowSpec,WindowFrame,FrameUnit,FrameBound,FrameExclude};
use std::collections::VecDeque;
use crate::blob::Function;
use crate::statistics::{PairMoments,Statistic};

const MAX_WINDOW_CELLS:usize=2_000_000;
const MAX_WINDOW_WORK:usize=100_000_000;
const MAX_WINDOW_FUNCTIONS:usize=64;

fn window(item:&Item)->Option<(WindowSpec,&[Scalar])>{
    if let Item::Expression(Scalar::BinaryCall(Function::Window(spec),args))=item{Some((*spec,args))}
    else{None}
}
pub(super) fn has_window(s:&Select)->bool{s.items.iter().any(|i|window(i).is_some())}

#[derive(Clone,Copy)]
enum Projection{Input(usize),Window}
#[derive(Clone,Copy)]
struct Call{output:usize,kind:WindowKind,value:Option<usize>,second:Option<usize>,frame:Option<WindowFrame>,ignore_nulls:bool,ty:LogicalType,exclude:FrameExclude,distinct:bool,filter:Option<usize>,offset_arg:Option<usize>,default_arg:Option<usize>}
type Groups=BTreeMap<(usize,Vec<SortKey>),Vec<Call>>;

fn key_type(t:LogicalType)->bool{
    t.signed()||t.unsigned()||t.is_float()||t.is_decimal()||
        matches!(t,LogicalType::HugeInt|LogicalType::UHugeInt|LogicalType::Varchar|LogicalType::Boolean|
        LogicalType::Blob|LogicalType::Uuid|LogicalType::Date|LogicalType::Time|LogicalType::Timestamp|
        LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs|LogicalType::TimestampTz)
}
fn input_column(n:&Name,names:&[String],alias:&str,columns:&mut Vec<usize>)->Result<(usize,usize),DatabaseError>{
    if n.qualifier.as_ref().is_some_and(|q|q!=alias){return Err(error("unknown window source qualifier"));}
    let c=names.iter().position(|v|v==&n.column).ok_or_else(||error(format!("unknown window column {}",n.column)))?;
    if let Some(i)=columns.iter().position(|&x|x==c){return Ok((i,c));}
    let i=columns.len();columns.push(c);Ok((i,c))
}
fn bucket(pos:usize,n:usize,buckets:usize)->usize{
    let q=n/buckets;let r=n%buckets;
    // The first r buckets contain q+1 rows, the rest q rows.
    // If q=0, every existing position is in the first branch.
    if r==0{pos/q+1}
    else{
        let cutoff=(q+1)*r;
        if pos<cutoff{pos/(q+1)+1}else{r+(pos-cutoff)/q+1}
    }
}
fn window_work(total:&mut usize,n:usize,keys:usize,calls:usize)->Result<(),DatabaseError>{
    let log=usize::BITS as usize-n.max(1).leading_zeros() as usize;
    let per=keys.max(1).checked_mul(log+3).and_then(|v|v.checked_add(calls)).ok_or(QueryError::Overflow)?;
    *total=total.checked_add(n.checked_mul(per).ok_or(QueryError::Overflow)?).ok_or(QueryError::Overflow)?;
    if *total>MAX_WINDOW_WORK{return Err(QueryError::JoinOutputLimit.into());}Ok(())
}
impl Database{
    pub(super) fn select_window(&mut self,mut s:Select)->Result<ResultSet,DatabaseError>{
        if s.relations.len()!=1||!s.joins.is_empty()||!s.equalities.is_empty()||
            !s.groups.is_empty()||s.grouping_sets.is_some()||s.having.is_some()||s.distinct.is_some()||
            s.distinct_args.iter().any(|&v|v){
            return Err(error("window projections currently require one ungrouped, non-DISTINCT source"));
        }
        let qualify=s.qualify.take();
        let relation=&s.relations[0];
        let entry=self.catalog.get(&relation.table).ok_or_else(||error("unknown window source"))?;
        let names=entry.names.clone();let types=entry.types.clone();
        let alias=relation.alias.clone();
        let mut columns=Vec::new();let mut headings=Vec::new();let mut projection=Vec::new();
        let mut groups=Groups::new();let mut function_count=0usize;let mut filter_exprs=Vec::<Scalar>::new();
        for (item,output_alias) in s.items.iter().zip(&s.aliases){
            if let Some((spec,args))=window(item){
                function_count+=1;
                if function_count>MAX_WINDOW_FUNCTIONS{return Err(error("window function limit"));}
                let payload=spec.kind.payload_count();
                let auxiliary=usize::from(spec.offset_arg)+usize::from(spec.default_arg)+usize::from(spec.filtered);
                let resolve=|n:&Name|{
                    if n.qualifier.as_ref().is_some_and(|q|q!=&alias){return Err(error("unknown window expression qualifier"));}
                    let column=names.iter().position(|v|v==&n.column).ok_or_else(||error("unknown window expression column"))?;
                    Ok(ColumnRef{relation:0,column})
                };
                let offset_arg=if spec.offset_arg{
                    let e=args.get(payload).ok_or_else(||error("missing window offset"))?;
                    let expr=Scalar::Cast(Box::new(e.clone()),LogicalType::BigInt,false);
                    typed_arithmetic::output_type(&expr,&types,&resolve)?;
                    let i=filter_exprs.len();filter_exprs.push(expr);Some(i)
                }else{None};
                let default_arg=if spec.default_arg{
                    let Some(Scalar::Column(n))=args.first()else{return Err(error("window default requires a named value column"));};
                    let ty=types[resolve(n)?.column];
                    let e=args.get(payload+usize::from(spec.offset_arg)).ok_or_else(||error("missing window default"))?;
                    let expr=Scalar::Cast(Box::new(e.clone()),ty,false);
                    typed_arithmetic::output_type(&expr,&types,&resolve)?;
                    let i=filter_exprs.len();filter_exprs.push(expr);Some(i)
                }else{None};
                let filter=if spec.filtered{
                    let e=args.get(payload+usize::from(spec.offset_arg)+usize::from(spec.default_arg)).ok_or_else(||error("missing window FILTER"))?;
                    let e=if matches!(e,Scalar::Literal(None)){Scalar::Cast(Box::new(e.clone()),LogicalType::Boolean,false)}else{e.clone()};
                    if typed_arithmetic::output_type(&e,&types,&resolve)?!=LogicalType::Boolean{
                        return Err(error("window FILTER requires BOOLEAN"));
                    }
                    // Do not deduplicate expressions by display label;
                    // labels need not encode every semantic property.
                    let i=filter_exprs.len();filter_exprs.push(Scalar::Cast(Box::new(e),LogicalType::Boolean,false));Some(i)
                }else{None};
                let mut slots=Vec::new();
                for (i,arg) in args.iter().enumerate(){
                    if i>=payload&&i<payload+auxiliary{continue;}
                    let Scalar::Column(n)=arg else{return Err(error("window input requires named column"));};
                    slots.push(input_column(n,&names,&alias,&mut columns)?);
                }
                let part=usize::from(spec.partitions);
                let split=payload.checked_add(part).ok_or(QueryError::Overflow)?;
                if split>slots.len()||slots.len()-split>32{return Err(error("invalid window specification"));}
                let value=if payload>=1{Some(slots[0].0)}else{None};
                let second=if payload==2{Some(slots[1].0)}else{None};
                let mut keys=Vec::new();
                for &(slot,c) in &slots[payload..split]{
                    if !key_type(types[c]){return Err(error("unsupported window partition type"));}
                    keys.push((slot,false,true));
                }
                for (i,&(slot,c)) in slots[split..].iter().enumerate(){
                    if !key_type(types[c]){return Err(error("unsupported window order type"));}
                    keys.push((slot,spec.descending&(1u32<<i)!=0,spec.nulls_first&(1u32<<i)!=0));
                }
                if let Some(f)=spec.frame.filter(|f|offset_range(*f)){
                    if slots.len()-split!=1{return Err(error("RANGE offset requires one ORDER BY column"));}
                    let ty=types[slots[split].1];
                    if temporal_range(f){
                        if !matches!(ty,LogicalType::Date|LogicalType::Timestamp){
                            return Err(error("INTERVAL RANGE currently requires DATE or TIMESTAMP"));
                        }
                    }else if !range_key_type(ty){
                        return Err(error("numeric RANGE offsets require a <=64-bit integral or DECIMAL ORDER BY column"));
                    }
                }
                let output=projection.len();
                let input_types=slots[..payload].iter().map(|&(_,c)|types[c]).collect::<Vec<_>>();
                let ty=result_type(spec.kind,&input_types)?;
                if spec.distinct&&!input_types.first().copied().is_some_and(key_type){return Err(error("unsupported DISTINCT window domain"));}
                groups.entry((part,keys)).or_default().push(Call{output,kind:spec.kind,value,second,frame:spec.frame,ignore_nulls:spec.ignore_nulls,ty,exclude:spec.exclude,distinct:spec.distinct,filter,offset_arg,default_arg});
                projection.push(Projection::Window);
                headings.push(output_alias.clone().unwrap_or_else(||spec.label(args)));
                continue;
            }
            match item{
                Item::Column(n)=>{
                    let (i,_)=input_column(n,&names,&alias,&mut columns)?;
                    projection.push(Projection::Input(i));
                    headings.push(output_alias.clone().unwrap_or_else(||n.column.clone()));
                }
                Item::Star=>{
                    for name in &names{
                        let n=Name{qualifier:Some(alias.clone()),column:name.clone()};
                        let (i,_)=input_column(&n,&names,&alias,&mut columns)?;
                        projection.push(Projection::Input(i));headings.push(name.clone());
                    }
                }
                _=>return Err(error("window SELECT currently supports named columns, star and top-level window calls")),
            }
        }
        let visible=projection.len();
        let order=bind_order(&s.order,&headings,|n|{
            let (i,c)=input_column(n,&names,&alias,&mut columns)?;
            if !key_type(types[c]){return Err(error("unsupported window result ordering type"));}
            if let Some(slot)=projection.iter().position(|p|matches!(p,Projection::Input(v) if *v==i)){return Ok(slot);}
            let slot=projection.len();projection.push(Projection::Input(i));Ok(slot)
        })?;
        // ORDER BY aliases can refer to values returned by LAG/LEAD.
        // Validate those domains too before calling the shared comparator.
        for &(slot,_,_) in &order{
            let ty=match projection[slot]{
                Projection::Input(i)=>types[columns[i]],
                Projection::Window=>{
                    let call=groups.values().flatten().find(|c|c.output==slot).ok_or_else(||error("invalid window order slot"))?;
                    call.ty
                }
            };
            if !key_type(ty){return Err(error("unsupported window result ordering type"));}
        }
        if columns.is_empty(){
            if names.is_empty(){return Err(error("window source has no columns"));}
            columns.push(0);
        }
        let filter_start=columns.len();
        let per=columns.len().checked_add(projection.len()).and_then(|v|v.checked_add(filter_exprs.len())).and_then(|v|v.checked_add(64)).ok_or(QueryError::Overflow)?;
        let cap=(MAX_WINDOW_CELLS/per).min(self.limits.max_result_rows);
        let mut base=s.clone();
        base.items=columns.iter().map(|&i|Item::Column(Name{qualifier:Some(alias.clone()),column:names[i].clone()})).collect();
        base.items.extend(filter_exprs.into_iter().map(Item::Expression));
        base.aliases=vec![None;base.items.len()];base.distinct_args=vec![false;base.items.len()];
        base.order.clear();base.offset=0;
        // A sentinel row distinguishes a complete partition from a
        // truncated input. Never calculate windows on an incomplete set.
        base.limit=if cap<self.limits.max_result_rows{Some(cap+1)}else{None};
        let ResultSet::Rows{rows:source,..}=self.select(base)?else{return Err(error("window requires rows"));};
        let n=source.len();if n>cap{return Err(QueryError::JoinOutputLimit.into());}
        let mut work=0usize;
        for ((_,keys),calls) in &groups{
            window_work(&mut work,n,keys.len(),calls.len().checked_mul(12+4*(usize::BITS as usize-n.max(1).leading_zeros() as usize)).ok_or(QueryError::Overflow)?)?;
        }
        let mut output=source.iter().map(|r|projection.iter().map(|p|match p{
            Projection::Input(i)=>r[*i].clone(),Projection::Window=>Value::Null,
        }).collect::<Vec<_>>()).collect::<Vec<_>>();
        for ((part,keys),calls) in groups{
            let mut permutation=(0..n).collect::<Vec<_>>();
            if !keys.is_empty(){
                permutation.sort_unstable_by(|&a,&b|compare_rows(&source[a],&source[b],&keys).then_with(||a.cmp(&b)));
            }
            let mut start=0;
            while start<n{
                let mut end=start+1;
                while end<n&&compare_rows(&source[permutation[start]],&source[permutation[end]],&keys[..part])==Ordering::Equal{end+=1;}
                let size=end-start;let mut peer=start;let mut dense=0usize;
                let mut boundaries=vec![start];
                let mut peer_index=vec![0usize;size];
                while peer<end{
                    dense+=1;
                    let mut next=peer+1;
                    while next<end&&compare_rows(&source[permutation[peer]],&source[permutation[next]],&keys[part..])==Ordering::Equal{next+=1;}
                    boundaries.push(next);
                    for k in peer..next{
                        let pos=k-start;peer_index[pos]=dense-1;
                        for c in &calls{
                            if c.kind.framed()||c.ignore_nulls{continue;}
                            let at=|i:usize|source[permutation[i]][c.value.expect("bound window payload")].clone();
                            use WindowKind::*;
                            let v=match c.kind{
                                RowNumber=>Value::Integer((pos+1) as i128),
                                Rank=>Value::Integer((peer-start+1) as i128),
                                DenseRank=>Value::Integer(dense as i128),
                                PercentRank=>Value::float(if size<=1{0.0}else{(peer-start) as f64/(size-1) as f64}),
                                CumeDist=>Value::float((next-start) as f64/size as f64),
                                Ntile(b)=>Value::Integer(bucket(pos,size,b) as i128),
                                Lag(_)|Lead(_)=>{
                                    let current=&source[permutation[k]];
                                    match relative_offset(c,current,filter_start)?{
                                        None=>Value::Null,
                                        Some(delta)=>{
                                            let target=k as i128+delta;
                                            if target>=start as i128&&target<end as i128{at(target as usize)}
                                            else{relative_default(c,current,filter_start)}
                                        }
                                    }
                                },
                                _=>return Err(error("invalid unframed window call")),
                            };
                            output[permutation[k]][c.output]=v;
                        }
                    }
                    peer=next;
                }
                evaluate_frames(&source,&permutation,&calls,&boundaries,&peer_index,&keys[part..],&mut output,filter_start,&mut work)?;
                start=end;
            }
        }
        if visible!=headings.len(){return Err(error("window schema mismatch"));}
        if let Some(predicate)=qualify{
            // Calls have been consumed; infer the visible schema from
            // the original bound SQL projection, not from NULL values.
            let output_types=self.ctas_core_types(&s)?;
            output=self.qualify_window_rows(predicate,&headings,&output_types,output)?;
        }
        finish_rows(output,headings,&order,s.offset,s.limit,self.limits.max_result_rows)
    }
}

pub(super) fn result_type(kind:WindowKind,inputs:&[LogicalType])->Result<LogicalType,DatabaseError>{
    use WindowKind::*;use LogicalType::*;
    let input_type=||inputs.first().copied().ok_or_else(||error("window argument required"));
    match kind{
        Count|CountStar=>Ok(BigInt),
        Stat(s)=>{
            if inputs.len()!=s.arity()||!inputs.iter().copied().all(window_stat_domain){
                return Err(error("statistical window requires numeric columns"));
            }
            Ok(if s==Statistic::Count{BigInt}else{Double})
        }
        Sum|Avg=>{
            let ty=input_type()?;
            // Exact prefixes retain integer coefficients; floating
            // inputs use independently mergeable interval summaries.
            if ty.is_float(){return Ok(Double);}
            if !(matches!(ty,TinyInt|SmallInt|Integer|BigInt|UTinyInt|USmallInt|UInteger|UBigInt|HugeInt)
                ||ty.is_decimal()){
                return Err(error("window SUM/AVG requires a numeric column"));
            }
            if kind==Avg{Ok(Double)}else if let Decimal(d)=ty{
                Ok(Decimal(crate::numeric::DecimalType::new(38,d.scale()).map_err(|_|error("invalid window decimal type"))?))
            }else{Ok(HugeInt)}
        }
        Min|Max|Mode=>{
            let ty=input_type()?;if !key_type(ty){return Err(error("unsupported window extrema type"));}Ok(ty)
        }
        QuantileDisc(..)=>{let ty=input_type()?;if !key_type(ty){return Err(error("unsupported discrete quantile type"));}Ok(ty)}
        Median|QuantileCont(..)=>{
            let ty=input_type()?;
            if ty.is_decimal()||ty==Float{Ok(ty)}
            else if ty.is_float()||matches!(ty,TinyInt|SmallInt|Integer|BigInt|UTinyInt|USmallInt|UInteger|UBigInt){Ok(Double)}
            else if kind==Median&&key_type(ty)&&!matches!(ty,HugeInt|UHugeInt|Date|Time|Timestamp|TimestampS|TimestampMs|TimestampNs|TimestampTz){Ok(ty)}
            else{Err(error("unsupported continuous quantile type"))}
        }
        PercentRank|CumeDist=>Ok(Double),
        k if k.has_value()=>input_type(),
        _=>Ok(BigInt),
    }
}
fn clipped(bound:FrameBound,pos:usize,size:usize,upper:bool)->usize{
    use FrameBound::*;
    let p=pos as i128;
    let x=match bound{
        UnboundedPreceding=>return 0,UnboundedFollowing=>return size,
        Preceding(n)=>p-n as i128,Current=>p,Following(n)=>p+n as i128,
        DecimalPreceding(..)|DecimalFollowing(..)|IntervalPreceding(..)|IntervalFollowing(..)=>unreachable!("decimal offset only admitted for RANGE"),
    }+i128::from(upper);
    x.clamp(0,size as i128) as usize
}
fn frame_at(frame:Option<WindowFrame>,pos:usize,group:usize,edges:&[usize])->(usize,usize){
    let start=edges[0];let size=edges[edges.len()-1]-start;
    let f=frame.unwrap_or(WindowFrame{unit:FrameUnit::Range,start:FrameBound::UnboundedPreceding,end:FrameBound::Current});
    let (a,b)=match f.unit{
        FrameUnit::Rows=>(start+clipped(f.start,pos,size,false),start+clipped(f.end,pos,size,true)),
        FrameUnit::Groups|FrameUnit::Range=>{
            let n=edges.len()-1;
            (edges[clipped(f.start,group,n,false)],edges[clipped(f.end,group,n,true)])
        }
    };
    (a,b.max(a))
}
fn offset_range(f:WindowFrame)->bool{
    f.unit==FrameUnit::Range&&[f.start,f.end].iter().any(|b|b.is_offset())
}
fn temporal_range(f:WindowFrame)->bool{
    f.unit==FrameUnit::Range&&[f.start,f.end].iter().any(|b|b.interval_offset().is_some())
}
fn range_key_type(t:LogicalType)->bool{
    matches!(t,LogicalType::TinyInt|LogicalType::SmallInt|LogicalType::Integer|LogicalType::BigInt|
        LogicalType::UTinyInt|LogicalType::USmallInt|LogicalType::UInteger|LogicalType::UBigInt)||t.is_decimal()
}
// Transform DESC to an ascending exact i128 coordinate. NULL keys
// form a separate contiguous peer group and are never numeric deltas.
struct RangeCoordinates{start:usize,values:Vec<i128>,scale:u8}
impl RangeCoordinates{
    fn new(source:&[Vec<Value>],permutation:&[usize],start:usize,end:usize,key:SortKey)->Result<Self,DatabaseError>{
        let (slot,desc,_)=key;
        let mut first=start;let mut values=Vec::new();let mut scale=0;
        for k in start..end{
            let v=&source[permutation[k]][slot];
            if *v==Value::Null{if values.is_empty(){first=k+1;}continue;}
            if let Value::Decimal(d)=v{scale=d.ty().scale();}
            let x=coefficient(v)?;
            values.push(if desc{x.checked_neg().ok_or(QueryError::Overflow)?}else{x});
        }
        Ok(Self{start:first,values,scale})
    }
    fn boundary(&self,k:usize,peer:usize,edges:&[usize],bound:FrameBound,upper:bool)->usize{
        use FrameBound::*;
        match bound{
            UnboundedPreceding=>edges[0],
            UnboundedFollowing=>edges[edges.len()-1],
            Current=>edges[peer+usize::from(upper)],
            b=>{
                let Some(x)=k.checked_sub(self.start).and_then(|i|self.values.get(i)).copied()
                    else{return edges[peer+usize::from(upper)];};
                let (preceding,n,s)=b.offset().expect("RANGE offset");
                // Compare exact distances rather than forming x +/- n:
                // the target need not fit the key's signed storage lane.
                // Keep sub-lattice fractions for strict endpoint tests.
                let (units,fraction)=if self.scale>=s{
                    (n.saturating_mul(10u128.pow(u32::from(self.scale-s))),false)
                }else{
                    let base=10u128.pow(u32::from(s-self.scale));
                    (n/base,n%base!=0)
                };
                let distance_cmp=|d:u128|d.cmp(&units).then_with(||if fraction{Ordering::Less}else{Ordering::Equal});
                self.start+self.values.partition_point(|&v|{
                    let cmp=if preceding{
                        if v>x{Ordering::Greater}else{distance_cmp(x.abs_diff(v)).reverse()}
                    }else if v<x{Ordering::Less}else{distance_cmp(x.abs_diff(v))};
                    if upper{cmp!=Ordering::Greater}else{cmp==Ordering::Less}
                })
            }
        }
    }
}

// Calendar RANGE keys retain their original date/timestamp coordinate.
// DATE keys are compared on a microsecond lattice in i128 to preserve
// sub-day boundaries and avoid overflowing an intermediate day product.
struct TemporalRange{
    start:usize,keys:Vec<i128>,raw:Vec<i64>,ty:LogicalType,descending:bool,
}
impl TemporalRange{
    fn new(source:&[Vec<Value>],permutation:&[usize],start:usize,end:usize,key:SortKey)->Result<Self,DatabaseError>{
        let (slot,descending,_)=key;
        let mut first=start;let mut keys=Vec::new();let mut raw=Vec::new();
        let mut ty=LogicalType::Timestamp;
        for k in start..end{
            let v=&source[permutation[k]][slot];
            let (t,r)=match v{
                Value::Null=>{if keys.is_empty(){first=k+1;}continue;},
                Value::Date(d)=>(LogicalType::Date,i64::from(*d)),
                Value::Timestamp(t)=>(LogicalType::Timestamp,*t),
                _=>return Err(error("invalid temporal RANGE key")),
            };
            ty=t;raw.push(r);
            let coord=if t==LogicalType::Date{
                if r==i64::from(i32::MIN){i128::from(i64::MIN)*1_000_000}
                else if r==i64::from(i32::MAX){i128::from(i64::MAX)*1_000_000}
                else{i128::from(r)*86_400_000_000}
            }else{i128::from(r)};
            keys.push(if descending{-coord}else{coord});
        }
        Ok(Self{start:first,keys,raw,ty,descending})
    }
    fn boundary(&self,k:usize,peer:usize,edges:&[usize],bound:FrameBound,upper:bool)->Result<usize,DatabaseError>{
        use FrameBound::*;
        Ok(match bound{
            UnboundedPreceding=>edges[0],
            UnboundedFollowing=>edges[edges.len()-1],
            Current=>edges[peer+usize::from(upper)],
            b=>{
                let Some(i)=k.checked_sub(self.start).filter(|&i|i<self.raw.len())else{
                    return Ok(edges[peer+usize::from(upper)]);
                };
                let (preceding,interval)=b.interval_offset().ok_or_else(||error("invalid temporal RANGE offset"))?;
                let raw=self.raw[i];
                let infinite=if self.ty==LogicalType::Date{
                    raw==i64::from(i32::MIN)||raw==i64::from(i32::MAX)
                }else{raw==i64::MIN||raw==i64::MAX};
                if infinite{return Ok(edges[peer+usize::from(upper)]);}
                let target=crate::temporal::apply_interval(self.ty,raw,interval,preceding!=self.descending)
                    .map_err(error)?;
                let target=if self.descending{-i128::from(target)}else{i128::from(target)};
                self.start+self.keys.partition_point(|&v|if upper{v<=target}else{v<target})
            }
        })
    }
}
enum RangeIndex{Numeric(RangeCoordinates),Temporal(TemporalRange)}
impl RangeIndex{
    fn boundary(&self,k:usize,peer:usize,edges:&[usize],bound:FrameBound,upper:bool)->Result<usize,DatabaseError>{
        match self{
            Self::Numeric(r)=>Ok(r.boundary(k,peer,edges,bound,upper)),
            Self::Temporal(r)=>r.boundary(k,peer,edges,bound,upper),
        }
    }
}
// At most three disjoint, ordered intervals. Clipping is essential:
// the current row and its peers may lie outside the original frame.
fn included(a:usize,b:usize,k:usize,peer:usize,next:usize,exclude:FrameExclude)->[(usize,usize);3]{
    let clip=|v:usize|v.clamp(a,b);
    let p=clip(peer);let q=clip(next);let c=clip(k);let d=clip(k+1);
    match exclude{
        FrameExclude::None=>[(a,b),(b,b),(b,b)],
        FrameExclude::Current=>[(a,c),(d,b),(b,b)],
        FrameExclude::Group=>[(a,p),(q,b),(b,b)],
        FrameExclude::Ties=>[(a,p),(c,d),(q,b)],
    }
}
fn pick_extreme(a:Option<usize>,b:Option<usize>,at:&impl Fn(usize)->Value,min:bool)->Option<usize>{
    match (a,b){
        (Some(a),Some(b))=>{
            let cmp=compare_values(&at(a),&at(b),false,false);
            Some(if (min&&cmp!=Ordering::Greater)||(!min&&cmp!=Ordering::Less){a}else{b})
        }
        (a,b)=>a.or(b),
    }
}
// Segment summary tree for discontinuous frames. Store positions only;
// logical payloads remain in the shared source. No value duplication.
struct ExtremaTree{start:usize,size:usize,nodes:Vec<Option<usize>>,min:bool}
impl ExtremaTree{
    fn new(start:usize,end:usize,at:&impl Fn(usize)->Value,min:bool)->Self{
        let size=(end-start).next_power_of_two();
        let mut nodes=vec![None;2*size];
        for k in start..end{if at(k)!=Value::Null{nodes[size+k-start]=Some(k);}}
        for i in (1..size).rev(){nodes[i]=pick_extreme(nodes[i*2],nodes[i*2+1],at,min);}
        Self{start,size,nodes,min}
    }
    fn query(&self,a:usize,b:usize,at:&impl Fn(usize)->Value)->Option<usize>{
        let mut l=self.size+a-self.start;let mut r=self.size+b-self.start;let mut best=None;
        while l<r{
            if l%2==1{best=pick_extreme(best,self.nodes[l],at,self.min);l+=1;}
            if r%2==1{r-=1;best=pick_extreme(best,self.nodes[r],at,self.min);}
            l/=2;r/=2;
        }
        best
    }
}
fn coefficient(v:&Value)->Result<i128,DatabaseError>{
    match v{
        Value::Integer(v)=>Ok(*v),Value::Unsigned(v)|Value::Count(v)=>i128::try_from(*v).map_err(|_|QueryError::Overflow.into()),
        Value::Decimal(v)=>Ok(v.coefficient()),Value::Null=>Ok(0),
        _=>Err(error("invalid exact window coefficient")),
    }
}

// Fixed two-limb signed prefix. Under the hard window cell limit,
// summing signed i128 coefficients needs fewer than 150 signed bits.
// Intermediate prefixes may exceed i128; only the final SQL result
// must fit its declared domain. No arbitrary-precision dependency.
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
struct WideSum{lo:u128,hi:i128}
impl WideSum{
    fn from_i128(v:i128)->Self{Self{lo:v as u128,hi:if v<0{-1}else{0}}}
    fn add(self,b:Self)->Self{
        let (lo,carry)=self.lo.overflowing_add(b.lo);
        Self{lo,hi:self.hi.wrapping_add(b.hi).wrapping_add(i128::from(carry))}
    }
    fn sub(self,b:Self)->Self{
        let (lo,borrow)=self.lo.overflowing_sub(b.lo);
        Self{lo,hi:self.hi.wrapping_sub(b.hi).wrapping_sub(i128::from(borrow))}
    }
    fn i128(self)->Option<i128>{
        let v=self.lo as i128;
        ((self.hi==0&&v>=0)||(self.hi== -1&&v<0)).then_some(v)
    }
    fn f64(self)->f64{
        if self.hi<0{return -Self::default().sub(self).f64();}
        self.hi as f64*2f64.powi(128)+self.lo as f64
    }
}
// Pairwise interval summaries avoid subtracting unrelated prefixes.
// Finite values are scaled by the largest magnitude in each subtree;
// compensation is retained across merges. Nonfinite inputs are tracked
// independently so excluded NaNs/infinities cannot contaminate a frame.
#[derive(Clone,Copy,Default)]
struct FloatSum{scale:f64,sum:f64,correction:f64,nan:bool,pos:bool,neg:bool}
impl FloatSum{
    fn from_value(v:&Value)->Result<Self,DatabaseError>{
        if *v==Value::Null{return Ok(Self::default());}
        let x=v.as_float().ok_or_else(||error("invalid floating window value"))?;
        if x.is_nan(){return Ok(Self{nan:true,..Self::default()});}
        if x.is_infinite(){return Ok(Self{pos:x.is_sign_positive(),neg:x.is_sign_negative(),..Self::default()});}
        Ok(Self{scale:x.abs(),sum:if x==0.0{0.0}else{x.signum()},..Self::default()})
    }
    fn add_scaled(&mut self,x:f64){
        let t=self.sum+x;
        self.correction+=if self.sum.abs()>=x.abs(){(self.sum-t)+x}else{(x-t)+self.sum};
        self.sum=t;
    }
    fn value(self,divisor:usize)->f64{
        if self.nan||(self.pos&&self.neg){f64::NAN}
        else if self.pos{f64::INFINITY}else if self.neg{f64::NEG_INFINITY}
        else{((self.sum+self.correction)/divisor as f64)*self.scale}
    }
}
fn merge_float(a:FloatSum,b:FloatSum)->Result<FloatSum,DatabaseError>{
    let scale=a.scale.max(b.scale);
    let mut out=FloatSum{scale,nan:a.nan||b.nan,pos:a.pos||b.pos,neg:a.neg||b.neg,..FloatSum::default()};
    if scale!=0.0{
        let x=a.scale/scale;let y=b.scale/scale;
        for v in [a.sum*x,a.correction*x,b.sum*y,b.correction*y]{out.add_scaled(v);}
    }
    Ok(out)
}

// Keep the original integer-only PairMoments kernel unchanged. The
// wider statistical path preserves exact coordinates for signed,
// unsigned and decimal domains, and centers differences before
// conversion to DOUBLE. Each axis is typed independently.
fn window_stat_domain(t:LogicalType)->bool{
    t.signed()||t.unsigned()||t.is_float()||t.is_decimal()||matches!(t,LogicalType::HugeInt|LogicalType::UHugeInt)
}
#[derive(Clone,Copy,Debug)]
enum StatCoordinate{Signed(i128,u8),Unsigned(u128),Float(f64)}
impl Default for StatCoordinate{fn default()->Self{Self::Signed(0,0)}}
impl StatCoordinate{
    fn from_value(v:&Value)->Result<Self,DatabaseError>{
        Ok(match v{
            Value::Integer(n)=>Self::Signed(*n,0),
            Value::Unsigned(n)=>Self::Unsigned(*n),
            Value::Decimal(d)=>Self::Signed(d.coefficient(),d.ty().scale()),
            Value::Float(_)=>Self::Float(v.as_float().ok_or_else(||error("invalid statistical float"))?),
            _=>return Err(error("invalid numeric statistical input")),
        })
    }
    fn real(self)->f64{
        match self{
            Self::Signed(n,s)=>n as f64/10f64.powi(i32::from(s)),
            Self::Unsigned(n)=>n as f64,
            Self::Float(n)=>n,
        }
    }
    fn difference(self,origin:Self)->Result<f64,DatabaseError>{
        // abs_diff also handles the full signed i128 range without
        // constructing an overflowing signed subtraction.
        Ok(match (self,origin){
            (Self::Signed(a,s),Self::Signed(b,t)) if s==t=>{
                let d=a.abs_diff(b) as f64/10f64.powi(i32::from(s));
                if a<b{-d}else{d}
            }
            (Self::Unsigned(a),Self::Unsigned(b))=>{
                let d=a.abs_diff(b) as f64;if a<b{-d}else{d}
            }
            (Self::Float(a),Self::Float(b))=>a-b,
            _=>return Err(error("inconsistent statistical coordinate domain")),
        })
    }
}
// Pairwise centered moments (Chan merge). Invalid floating values
// are carried as a state flag, not a tree-build error: a disjoint
// frame or an EXCLUDE may remove every offending observation.
#[derive(Clone,Copy,Debug,Default)]
struct NumericPairMoments{
    count:u128,ox:StatCoordinate,oy:StatCoordinate,
    mx:f64,my:f64,xx:f64,yy:f64,xy:f64,invalid:bool,
}
impl NumericPairMoments{
    fn leaf(x:&Value,y:&Value)->Result<Self,DatabaseError>{
        if *x==Value::Null||*y==Value::Null{return Ok(Self::default());}
        let ox=StatCoordinate::from_value(x)?;let oy=StatCoordinate::from_value(y)?;
        Ok(Self{count:1,ox,oy,invalid:!ox.real().is_finite()||!oy.real().is_finite(),..Self::default()})
    }
    fn merge(a:Self,b:Self)->Result<Self,DatabaseError>{
        if a.count==0{return Ok(b);}
        if b.count==0{return Ok(a);}
        let count=a.count.checked_add(b.count).ok_or(QueryError::Overflow)?;
        if a.invalid||b.invalid{return Ok(Self{count,invalid:true,..a});}
        let dx=b.ox.difference(a.ox)?+b.mx-a.mx;
        let dy=b.oy.difference(a.oy)?+b.my-a.my;
        let weight=b.count as f64/count as f64;
        let cross=a.count as f64*weight;
        let mut next=Self{count,ox:a.ox,oy:a.oy,mx:a.mx+dx*weight,my:a.my+dy*weight,
            xx:a.xx+b.xx+dx*dx*cross,yy:a.yy+b.yy+dy*dy*cross,xy:a.xy+b.xy+dx*dy*cross,invalid:false};
        next.invalid=[next.mx,next.my,next.xx,next.yy,next.xy].iter().any(|v|!v.is_finite());
        Ok(next)
    }
    fn value(self,kind:Statistic)->Result<Value,DatabaseError>{
        use Statistic::*;
        if kind==Count{return Ok(Value::Integer(i128::try_from(self.count).map_err(|_|QueryError::Overflow)?));}
        if self.count==0{return Ok(Value::Null);}
        // Nonfinite and overflow semantics are deliberately fail-closed
        // for moment results; REGR_COUNT does not require finite inputs.
        if self.invalid{return Err(error("nonfinite or overflowing statistical window moments"));}
        let n=self.count as f64;
        let sample=(self.count>1).then_some((self.count-1) as f64);
        let corr=||if self.xx==0.0||self.yy==0.0{f64::NAN}
            else{(self.xy/self.xx.sqrt()/self.yy.sqrt()).clamp(-1.0,1.0)};
        let slope=||if self.xx==0.0{None}else{Some(self.xy/self.xx)};
        let value=match kind{
            VarPop=>Some(self.yy/n),VarSamp=>sample.map(|d|self.yy/d),
            StddevPop=>Some((self.yy/n).sqrt()),StddevSamp=>sample.map(|d|(self.yy/d).sqrt()),
            CovarPop=>Some(self.xy/n),CovarSamp=>sample.map(|d|self.xy/d),Corr=>Some(corr()),
            Slope=>slope(),
            Intercept=>slope().map(|k|(-k).mul_add(self.ox.real(),self.oy.real())+(-k).mul_add(self.mx,self.my)),
            R2=>if self.xx==0.0{None}else if self.yy==0.0{Some(1.0)}else{let r=corr();Some(r*r)},
            AvgX=>Some(self.ox.real()+self.mx),AvgY=>Some(self.oy.real()+self.my),
            Sxx=>sample.map(|d|self.xx/d),Syy=>sample.map(|d|self.yy/d),
            Count=>unreachable!("count handled above"),
        };
        Ok(value.map_or(Value::Null,Value::float))
    }
}

fn merge_moments(mut a:PairMoments,b:PairMoments)->Result<PairMoments,DatabaseError>{
    a.merge(b).ok_or(QueryError::Overflow)?;Ok(a)
}
// Mergeable interval tree in logical sort order. Accumulate left and
// right fragments separately: centered moments are order-sensitive in
// floating arithmetic, even though the mathematical merge is associative.
struct SummaryTree<T>{start:usize,size:usize,nodes:Vec<T>}
impl<T:Copy+Default> SummaryTree<T>{
    fn new(start:usize,end:usize,leaf:impl Fn(usize)->Result<T,DatabaseError>,
        merge:impl Fn(T,T)->Result<T,DatabaseError>)->Result<Self,DatabaseError>{
        let size=(end-start).next_power_of_two();
        let mut nodes=vec![T::default();2*size];
        for i in start..end{nodes[size+i-start]=leaf(i)?;}
        for i in (1..size).rev(){nodes[i]=merge(nodes[2*i],nodes[2*i+1])?;}
        Ok(Self{start,size,nodes})
    }
    fn query(&self,a:usize,b:usize,merge:impl Fn(T,T)->Result<T,DatabaseError>)->Result<T,DatabaseError>{
        let mut l=self.size+a-self.start;let mut r=self.size+b-self.start;
        let mut left=T::default();let mut right=T::default();
        while l<r{
            if l%2==1{left=merge(left,self.nodes[l])?;l+=1;}
            if r%2==1{r-=1;right=merge(self.nodes[r],right)?;}
            l/=2;r/=2;
        }
        merge(left,right)
    }
    fn intervals(&self,spans:&[(usize,usize);3],merge:impl Fn(T,T)->Result<T,DatabaseError>+Copy)->Result<T,DatabaseError>{
        spans.iter().try_fold(T::default(),|acc,&(a,b)|merge(acc,self.query(a,b,merge)?))
    }
}
fn call_intervals(c:&Call,k:usize,start:usize,peer_index:&[usize],edges:&[usize],
    range:Option<&RangeIndex>)->Result<[(usize,usize);3],DatabaseError>{
    let peer=peer_index[k-start];
    let (a,b)=if let Some(f)=c.frame.filter(|f|offset_range(*f)){
        let r=range.ok_or_else(||error("missing RANGE coordinates"))?;
        let a=r.boundary(k,peer,edges,f.start,false)?;
        let b=r.boundary(k,peer,edges,f.end,true)?;(a,b.max(a))
    }else{frame_at(c.frame,k-start,peer,edges)};
    Ok(included(a,b,k,edges[peer],edges[peer+1],c.exclude))
}


// Coordinate-compressed wavelet matrix. At each bit level a prefix
// counts zeros, allowing exact rank selection over up to three
// disjoint source intervals without materializing or sorting frames.
struct RankLevel{zero:Vec<u32>,total:usize}
struct WindowRanks{start:usize,levels:Vec<RankLevel>,values:Vec<Value>}
impl WindowRanks{
    fn new<'a>(start:usize,end:usize,at:&impl Fn(usize)->&'a Value)->Result<Self,DatabaseError>{
        let mut positions=(start..end).filter(|&k|*at(k)!=Value::Null).collect::<Vec<_>>();
        positions.sort_unstable_by(|&a,&b|compare_values(at(a),at(b),false,false));
        let mut values:Vec<Value>=Vec::new();
        let mut ranks=vec![0usize;end-start];
        for k in positions{
            if values.last().is_none_or(|v|compare_values(v,at(k),false,false)!=Ordering::Equal){
                values.push(at(k).clone());
            }
            ranks[k-start]=values.len()-1;
        }
        // NULL has an extra greatest rank; callers ask only for ranks
        // strictly below the number of non-NULL observations.
        for k in start..end{if *at(k)==Value::Null{ranks[k-start]=values.len();}}
        let bits=usize::BITS-values.len().leading_zeros();
        let cells=(end-start+1).checked_mul(bits as usize).ok_or(QueryError::Overflow)?;
        if cells>MAX_WINDOW_CELLS{return Err(QueryError::JoinOutputLimit.into());}
        let mut levels=Vec::with_capacity(bits as usize);
        for bit in (0..bits).rev(){
            let mut zero=Vec::with_capacity(ranks.len()+1);zero.push(0u32);
            let mut left=Vec::new();let mut right=Vec::new();
            for rank in ranks{
                let is_zero=(rank>>bit)&1==0;
                zero.push(zero.last().copied().unwrap()+u32::from(is_zero));
                if is_zero{left.push(rank);}else{right.push(rank);}
            }
            let total=left.len();left.extend(right);ranks=left;
            levels.push(RankLevel{zero,total});
        }
        Ok(Self{start,levels,values})
    }
    fn select(&self,spans:&[(usize,usize);3],mut rank:usize)->Result<&Value,DatabaseError>{
        let mut spans=spans.map(|(a,b)|(a-self.start,b-self.start));
        let mut value=0usize;
        for l in &self.levels{
            let zeros:usize=spans.iter().map(|&(a,b)|(l.zero[b]-l.zero[a]) as usize).sum();
            let right=rank>=zeros;value=(value<<1)|usize::from(right);
            if right{rank-=zeros;}
            for (a,b) in &mut spans{
                let za=l.zero[*a] as usize;let zb=l.zero[*b] as usize;
                if right{*a=l.total+*a-za;*b=l.total+*b-zb;}else{*a=za;*b=zb;}
            }
        }
        self.values.get(value).ok_or_else(||error("invalid window quantile rank"))
    }
}
fn window_quantile(c:&Call,ranks:&WindowRanks,spans:&[(usize,usize);3],n:usize)->Result<Value,DatabaseError>{
    use WindowKind::*;
    let (num,den,continuous)=match c.kind{
        QuantileCont(n,d)=>(n,d,true),QuantileDisc(n,d)=>(n,d,false),
        Median=>(1,2,c.ty.is_float()||c.ty.is_decimal()),_=>return Err(error("invalid window quantile")),
    };
    let p=u128::from(num.unsigned_abs());let d=u128::from(den);
    let direction=|i:usize|if num<0{n-1-i}else{i};
    if !continuous{
        let i=crate::numeric::quantile_decimal_rank(n,p,d).ok_or_else(||error("invalid discrete quantile"))?;
        return Ok(ranks.select(spans,direction(i))?.clone());
    }
    let position=(n-1) as u128*p;
    let lo=(position/d) as usize;let rem=position%d;
    let hi=lo+usize::from(rem!=0);
    let a=ranks.select(spans,direction(lo))?;let b=ranks.select(spans,direction(hi))?;
    let fraction=rem as f64/d as f64;
    if let LogicalType::Decimal(ty)=c.ty{
        let v=crate::numeric::quantile_interpolate_coeff(coefficient(a)?,coefficient(b)?,fraction).ok_or(QueryError::Overflow)?;
        return Ok(Value::Decimal(crate::numeric::Decimal::from_scaled(ty,v).map_err(|_|QueryError::Overflow)?));
    }
    let real=|v:&Value|->Result<f64,DatabaseError>{
        if let Some(x)=v.as_float(){Ok(x)}else{Ok(coefficient(v)? as f64)}
    };
    let x=real(a)?;let y=real(b)?;
    let v=if rem==0||a==b{x}else if fraction==0.5&&matches!(a,Value::Integer(_)|Value::Unsigned(_)){
        crate::numeric::scaled_mean(coefficient(a)?.checked_add(coefficient(b)?).ok_or(QueryError::Overflow)?,2,0).ok_or(QueryError::Overflow)?
    }else{x*(1.0-fraction)+y*fraction};
    Ok(Value::float(if c.ty==LogicalType::Float{f64::from(v as f32)}else{v}))
}

// Process each payload separately, so only one validity/sum prefix and
// one monotone extrema deque are live at a time. SUM, AVG and COUNT
// with different frames reuse the same prefix; no n-by-frame expansion.

// Exact DISTINCT/MODE fallback, bounded by the same global work budget.
// Preserve first occurrence for MODE ties; NULL and filtered rows do
// not enter the support. Ordinary windows retain the faster kernels.
fn evaluate_frequency_window(c:&Call,source:&[Vec<Value>],permutation:&[usize],edges:&[usize],
    peers:&[usize],range:Option<&RangeIndex>,filter_start:usize,output:&mut [Vec<Value>],
    work:&mut usize)->Result<(),DatabaseError>{
    use WindowKind::*;
    let start=edges[0];let end=edges[edges.len()-1];
    let slot=c.value.ok_or_else(||error("frequency window needs a value"))?;
    for k in start..end{
        let spans=call_intervals(c,k,start,peers,edges,range)?;
        let visits:usize=spans.iter().map(|&(a,b)|b-a).sum();
        *work=work.checked_add(visits).ok_or(QueryError::Overflow)?;
        if *work>MAX_WINDOW_WORK{return Err(QueryError::JoinOutputLimit.into());}
        let mut counts=std::collections::HashMap::<&Value,(usize,usize)>::new();
        let mut unique=Vec::<&Value>::new();
        for (a,b) in spans{
            for j in a..b{
                let row=&source[permutation[j]];
                if c.filter.is_some_and(|i|row[filter_start+i]!=Value::Boolean(true)){continue;}
                let v=&row[slot];if *v==Value::Null{continue;}
                let entry=counts.entry(v).or_insert((0,j));
                if entry.0==0{unique.push(v);}
                entry.0+=1;
            }
        }
        let n=unique.len();
        let value=match c.kind{
            Count=>Value::Integer(n as i128),
            _ if n==0=>Value::Null,
            Mode=>{
                let mut best=unique[0];let mut frequency=0;
                for v in unique{let count=counts[v].0;if count>frequency{best=v;frequency=count;}}
                best.clone()
            }
            Min|Max=>{
                let mut best=unique[0];
                for v in unique{let cmp=compare_values(v,best,false,false);
                    if (c.kind==Min&&cmp==Ordering::Less)||(c.kind==Max&&cmp==Ordering::Greater){best=v;}}
                best.clone()
            }
            Sum|Avg=>{
                if matches!(unique[0],Value::Float(_)){
                    let mut state=FloatSum::default();
                    for v in unique{state=merge_float(state,FloatSum::from_value(v)?)?;}
                    Value::float(state.value(if c.kind==Avg{n}else{1}))
                }else{
                    let scale=match unique[0]{Value::Decimal(d)=>d.ty().scale(),_=>0};
                    let mut sum=WideSum::default();
                    for v in unique{sum=sum.add(WideSum::from_i128(coefficient(v)?));}
                    match c.ty{
                        LogicalType::Decimal(d)=>Value::Decimal(crate::numeric::Decimal::from_scaled(d,sum.i128().ok_or(QueryError::Overflow)?).map_err(|_|QueryError::Overflow)?),
                        LogicalType::Double=>Value::float(sum.f64()/(10f64.powi(i32::from(scale))*n as f64)),
                        _=>Value::Integer(sum.i128().ok_or(QueryError::Overflow)?),
                    }
                }
            }
            _=>return Err(error("unsupported DISTINCT window aggregate")),
        };
        output[permutation[k]][c.output]=value;
    }
    Ok(())
}

// Relative functions use the current row's auxiliary values, never
// the target row's. A missing target and a present NULL are distinct.
fn relative_offset(c:&Call,row:&[Value],aux_start:usize)->Result<Option<i128>,DatabaseError>{
    let (lag,default_offset)=match c.kind{
        WindowKind::Lag(n)=>(true,n),WindowKind::Lead(n)=>(false,n),
        _=>return Err(error("invalid relative function")),
    };
    let n=if let Some(i)=c.offset_arg{
        match row.get(aux_start+i){
            Some(Value::Null)=>return Ok(None),
            Some(Value::Integer(n))=>*n,
            _=>return Err(error("invalid relative offset")),
        }
    }else{default_offset as i128};
    Ok(Some(if lag{-n}else{n}))
}
fn relative_default(c:&Call,row:&[Value],aux_start:usize)->Value{
    c.default_arg.map_or(Value::Null,|i|row[aux_start+i].clone())
}

fn evaluate_frames(source:&[Vec<Value>],permutation:&[usize],calls:&[Call],edges:&[usize],
    peer_index:&[usize],order:&[SortKey],output:&mut [Vec<Value>],filter_start:usize,work:&mut usize)->Result<(),DatabaseError>{
    use WindowKind::*;
    let start=edges[0];let end=edges[edges.len()-1];let size=end-start;
    let range=if calls.iter().any(|c|c.frame.is_some_and(offset_range)){
        let key=*order.first().ok_or_else(||error("RANGE requires ORDER BY"))?;
        if calls.iter().any(|c|c.frame.is_some_and(temporal_range)){
            Some(RangeIndex::Temporal(TemporalRange::new(source,permutation,start,end,key)?))
        }else{Some(RangeIndex::Numeric(RangeCoordinates::new(source,permutation,start,end,key)?))}
    }else{None};
    let passes=|k:usize,f:Option<usize>|f.is_none_or(|i|source[permutation[k]][filter_start+i]==Value::Boolean(true));
    let mut by_value=BTreeMap::<(Option<usize>,Option<usize>),Vec<&Call>>::new();
    let mut pairs=BTreeMap::<(usize,usize,Option<usize>),Vec<&Call>>::new();
    for c in calls{
        if c.distinct||c.kind==Mode{
            evaluate_frequency_window(c,source,permutation,edges,peer_index,range.as_ref(),filter_start,output,work)?;
        }else if let Stat(_)=c.kind{
            let y=c.value.ok_or_else(||error("missing statistical value"))?;
            pairs.entry((c.second.unwrap_or(y),y,c.filter)).or_default().push(c);
        }else if c.kind.framed()||c.ignore_nulls{by_value.entry((c.value,c.filter)).or_default().push(c);}
    }
    for ((x,y,filter),group) in pairs{
        // Determine whether every contributing pair fits the original
        // i64 kernel. All-NULL/filtered partitions are safe there too.
        let small_integer=|v:&Value|matches!(v,Value::Integer(n) if i64::try_from(*n).is_ok());
        let narrow=(start..end).all(|k|{
            if !passes(k,filter){return true;}
            let row=&source[permutation[k]];
            row[x]==Value::Null||row[y]==Value::Null||(small_integer(&row[x])&&small_integer(&row[y]))
        });
        if !narrow{
            let tree=SummaryTree::new(start,end,|k|{
                if !passes(k,filter){return Ok(NumericPairMoments::default());}
                let row=&source[permutation[k]];
                NumericPairMoments::leaf(&row[x],&row[y])
            },NumericPairMoments::merge)?;
            for c in group{
                let Stat(stat)=c.kind else{return Err(error("invalid statistical call"));};
                for k in start..end{
                    let spans=call_intervals(c,k,start,peer_index,edges,range.as_ref())?;
                    let state=tree.intervals(&spans,NumericPairMoments::merge)?;
                    output[permutation[k]][c.output]=state.value(stat)?;
                }
            }
            continue;
        }
        let tree=SummaryTree::new(start,end,|k|{
            let row=&source[permutation[k]];
            let mut p=PairMoments::default();
            if !passes(k,filter){return Ok(p);}
            match (&row[x],&row[y]){
                (Value::Null,_)|(_,Value::Null)=>{},
                (Value::Integer(x),Value::Integer(y))=>{
                    p.add_affine(i64::try_from(*x).map_err(|_|QueryError::Overflow)?,0,
                        i64::try_from(*y).map_err(|_|QueryError::Overflow)?,0,1,1).ok_or(QueryError::Overflow)?;
                }
                _=>return Err(error("invalid statistical window input")),
            }
            Ok(p)
        },merge_moments)?;
        for c in group{
            let Stat(stat)=c.kind else{return Err(error("invalid statistical call"));};
            for k in start..end{
                let spans=call_intervals(c,k,start,peer_index,edges,range.as_ref())?;
                let state=tree.intervals(&spans,merge_moments)?;
                output[permutation[k]][c.output]=if stat==Statistic::Count{Value::Integer(state.count as i128)}
                    else{state.value(stat).map_or(Value::Null,Value::float)};
            }
        }
    }
    for ((slot,filter),group) in by_value{
        let null=Value::Null;
        let at=|k:usize|->&Value{if passes(k,filter){&source[permutation[k]][slot.expect("window payload")]}else{&null}};
        let valid=|k:usize|passes(k,filter)&&(slot.is_none()||*at(k)!=Value::Null);
        let rank_index=if group.iter().any(|c|matches!(c.kind,Median|QuantileCont(..)|QuantileDisc(..))){
            Some(WindowRanks::new(start,end,&at)?)
        }else{None};
        let need_sum=group.iter().any(|c|matches!(c.kind,Sum|Avg));
        let floating=need_sum&&(start..end).any(|k|matches!(at(k),Value::Float(_)));
        let exact_sum=need_sum&&!floating;
        let floats=if floating{
            Some(SummaryTree::new(start,end,|k|Ok(FloatSum::from_value(at(k))?),merge_float)?)
        }else{None};
        let scale=if exact_sum{(start..end).find_map(|k|match at(k){Value::Decimal(v)=>Some(v.ty().scale()),_=>None}).unwrap_or(0)}else{0};
        let mut count=Vec::with_capacity(size+1);count.push(0usize);
        let mut sum=Vec::new();if exact_sum{sum.reserve(size+1);sum.push(WideSum::default());}
        let mut nonnull=Vec::new();
        for k in start..end{
            let is_valid=valid(k);
            count.push(count.last().copied().unwrap()+usize::from(is_valid));
            if is_valid{nonnull.push(k);}
            if exact_sum{
                sum.push(sum.last().copied().unwrap().add(WideSum::from_i128(coefficient(at(k))?)));
            }
        }
        let owned=|k|at(k).clone();
        let min_tree=group.iter().any(|c|c.kind==Min&&(c.exclude!=FrameExclude::None||c.frame.is_some_and(offset_range)))
            .then(||ExtremaTree::new(start,end,&owned,true));
        let max_tree=group.iter().any(|c|c.kind==Max&&(c.exclude!=FrameExclude::None||c.frame.is_some_and(offset_range)))
            .then(||ExtremaTree::new(start,end,&owned,false));
        for c in group{
            let mut deque=VecDeque::<usize>::new();let mut added=start;
            for k in start..end{
                let intervals=call_intervals(c,k,start,peer_index,edges,range.as_ref())?;
                let (a,b)=intervals[0]; // used only for contiguous, non-excluded deque frames
                let cnt:usize=intervals.iter().map(|&(l,r)|count[r-start]-count[l-start]).sum();
                let v=match c.kind{
                    Count|CountStar=>Value::Integer(cnt as i128),
                    Median|QuantileCont(..)|QuantileDisc(..)=>{
                        if cnt==0{Value::Null}else{
                            let ranks=rank_index.as_ref().ok_or_else(||error("missing window rank index"))?;
                            window_quantile(c,ranks,&intervals,cnt)?
                        }
                    }
                    Sum|Avg=>{
                        if cnt==0{Value::Null}
                        else if let Some(tree)=floats.as_ref(){
                            let state=tree.intervals(&intervals,merge_float)?;
                            Value::float(state.value(if c.kind==Avg{cnt}else{1}))
                        }else{
                            let delta=intervals.iter().fold(WideSum::default(),|acc,&(l,r)|acc.add(sum[r-start].sub(sum[l-start])));
                            match c.ty{
                                LogicalType::Decimal(d)=>Value::Decimal(crate::numeric::Decimal::from_scaled(d,delta.i128().ok_or(QueryError::Overflow)?).map_err(|_|QueryError::Overflow)?),
                                LogicalType::Double=>Value::float(delta.f64()/(10f64.powi(i32::from(scale))*cnt as f64)),
                                _=>Value::Integer(delta.i128().ok_or(QueryError::Overflow)?),
                            }
                        }
                    }
                    Min|Max if c.exclude!=FrameExclude::None||c.frame.is_some_and(offset_range)=>{
                        let tree=if c.kind==Min{min_tree.as_ref()}else{max_tree.as_ref()}.ok_or_else(||error("missing extrema tree"))?;
                        let best=intervals.iter().fold(None,|best,&(l,r)|
                            pick_extreme(best,tree.query(l,r,&owned),&owned,c.kind==Min));
                        best.map_or(Value::Null,|j|at(j).clone())
                    }
                    Min|Max=>{
                        // All admitted frame boundaries are monotone.
                        // Remove expired indices, append each row once,
                        // and retain a monotone deque of candidate extrema.
                        while deque.front().is_some_and(|&j|j<a){deque.pop_front();}
                        added=added.max(a);
                        while added<b{
                            if valid(added){
                                while deque.back().is_some_and(|&j|{
                                    let cmp=compare_values(at(j),at(added),false,false);
                                    if c.kind==Min{cmp!=Ordering::Less}else{cmp!=Ordering::Greater}
                                }){deque.pop_back();}
                                deque.push_back(added);
                            }
                            added+=1;
                        }
                        if a==b{Value::Null}else{deque.front().map_or(Value::Null,|&j|at(j).clone())}
                    }
                    FirstValue|LastValue|NthValue(_)=>{
                        let lengths=intervals.map(|(l,r)|if c.ignore_nulls{count[r-start]-count[l-start]}else{r-l});
                        let total:usize=lengths.iter().sum();
                        let target=match c.kind{FirstValue=>Some(0),LastValue=>total.checked_sub(1),NthValue(n)=>Some(n-1),_=>None};
                        let pos=target.and_then(|mut j|{
                            for ((l,_),len) in intervals.into_iter().zip(lengths){
                                if j<len{return if c.ignore_nulls{nonnull.get(count[l-start]+j).copied()}else{Some(l+j)};}
                                j-=len;
                            }
                            None
                        });
                        pos.map_or(Value::Null,|j|at(j).clone())
                    }
                    Lag(_)|Lead(_)=>{
                        let current=&source[permutation[k]];
                        match relative_offset(c,current,filter_start)?{
                            None=>Value::Null,
                            Some(0)=>at(k).clone(),
                            Some(delta)=>{
                                // Prefix ranks are defined on the sorted
                                // partition, and the offset on the current row.
                                let rank=if delta<0{count[k-start] as i128+delta}
                                    else{count[k-start+1] as i128+delta-1};
                                usize::try_from(rank).ok().and_then(|j|nonnull.get(j))
                                    .map_or_else(||relative_default(c,current,filter_start),|&j|at(j).clone())
                            }
                        }
                    }
                    _=>return Err(error("invalid framed window function")),
                };
                output[permutation[k]][c.output]=v;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};rows
    }
    #[test]
    fn exact_bucket_distribution(){
        assert_eq!((0..10).map(|p|bucket(p,10,3)).collect::<Vec<_>>(),vec![1,1,1,1,2,2,2,3,3,3]);
        assert_eq!((0..3).map(|p|bucket(p,3,5)).collect::<Vec<_>>(),vec![1,2,3]);
        assert_eq!(bucket(0,1,usize::MAX),1);
    }
    #[test]
    fn shared_ranking_peers_partitions_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE w(id INTEGER,g INTEGER,x INTEGER)").unwrap();
        db.execute("INSERT INTO w VALUES (1,1,10),(2,1,10),(3,1,20),(4,1,NULL),(5,2,10),(6,NULL,5)").unwrap();
        let r=rows(&mut db,"SELECT id,rank() OVER (PARTITION BY g ORDER BY x),dense_rank() OVER (PARTITION BY g ORDER BY x),percent_rank() OVER (PARTITION BY g ORDER BY x),cume_dist() OVER (PARTITION BY g ORDER BY x) FROM w ORDER BY id");
        let i=Value::Integer;let f=Value::float;
        assert_eq!(r,vec![vec![i(1),i(1),i(1),f(0.0),f(0.5)],vec![i(2),i(1),i(1),f(0.0),f(0.5)],
            vec![i(3),i(3),i(2),f(2.0/3.0),f(0.75)],vec![i(4),i(4),i(3),f(1.0),f(1.0)],
            vec![i(5),i(1),i(1),f(0.0),f(1.0)],vec![i(6),i(1),i(1),f(0.0),f(1.0)]]);
    }
    #[test]
    fn lag_lead_default_frames_ctas_and_hidden_sort(){
        let mut db=Database::default();
        db.execute("CREATE TABLE w(id INTEGER,g INTEGER,s VARCHAR)").unwrap();
        db.execute("INSERT INTO w VALUES (3,1,'c'),(1,1,'a'),(2,1,NULL),(4,2,'d')").unwrap();
        let r=rows(&mut db,"SELECT id,row_number() OVER (PARTITION BY g ORDER BY id),lag(s) OVER (PARTITION BY g ORDER BY id),lead(s,2) OVER (PARTITION BY g ORDER BY id),first_value(s) OVER (PARTITION BY g ORDER BY id),last_value(s) OVER (PARTITION BY g ORDER BY id),ntile(2) OVER (PARTITION BY g ORDER BY id) FROM w ORDER BY id");
        let i=Value::Integer;let t=|s:&str|Value::Text(s.into());let z=Value::Null;
        assert_eq!(r,vec![vec![i(1),i(1),z.clone(),t("c"),t("a"),t("a"),i(1)],
            vec![i(2),i(2),t("a"),z.clone(),t("a"),z.clone(),i(1)],
            vec![i(3),i(3),z.clone(),z.clone(),t("a"),t("c"),i(2)],
            vec![i(4),i(1),z.clone(),z,t("d"),t("d"),i(1)]]);
        db.execute("CREATE TABLE wout AS SELECT lag(s) OVER (ORDER BY id) AS prev,row_number() OVER (ORDER BY id) AS rn FROM w ORDER BY id LIMIT 2").unwrap();
        assert_eq!(db.column_types("wout"),Some(&[LogicalType::Varchar,LogicalType::BigInt][..]));
        assert_eq!(rows(&mut db,"SELECT rn FROM wout ORDER BY rn"),vec![vec![i(1)],vec![i(2)]]);
        assert_eq!(rows(&mut db,"SELECT rank() OVER () FROM w WHERE id=99"),Vec::<Vec<Value>>::new());
        assert_eq!(rows(&mut db,"SELECT row_number() OVER ()"),vec![vec![i(1)]]);
        assert!(db.execute("SELECT ntile(0) OVER () FROM w").is_err());
    }
}


#[cfg(test)]
mod advanced_frame_tests{
    use super::*;
    use WindowKind::*;
    use FrameBound::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};rows
    }
    #[test]
    fn frame_coordinates_match_direct_membership(){
        let edges=[10,12,15,16];
        let peer=[0,0,1,1,1,2];
        let bounds=[UnboundedPreceding,Preceding(4),Preceding(1),Current,Following(1),Following(4),UnboundedFollowing];
        let coordinate=|b:FrameBound|match b{
            UnboundedPreceding=>i128::MIN,UnboundedFollowing=>i128::MAX,
            Preceding(n)=>-(n as i128),Current=>0,Following(n)=>n as i128,
            DecimalPreceding(..)|DecimalFollowing(..)|IntervalPreceding(..)|IntervalFollowing(..)=>unreachable!(),
        };
        for unit in [FrameUnit::Rows,FrameUnit::Groups]{
            for &a in &bounds{for &b in &bounds{
                if a==UnboundedFollowing||b==UnboundedPreceding||coordinate(a)>coordinate(b){continue;}
                let f=Some(WindowFrame{unit,start:a,end:b});
                for k in 0..6{
                    let (lo,hi)=frame_at(f,k,peer[k],&edges);
                    let actual=(lo..hi).collect::<Vec<_>>();
                    let expected=(0..6).filter(|&j|{
                        let delta=if unit==FrameUnit::Rows{j as i128-k as i128}
                            else{peer[j] as i128-peer[k] as i128};
                        coordinate(a)<=delta&&delta<=coordinate(b)
                    }).map(|j|j+10).collect::<Vec<_>>();
                    assert_eq!(actual,expected,"{unit:?} {a:?} {b:?} at {k}");
                }
            }}
        }
    }
    #[test]
    fn moving_aggregates_and_empty_frames(){
        let mut db=Database::default();
        db.execute("CREATE TABLE f(id INTEGER,g INTEGER,x BIGINT)").unwrap();
        db.execute("INSERT INTO f VALUES (1,1,10),(2,1,NULL),(3,1,30),(4,1,5),(5,2,7)").unwrap();
        let r=rows(&mut db,"SELECT id,SUM(x) OVER (PARTITION BY g ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW),AVG(x) OVER (PARTITION BY g ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW),COUNT(x) OVER (PARTITION BY g ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW),COUNT(*) OVER (PARTITION BY g ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW),MIN(x) OVER (PARTITION BY g ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW),MAX(x) OVER (PARTITION BY g ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW) FROM f ORDER BY id");
        let i=Value::Integer;let f=Value::float;
        assert_eq!(r,vec![vec![i(1),i(10),f(10.0),i(1),i(1),i(10),i(10)],
            vec![i(2),i(10),f(10.0),i(1),i(2),i(10),i(10)],
            vec![i(3),i(30),f(30.0),i(1),i(2),i(30),i(30)],
            vec![i(4),i(35),f(17.5),i(2),i(2),i(5),i(30)],
            vec![i(5),i(7),f(7.0),i(1),i(1),i(7),i(7)]]);
        let r=rows(&mut db,"SELECT SUM(x) OVER (ORDER BY id ROWS BETWEEN 2 FOLLOWING AND 3 FOLLOWING),COUNT(*) OVER (ORDER BY id ROWS BETWEEN 2 FOLLOWING AND 3 FOLLOWING),MIN(x) OVER (ORDER BY id ROWS BETWEEN 2 FOLLOWING AND 3 FOLLOWING) FROM f ORDER BY id");
        assert_eq!(r[0],vec![i(35),i(2),i(5)]);
        assert_eq!(r[4],vec![Value::Null,i(0),Value::Null]);
    }
    #[test]
    fn range_peers_groups_and_ignore_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE f(id INTEGER,k INTEGER,x BIGINT)").unwrap();
        db.execute("INSERT INTO f VALUES (1,1,10),(2,1,NULL),(3,2,30),(4,3,NULL),(5,3,50)").unwrap();
        let r=rows(&mut db,"SELECT id,COUNT(*) OVER (ORDER BY k RANGE BETWEEN CURRENT ROW AND CURRENT ROW),SUM(x) OVER (ORDER BY k GROUPS BETWEEN 1 PRECEDING AND CURRENT ROW),COUNT(*) OVER (ORDER BY k),COUNT(*) OVER () FROM f ORDER BY id");
        let i=Value::Integer;let z=Value::Null;
        assert_eq!(r,vec![vec![i(1),i(2),i(10),i(2),i(5)],vec![i(2),i(2),i(10),i(2),i(5)],
            vec![i(3),i(1),i(40),i(3),i(5)],vec![i(4),i(2),i(80),i(5),i(5)],vec![i(5),i(2),i(80),i(5),i(5)]]);
        let r=rows(&mut db,"SELECT lag(x IGNORE NULLS) OVER (ORDER BY id),lead(x IGNORE NULLS) OVER (ORDER BY id),nth_value(x,2 IGNORE NULLS) OVER (ORDER BY id),last_value(x IGNORE NULLS) OVER (ORDER BY id) FROM f ORDER BY id");
        assert_eq!(r,vec![vec![z.clone(),i(30),z.clone(),i(10)],vec![i(10),i(30),z.clone(),i(10)],
            vec![i(10),i(50),i(30),i(30)],vec![i(30),i(50),i(30),i(30)],vec![i(30),z,i(30),i(50)]]);
    }
    #[test]
    fn exact_decimal_and_ctas(){
        let mut db=Database::default();
        db.execute("CREATE TABLE f(id INTEGER,x DECIMAL(12,2))").unwrap();
        db.execute("INSERT INTO f VALUES (1,0.10),(2,0.20),(3,NULL),(4,-0.05)").unwrap();
        db.execute("CREATE TABLE f_out AS SELECT id,SUM(x) OVER (ORDER BY id ROWS UNBOUNDED PRECEDING) AS total,AVG(x) OVER () AS av,COUNT(x) OVER () AS n FROM f").unwrap();
        assert_eq!(db.column_types("f_out"),Some(&[LogicalType::Integer,LogicalType::Decimal(crate::numeric::DecimalType::new(38,2).unwrap()),LogicalType::Double,LogicalType::BigInt][..]));
        let r=rows(&mut db,"SELECT total FROM f_out ORDER BY id");
        for (row,want) in r.iter().zip([10,30,30,25]){
            assert!(matches!(row[0],Value::Decimal(v) if v.coefficient()==want));
        }
        assert!(db.execute("SELECT SUM(x) OVER (ORDER BY id ROWS BETWEEN 1 FOLLOWING AND 1 PRECEDING) FROM f").is_err());
        assert!(db.execute("SELECT SUM(x) OVER (ORDER BY id,x RANGE BETWEEN 1 PRECEDING AND CURRENT ROW) FROM f").is_err());
    }
}


#[cfg(test)]
mod range_exclusion_qualify_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};rows
    }
    #[test]
    fn disjoint_intervals_match_reference_membership(){
        let edges=[0,2,5,6];
        let peer=[0,0,1,1,1,2];
        for a in 0..=6{for b in a..=6{for k in 0..6{
            let g=peer[k];let p=edges[g];let q=edges[g+1];
            for mode in [FrameExclude::None,FrameExclude::Current,FrameExclude::Group,FrameExclude::Ties]{
                let actual=included(a,b,k,p,q,mode).into_iter().flat_map(|(l,r)|l..r).collect::<Vec<_>>();
                let expected=(a..b).filter(|&j|match mode{
                    FrameExclude::None=>true,FrameExclude::Current=>j!=k,
                    FrameExclude::Group=>j<p||j>=q,
                    FrameExclude::Ties=>j==k||j<p||j>=q,
                }).collect::<Vec<_>>();
                assert_eq!(actual,expected,"{a} {b} {k} {mode:?}");
            }
        }}}
    }
    #[test]
    fn integer_range_offsets_ascending_descending_and_nulls(){
        let mut db=Database::default();
        db.execute("CREATE TABLE r(id INTEGER,k BIGINT,x BIGINT)").unwrap();
        db.execute("INSERT INTO r VALUES (1,1,10),(2,3,20),(3,3,30),(4,6,40),(5,NULL,50),(6,NULL,60)").unwrap();
        let r=rows(&mut db,"SELECT id,SUM(x) OVER (ORDER BY k RANGE BETWEEN 2 PRECEDING AND CURRENT ROW),SUM(x) OVER (ORDER BY k DESC NULLS FIRST RANGE BETWEEN 2 PRECEDING AND CURRENT ROW),COUNT(*) OVER (ORDER BY k RANGE BETWEEN 1 FOLLOWING AND 2 FOLLOWING),MIN(x) OVER (ORDER BY k RANGE BETWEEN 2 PRECEDING AND CURRENT ROW) FROM r ORDER BY id");
        let i=Value::Integer;
        assert_eq!(r,vec![vec![i(1),i(10),i(60),i(2),i(10)],vec![i(2),i(60),i(50),i(0),i(10)],
            vec![i(3),i(60),i(50),i(0),i(10)],vec![i(4),i(40),i(40),i(0),i(40)],
            vec![i(5),i(110),i(110),i(2),i(50)],vec![i(6),i(110),i(110),i(2),i(50)]]);
    }
    #[test]
    fn exclude_aggregates_and_values_with_peers(){
        let mut db=Database::default();
        db.execute("CREATE TABLE r(id INTEGER,k BIGINT,x BIGINT)").unwrap();
        db.execute("INSERT INTO r VALUES (1,1,10),(2,2,20),(3,2,NULL),(4,2,40),(5,3,50)").unwrap();
        let r=rows(&mut db,"SELECT id,SUM(x) OVER (ORDER BY k ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING EXCLUDE CURRENT ROW),COUNT(*) OVER (ORDER BY k ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING EXCLUDE GROUP),MIN(x) OVER (ORDER BY k ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING EXCLUDE TIES),NTH_VALUE(x,2 IGNORE NULLS) OVER (ORDER BY k ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING EXCLUDE GROUP) FROM r ORDER BY id");
        let i=Value::Integer;
        assert_eq!(r,vec![vec![i(1),i(110),i(4),i(10),i(40)],vec![i(2),i(100),i(2),i(10),i(50)],
            vec![i(3),i(120),i(2),i(10),i(50)],vec![i(4),i(80),i(2),i(10),i(50)],
            vec![i(5),i(70),i(4),i(10),i(20)]]);
        let r=rows(&mut db,"SELECT COUNT(*) OVER (ORDER BY id ROWS BETWEEN CURRENT ROW AND CURRENT ROW EXCLUDE CURRENT ROW),SUM(x) OVER (ORDER BY id ROWS BETWEEN CURRENT ROW AND CURRENT ROW EXCLUDE CURRENT ROW) FROM r");
        assert!(r.iter().all(|v|v==&vec![i(0),Value::Null]));
    }
    #[test]
    fn extrema_tree_matches_direct_interval_scan(){
        let values=[Value::Integer(3),Value::Null,Value::Integer(-4),Value::Integer(8),Value::Integer(8),Value::Integer(0)];
        let at=|k:usize|values[k].clone();
        for min in [false,true]{
            let tree=ExtremaTree::new(1,6,&at,min);
            for a in 1..=6{for b in a..=6{
                let actual=tree.query(a,b,&at).map(at);
                let mut expected=None;
                for k in a..b{if at(k)!=Value::Null{expected=pick_extreme(expected,Some(k),&at,min);}}
                assert_eq!(actual,expected.map(at));
            }}
        }
    }
    #[test]
    fn qualify_alias_filter_before_order_and_limit(){
        let mut db=Database::default();
        db.execute("CREATE TABLE r(id INTEGER,g INTEGER,x BIGINT)").unwrap();
        db.execute("INSERT INTO r VALUES (1,1,10),(2,1,20),(3,1,30),(4,2,40),(5,2,50)").unwrap();
        let before=db.catalog.len();let i=Value::Integer;
        let r=rows(&mut db,"SELECT id,ROW_NUMBER() OVER (PARTITION BY g ORDER BY x DESC) AS rn FROM r WHERE id<>3 QUALIFY rn=1 ORDER BY x DESC LIMIT 1");
        assert_eq!(r,vec![vec![i(5),i(1)]]);
        let r=rows(&mut db,"SELECT id,RANK() OVER (PARTITION BY g ORDER BY x DESC) AS rk FROM r QUALIFY rk<=2 AND id>1 ORDER BY id");
        assert_eq!(r,vec![vec![i(2),i(2)],vec![i(3),i(1)],vec![i(4),i(2)],vec![i(5),i(1)]]);
        assert!(db.execute("SELECT ROW_NUMBER() OVER () AS rn FROM r QUALIFY missing=1").is_err());
        assert_eq!(db.catalog.len(),before);
        db.execute("CREATE TABLE top_r AS SELECT id,ROW_NUMBER() OVER (PARTITION BY g ORDER BY x DESC) AS rn FROM r QUALIFY rn=1").unwrap();
        assert_eq!(db.column_types("top_r"),Some(&[LogicalType::Integer,LogicalType::BigInt][..]));
        assert_eq!(rows(&mut db,"SELECT id FROM top_r ORDER BY id"),vec![vec![i(3)],vec![i(5)]]);
    }
}


#[cfg(test)]
mod statistical_window_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};rows
    }
    fn near(v:&Value,want:f64){
        let got=v.as_float().unwrap();
        assert!((got-want).abs()<=1e-12*want.abs().max(1.0),"{got} vs {want}");
    }
    #[test]
    fn exact_two_limb_prefix_cancellation(){
        let x=WideSum::from_i128(i128::MAX);
        let y=WideSum::from_i128(i128::MIN);
        assert_eq!(x.add(x).i128(),None);
        assert_eq!(y.add(y).i128(),None);
        assert_eq!(x.add(x).sub(x).i128(),Some(i128::MAX));
        assert_eq!(y.add(y).sub(y).i128(),Some(i128::MIN));
        assert_eq!(x.add(y).i128(),Some(-1));
        assert_eq!(x.add(x).add(y).add(y).i128(),Some(-2));
        assert_eq!(y.add(y).f64(),-(2f64.powi(128)));
    }
    #[test]
    fn centered_window_tree_retains_integer_spacing(){
        let data=[i64::MAX-4,i64::MAX-3,i64::MAX-2,i64::MAX-1,i64::MAX];
        let tree=SummaryTree::new(0,data.len(),|i|{
            let mut p=PairMoments::default();
            p.add_affine(data[i],0,data[i],0,1,1).unwrap();
            Ok(p)
        },merge_moments).unwrap();
        for a in 0..data.len(){for b in a+1..=data.len(){
            let p=tree.query(a,b,merge_moments).unwrap();
            let n=(b-a) as f64;
            assert!((p.value(Statistic::VarPop).unwrap()-(n*n-1.0)/12.0).abs()<1e-12);
        }}
        let p=tree.intervals(&[(0,2),(3,5),(5,5)],merge_moments).unwrap();
        assert_eq!(p.count,4);
        assert!((p.value(Statistic::VarPop).unwrap()-2.5).abs()<1e-12);
    }
    #[test]
    fn floating_intervals_isolate_nonfinite_values(){
        let values=[Value::float(1e16),Value::float(1.0),Value::float(-1e16),
            Value::float(f64::INFINITY),Value::float(f64::NEG_INFINITY),Value::Null];
        let tree=SummaryTree::new(0,values.len(),|i|FloatSum::from_value(&values[i]),merge_float).unwrap();
        let finite=tree.query(0,3,merge_float).unwrap().value(1);
        assert!((finite-1.0).abs()<1e-12);
        assert_eq!(tree.query(3,4,merge_float).unwrap().value(1),f64::INFINITY);
        assert!(tree.query(3,5,merge_float).unwrap().value(1).is_nan());
        assert_eq!(tree.intervals(&[(1,2),(5,6),(6,6)],merge_float).unwrap().value(1),1.0);
    }
    #[test]
    fn moving_statistics_share_pair_validity(){
        let mut db=Database::default();
        db.execute("CREATE TABLE statw(id INTEGER,x BIGINT,y BIGINT)").unwrap();
        db.execute("INSERT INTO statw VALUES (1,1,3),(2,2,5),(3,3,NULL),(4,4,9)").unwrap();
        let r=rows(&mut db,"SELECT id,VAR_POP(x) OVER (ORDER BY id),STDDEV_SAMP(x) OVER (ORDER BY id),REGR_COUNT(y,x) OVER (ORDER BY id),REGR_SLOPE(y,x) OVER (ORDER BY id),REGR_INTERCEPT(y,x) OVER (ORDER BY id),COVAR_POP(y,x) OVER (ORDER BY id),CORR(y,x) OVER (ORDER BY id) FROM statw ORDER BY id");
        assert_eq!(r[0][2],Value::Null);assert_eq!(r[0][4],Value::Null);
        near(&r[1][1],0.25);near(&r[1][2],0.5f64.sqrt());
        assert_eq!(r[2][3],Value::Integer(2));
        assert_eq!(r[3][3],Value::Integer(3));
        near(&r[3][1],1.25);near(&r[3][4],2.0);near(&r[3][5],1.0);
        near(&r[3][6],28.0/9.0);near(&r[3][7],1.0);
        let r=rows(&mut db,"SELECT REGR_COUNT(y,x) OVER (ORDER BY id ROWS BETWEEN CURRENT ROW AND CURRENT ROW EXCLUDE CURRENT ROW),VAR_POP(x) OVER (ORDER BY id ROWS BETWEEN CURRENT ROW AND CURRENT ROW EXCLUDE CURRENT ROW) FROM statw");
        assert!(r.iter().all(|v|v==&vec![Value::Integer(0),Value::Null]));
        db.execute("CREATE TABLE statout AS SELECT VAR_POP(x) OVER () AS v,REGR_COUNT(y,x) OVER () AS n FROM statw").unwrap();
        assert_eq!(db.column_types("statout"),Some(&[LogicalType::Double,LogicalType::BigInt][..]));
    }
    #[test]
    fn wide_decimal_and_float_sql_frames(){
        let mut db=Database::default();
        db.execute("CREATE TABLE widew(id INTEGER,x DECIMAL(38,0),f DOUBLE)").unwrap();
        let big="99999999999999999999999999999999999999";
        db.execute(&format!("INSERT INTO widew VALUES (1,{big},10000000000000000),(2,{big},1),(3,-{big},-10000000000000000),(4,NULL,NULL)")).unwrap();
        let r=rows(&mut db,"SELECT id,SUM(x) OVER (ORDER BY id ROWS BETWEEN CURRENT ROW AND CURRENT ROW),SUM(f) OVER (ORDER BY id ROWS BETWEEN 2 PRECEDING AND CURRENT ROW),AVG(f) OVER (ORDER BY id ROWS BETWEEN 2 PRECEDING AND CURRENT ROW) FROM widew ORDER BY id");
        let v=big.parse::<i128>().unwrap();
        for (row,want) in r[..3].iter().zip([v,v,-v]){
            assert!(matches!(row[1],Value::Decimal(d) if d.coefficient()==want));
        }
        near(&r[2][2],1.0);near(&r[2][3],1.0/3.0);
        assert_eq!(r[3][1],Value::Null);
        assert!(db.execute("SELECT SUM(x) OVER (ORDER BY id ROWS UNBOUNDED PRECEDING) FROM widew").is_err());
    }
}


#[cfg(test)]
mod named_decimal_window_tests{
    use super::*;
    use FrameBound::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows")};rows
    }
    #[test]
    fn named_windows_match_inline_definitions(){
        let mut db=Database::default();
        db.execute("CREATE TABLE nw(id INTEGER,g INTEGER,x BIGINT)").unwrap();
        db.execute("INSERT INTO nw VALUES (1,1,10),(2,1,20),(3,1,NULL),(4,2,40),(5,2,50)").unwrap();
        let actual=rows(&mut db,"SELECT id,SUM(x) OVER w AS s,COUNT(x) OVER w AS n,RANK() OVER w AS rk,ROW_NUMBER() OVER z AS rn FROM nw WINDOW w AS (PARTITION BY g ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW),z AS (ORDER BY id DESC) ORDER BY id");
        let expected=rows(&mut db,"SELECT id,SUM(x) OVER (PARTITION BY g ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW) AS s,COUNT(x) OVER (PARTITION BY g ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW) AS n,RANK() OVER (PARTITION BY g ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW) AS rk,ROW_NUMBER() OVER (ORDER BY id DESC) AS rn FROM nw ORDER BY id");
        assert_eq!(actual,expected);
        assert_eq!(actual[2],vec![Value::Integer(3),Value::Integer(20),Value::Integer(1),Value::Integer(3),Value::Integer(3)]);
        let r=rows(&mut db,"SELECT id,ROW_NUMBER() OVER w AS rn FROM nw WINDOW w AS (PARTITION BY g ORDER BY x DESC) QUALIFY rn=1 ORDER BY id");
        assert_eq!(r,vec![vec![Value::Integer(2),Value::Integer(1)],vec![Value::Integer(5),Value::Integer(1)]]);
        db.execute("CREATE TABLE nwout AS SELECT id,SUM(x) OVER w AS total FROM nw WINDOW w AS (PARTITION BY g)").unwrap();
        assert_eq!(db.column_types("nwout"),Some(&[LogicalType::Integer,LogicalType::HugeInt][..]));
        assert!(db.execute("SELECT SUM(x) OVER w FROM nw").is_err());
        assert!(db.execute("SELECT SUM(x) OVER (w) FROM nw WINDOW w AS (ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW)").is_err());
        assert!(db.execute("SELECT SUM(x) OVER w FROM nw WINDOW w AS (),w AS ()").is_err());
        assert!(db.execute("SELECT LAG(x) OVER w FROM nw WINDOW w AS (ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW)").is_err());
    }
    #[test]
    fn exact_decimal_range_on_sub_lattice_boundaries(){
        // DECIMAL scale 2, offset scale 3. Compare with independently
        // evaluated integer inequalities at the finer scale.
        let values=vec![-500,-125,-100,-100,0,124,125,900];
        let edges=[0,1,2,4,5,6,7,8];
        let peers=[0,1,2,2,3,4,5,6];
        let r=RangeCoordinates{start:0,values:values.clone(),scale:2};
        for k in 0..values.len(){
            for offset in [0u128,1,5,10,11,249,250,251,1250,1251,10000]{
                for preceding in [true,false]{
                    let bound=if preceding{DecimalPreceding(offset,3)}else{DecimalFollowing(offset,3)};
                    let target=values[k]*10+if preceding{-(offset as i128)}else{offset as i128};
                    let lower=values.iter().filter(|&&v|v*10<target).count();
                    let upper=values.iter().filter(|&&v|v*10<=target).count();
                    assert_eq!(r.boundary(k,peers[k],&edges,bound,false),lower);
                    assert_eq!(r.boundary(k,peers[k],&edges,bound,true),upper);
                }
            }
        }
        let edge=10i128.pow(38)-1;
        let wide=RangeCoordinates{start:0,values:vec![-edge,0,edge],scale:38};
        assert_eq!(wide.boundary(0,0,&[0,1,2,3],Following(4),true),3);
        assert_eq!(wide.boundary(2,2,&[0,1,2,3],Preceding(4),false),0);
    }
    #[test]
    fn decimal_range_sql_and_named_frames(){
        let mut db=Database::default();
        db.execute("CREATE TABLE dr(id INTEGER,k DECIMAL(12,2),x BIGINT)").unwrap();
        db.execute("INSERT INTO dr VALUES (1,0.10,10),(2,0.20,20),(3,0.21,30),(4,0.40,40),(5,NULL,50)").unwrap();
        let r=rows(&mut db,"SELECT id,SUM(x) OVER w AS s,COUNT(*) OVER w AS n FROM dr WINDOW w AS (ORDER BY k RANGE BETWEEN 0.105 PRECEDING AND CURRENT ROW) ORDER BY id");
        let i=Value::Integer;
        assert_eq!(r,vec![vec![i(1),i(10),i(1)],vec![i(2),i(30),i(2)],vec![i(3),i(50),i(2)],
            vec![i(4),i(40),i(1)],vec![i(5),i(50),i(1)]]);
        let r=rows(&mut db,"SELECT id,COUNT(*) OVER (ORDER BY k DESC RANGE BETWEEN 0.105 PRECEDING AND CURRENT ROW) FROM dr ORDER BY id");
        assert_eq!(r,vec![vec![i(1),i(2)],vec![i(2),i(2)],vec![i(3),i(1)],vec![i(4),i(1)],vec![i(5),i(1)]]);
        assert!(db.execute("SELECT SUM(x) OVER (ORDER BY k RANGE BETWEEN 0.1 FOLLOWING AND 0.09 FOLLOWING) FROM dr").is_err());
        assert!(db.execute("SELECT SUM(x) OVER (ORDER BY k ROWS BETWEEN 0.1 PRECEDING AND CURRENT ROW) FROM dr").is_err());
    }
}


#[cfg(test)]
mod window_rank_tests{
    use super::*;
    #[test]
    fn wavelet_rank_matches_disjoint_reference(){
        let values=[Value::Integer(8),Value::Null,Value::Integer(2),Value::Integer(2),Value::Integer(-1),Value::Integer(9)];
        let r=WindowRanks::new(0,values.len(),&|k|&values[k]).unwrap();
        for a in 0..=6{for b in a..=6{for c in b..=6{for d in c..=6{
            let spans=[(a,b),(c,d),(6,6)];
            let mut expected=spans.iter().flat_map(|&(l,r)|values[l..r].iter())
                .filter(|v|**v!=Value::Null).collect::<Vec<_>>();
            expected.sort_by(|a,b|compare_values(a,b,false,false));
            for (i,v) in expected.iter().enumerate(){assert_eq!(r.select(&spans,i).unwrap(),*v);}
        }}}}
    }
    #[test]
    fn moving_median_and_quantile_sql(){
        let mut db=Database::default();
        db.execute("CREATE TABLE qw(id INTEGER,x BIGINT)").unwrap();
        db.execute("INSERT INTO qw VALUES (1,10),(2,30),(3,NULL),(4,20),(5,40)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,MEDIAN(x) OVER w,QUANTILE_CONT(x,0.25) OVER w,QUANTILE_DISC(x,0.5) OVER w,QUANTILE_DISC(x,-0.5) OVER w FROM qw WINDOW w AS (ORDER BY id ROWS BETWEEN 2 PRECEDING AND CURRENT ROW) ORDER BY id").unwrap()else{panic!("rows");};
        let i=Value::Integer;let f=Value::float;
        assert_eq!(rows,vec![vec![i(1),f(10.0),f(10.0),i(10),i(10)],vec![i(2),f(20.0),f(15.0),i(10),i(30)],
            vec![i(3),f(20.0),f(15.0),i(10),i(30)],vec![i(4),f(25.0),f(22.5),i(20),i(30)],vec![i(5),f(30.0),f(25.0),i(20),i(40)]]);
        assert!(db.execute("SELECT QUANTILE_DISC(x,1.1) OVER () FROM qw").is_err());
    }
}


#[cfg(test)]
mod temporal_range_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn date_month_end_and_null_peers(){
        let mut db=Database::default();
        db.execute("CREATE TABLE tr(id INTEGER,d DATE,x BIGINT)").unwrap();
        db.execute("INSERT INTO tr VALUES (1,'2024-01-30',10),(2,'2024-02-29',20),(3,'2024-03-30',30),(4,'2024-03-31',40),(5,NULL,50)").unwrap();
        let i=Value::Integer;
        let r=rows(&mut db,"SELECT id,SUM(x) OVER w,COUNT(*) OVER w FROM tr WINDOW w AS (ORDER BY d RANGE BETWEEN INTERVAL 1 MONTH PRECEDING AND CURRENT ROW) ORDER BY id");
        assert_eq!(r,vec![vec![i(1),i(10),i(1)],vec![i(2),i(30),i(2)],vec![i(3),i(50),i(2)],vec![i(4),i(90),i(3)],vec![i(5),i(50),i(1)]]);
        let r=rows(&mut db,"SELECT id,COUNT(*) OVER (ORDER BY d DESC RANGE BETWEEN INTERVAL '1 month' PRECEDING AND CURRENT ROW) FROM tr ORDER BY id");
        assert_eq!(r,vec![vec![i(1),i(2)],vec![i(2),i(1)],vec![i(3),i(2)],vec![i(4),i(1)],vec![i(5),i(1)]]);
        assert!(db.execute("SELECT COUNT(*) OVER (ORDER BY d RANGE INTERVAL '-1 day' PRECEDING) FROM tr").is_err());
        assert!(db.execute("SELECT COUNT(*) OVER (ORDER BY id RANGE INTERVAL 1 DAY PRECEDING) FROM tr").is_err());
    }
    #[test]
    fn timestamp_subday_range_with_exclusion(){
        let mut db=Database::default();
        db.execute("CREATE TABLE tr(id INTEGER,t TIMESTAMP,x BIGINT)").unwrap();
        db.execute("INSERT INTO tr VALUES (1,'2024-02-29 23:00:00',10),(2,'2024-03-01 00:00:00',20),(3,'2024-03-01 00:30:00',30)").unwrap();
        let i=Value::Integer;
        let r=rows(&mut db,"SELECT id,SUM(x) OVER (ORDER BY t RANGE BETWEEN INTERVAL '1 hour' PRECEDING AND INTERVAL '1' HOUR FOLLOWING EXCLUDE CURRENT ROW) FROM tr ORDER BY id");
        assert_eq!(r,vec![vec![i(1),i(20)],vec![i(2),i(40)],vec![i(3),i(20)]]);
    }
}


#[cfg(test)]
mod filtered_distinct_window_tests{
    use super::*;
    #[test]
    fn filter_and_distinct_over_named_frames(){
        let mut db=Database::default();
        db.execute("CREATE TABLE fw(id INTEGER,x BIGINT,ok BOOLEAN)").unwrap();
        db.execute("INSERT INTO fw VALUES (1,10,true),(2,10,true),(3,20,false),(4,30,NULL),(5,20,true)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,COUNT(DISTINCT x) FILTER (WHERE ok) OVER w,SUM(DISTINCT x) OVER w,COUNT(*) FILTER (WHERE x>10) OVER w,MODE(x) OVER w FROM fw WINDOW w AS (ORDER BY id ROWS UNBOUNDED PRECEDING) ORDER BY id").unwrap()else{panic!("rows");};
        let i=Value::Integer;
        assert_eq!(rows,vec![vec![i(1),i(1),i(10),i(0),i(10)],vec![i(2),i(1),i(10),i(0),i(10)],
            vec![i(3),i(1),i(30),i(1),i(10)],vec![i(4),i(1),i(60),i(2),i(10)],
            vec![i(5),i(2),i(60),i(3),i(10)]]);
    }
    #[test]
    fn filtered_empty_frames_and_exclusion(){
        let mut db=Database::default();
        db.execute("CREATE TABLE fw(id INTEGER,x BIGINT)").unwrap();
        db.execute("INSERT INTO fw VALUES (1,10),(2,10),(3,20)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT SUM(x) FILTER (WHERE x>100) OVER (),COUNT(DISTINCT x) OVER (ORDER BY id ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING EXCLUDE CURRENT ROW) FROM fw ORDER BY id").unwrap()else{panic!("rows");};
        assert_eq!(rows,vec![vec![Value::Null,Value::Integer(2)],vec![Value::Null,Value::Integer(2)],vec![Value::Null,Value::Integer(1)]]);
    }
}


#[cfg(test)]
mod relative_argument_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn current_row_offsets_defaults_and_null_targets(){
        let mut db=Database::default();
        db.execute("CREATE TABLE rw(id BIGINT,g BIGINT,x BIGINT,step BIGINT,fallback BIGINT)").unwrap();
        db.execute("INSERT INTO rw VALUES (1,1,10,1,101),(2,1,NULL,1,102),(3,1,30,-1,103),(4,1,40,0,104),(5,2,50,1,105)").unwrap();
        let r=rows(&mut db,"SELECT id,LAG(x,step,fallback) OVER w,LEAD(x,step,fallback) OVER w,LAG(x,1,fallback IGNORE NULLS) OVER w,LEAD(x,1,fallback IGNORE NULLS) OVER w FROM rw WINDOW w AS (PARTITION BY g ORDER BY id) ORDER BY id");
        let i=Value::Integer;let z=Value::Null;
        assert_eq!(r,vec![vec![i(1),i(101),z.clone(),i(101),i(30)],vec![i(2),i(10),i(30),i(10),i(30)],
            vec![i(3),i(40),z,i(10),i(40)],vec![i(4),i(40),i(40),i(30),i(104)],
            vec![i(5),i(105),i(105),i(105),i(105)]]);
        db.execute("CREATE TABLE rwout AS SELECT LAG(x,1,-1) OVER (ORDER BY id) AS prev FROM rw").unwrap();
        assert_eq!(db.column_types("rwout"),Some(&[LogicalType::BigInt][..]));
    }
    #[test]
    fn text_default_and_null_offset(){
        let mut db=Database::default();
        db.execute("CREATE TABLE rw(id BIGINT,x VARCHAR,step BIGINT)").unwrap();
        db.execute("INSERT INTO rw VALUES (1,'a',1),(2,NULL,NULL),(3,'c',1)").unwrap();
        let r=rows(&mut db,"SELECT LAG(x,step,'missing') OVER (ORDER BY id),LEAD(x,1,'end') OVER (ORDER BY id) FROM rw ORDER BY id");
        let t=|s:&str|Value::Text(s.into());
        assert_eq!(r,vec![vec![t("missing"),Value::Null],vec![Value::Null,t("c")],vec![Value::Null,t("end")]]);
    }
}


#[cfg(test)]
mod inherited_window_tests{
    use super::*;
    fn rows(db:&mut Database,sql:&str)->Vec<Vec<Value>>{
        let ResultSet::Rows{rows,..}=db.execute(sql).unwrap()else{panic!("rows");};rows
    }
    #[test]
    fn inherited_window_chain_matches_inline_and_direct_reference(){
        let mut db=Database::default();
        db.execute("CREATE TABLE iw(id BIGINT,g BIGINT,x BIGINT)").unwrap();
        db.execute("INSERT INTO iw VALUES (1,1,10),(2,1,20),(3,1,30),(4,2,40),(5,2,50)").unwrap();
        let actual=rows(&mut db,"SELECT id,COUNT(*) OVER (p ORDER BY id),SUM(x) OVER (o ROWS BETWEEN 1 PRECEDING AND CURRENT ROW),SUM(x) OVER f FROM iw WINDOW p AS (PARTITION BY g),o AS (p ORDER BY id),f AS (o ROWS BETWEEN CURRENT ROW AND UNBOUNDED FOLLOWING) ORDER BY id");
        let expected=rows(&mut db,"SELECT id,COUNT(*) OVER (PARTITION BY g ORDER BY id),SUM(x) OVER (PARTITION BY g ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW),SUM(x) OVER (PARTITION BY g ORDER BY id ROWS BETWEEN CURRENT ROW AND UNBOUNDED FOLLOWING) FROM iw ORDER BY id");
        assert_eq!(actual,expected);
        let i=Value::Integer;
        assert_eq!(actual,vec![vec![i(1),i(1),i(10),i(60)],vec![i(2),i(2),i(30),i(50)],vec![i(3),i(3),i(50),i(30)],vec![i(4),i(1),i(40),i(90)],vec![i(5),i(2),i(90),i(50)]]);
    }
    #[test]
    fn inherited_frames_validate_resolved_order_and_reject_overrides(){
        let mut db=Database::default();
        db.execute("CREATE TABLE iw(id BIGINT,g BIGINT,x BIGINT)").unwrap();
        db.execute("INSERT INTO iw VALUES (1,1,10),(2,1,20),(3,2,30)").unwrap();
        let i=Value::Integer;
        let r=rows(&mut db,"SELECT id,COUNT(*) OVER (o RANGE BETWEEN 1 PRECEDING AND CURRENT ROW),COUNT(*) OVER (o GROUPS BETWEEN CURRENT ROW AND UNBOUNDED FOLLOWING),COUNT(*) OVER (o) FROM iw WINDOW o AS (ORDER BY id) ORDER BY id");
        assert_eq!(r,vec![vec![i(1),i(1),i(3),i(1)],vec![i(2),i(2),i(2),i(2)],vec![i(3),i(2),i(1),i(3)]]);
        for sql in [
            "SELECT COUNT(*) OVER (w ORDER BY x) FROM iw WINDOW w AS (ORDER BY id)",
            "SELECT COUNT(*) OVER (w PARTITION BY x) FROM iw WINDOW w AS (PARTITION BY g)",
            "SELECT COUNT(*) OVER (w) FROM iw WINDOW w AS (ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW)",
            "SELECT COUNT(*) OVER w FROM iw WINDOW w AS (w)",
            "SELECT COUNT(*) OVER w FROM iw WINDOW w AS (later),later AS (ORDER BY id)",
            "SELECT COUNT(*) OVER (w RANGE BETWEEN 1 PRECEDING AND CURRENT ROW) FROM iw WINDOW w AS (PARTITION BY g)",
            "SELECT COUNT(*) OVER (w GROUPS BETWEEN CURRENT ROW AND CURRENT ROW) FROM iw WINDOW w AS ()",
        ]{assert!(db.execute(sql).is_err(),"{sql}");}
    }
}


#[cfg(test)]
mod extended_statistical_window_tests{
    use super::*;
    fn near(v:&Value,expected:f64){
        let got=v.as_float().expect("DOUBLE result");
        assert!((got-expected).abs()<=1e-12*expected.abs().max(1.0),"{got} != {expected}");
    }
    #[test]
    fn exact_decimal_and_unsigned_coordinate_spacing(){
        let ty=crate::numeric::DecimalType::new(38,2).unwrap();
        let base=10i128.pow(36);
        let decimal=|i|Value::Decimal(crate::numeric::Decimal::from_scaled(ty,base+i).unwrap());
        let mut m=NumericPairMoments::default();
        for i in 0..3{
            let x=Value::Unsigned(u128::MAX-2+i as u128);
            let y=decimal(i);
            m=NumericPairMoments::merge(m,NumericPairMoments::leaf(&x,&y).unwrap()).unwrap();
        }
        near(&m.value(Statistic::VarPop).unwrap(),2.0/30000.0);
        near(&m.value(Statistic::Slope).unwrap(),0.01);
        near(&m.value(Statistic::Corr).unwrap(),1.0);
        assert_eq!(m.value(Statistic::Count).unwrap(),Value::Integer(3));
    }
    #[test]
    fn numeric_statistics_sql_mixed_types_and_filter(){
        let mut db=Database::default();
        db.execute("CREATE TABLE sw(id BIGINT,x DOUBLE,y DECIMAL(20,2),z FLOAT,ok BOOLEAN)").unwrap();
        db.execute("INSERT INTO sw VALUES (1,1.0,2.00,1.0,true),(2,2.0,4.00,2.0,true),(3,NULL,6.00,3.0,true),(4,4.0,8.00,4.0,false)").unwrap();
        let ResultSet::Rows{rows,..}=db.execute("SELECT id,VAR_POP(z) OVER w,REGR_SLOPE(y,x) OVER w,REGR_COUNT(y,x) FILTER (WHERE ok) OVER w,COVAR_POP(y,x) OVER w FROM sw WINDOW w AS (ORDER BY id ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW) ORDER BY id").unwrap()else{panic!("rows");};
        near(&rows[3][1],1.25);
        near(&rows[3][2],2.0);
        assert_eq!(rows[3][3],Value::Integer(2));
        near(&rows[3][4],28.0/9.0);
        db.execute("CREATE TABLE swout AS SELECT VAR_POP(y) OVER () AS v,REGR_COUNT(y,x) OVER () AS n FROM sw").unwrap();
        assert_eq!(db.column_types("swout"),Some(&[LogicalType::Double,LogicalType::BigInt][..]));
    }
    #[test]
    fn invalid_numeric_observations_do_not_poison_disjoint_frames(){
        let data=[Value::float(1.0),Value::float(f64::INFINITY),Value::float(3.0)];
        let tree=SummaryTree::new(0,3,|i|NumericPairMoments::leaf(&data[i],&data[i]),NumericPairMoments::merge).unwrap();
        let m=tree.intervals(&[(0,1),(2,3),(3,3)],NumericPairMoments::merge).unwrap();
        near(&m.value(Statistic::VarPop).unwrap(),1.0);
        let bad=tree.query(0,3,NumericPairMoments::merge).unwrap();
        assert!(bad.value(Statistic::VarPop).is_err());
        assert_eq!(bad.value(Statistic::Count).unwrap(),Value::Integer(3));
    }
}
