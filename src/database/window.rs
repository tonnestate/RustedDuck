//! Window projections over the existing typed SELECT path.
//! A shared permutation per identical window definition is sufficient;
//! no Cartesian expansion of the input or separate database is needed.
use super::*;
use crate::sql::{Scalar,WindowKind,WindowSpec,WindowFrame,FrameUnit,FrameBound,FrameExclude};
use std::collections::VecDeque;
use crate::blob::Function;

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
struct Call{output:usize,kind:WindowKind,value:Option<usize>,frame:Option<WindowFrame>,ignore_nulls:bool,ty:LogicalType,exclude:FrameExclude}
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
        let mut groups=Groups::new();let mut function_count=0usize;
        for (item,output_alias) in s.items.iter().zip(&s.aliases){
            if let Some((spec,args))=window(item){
                function_count+=1;
                if function_count>MAX_WINDOW_FUNCTIONS{return Err(error("window function limit"));}
                let mut slots=Vec::new();
                for arg in args{
                    let Scalar::Column(n)=arg else{return Err(error("window input requires named column"));};
                    slots.push(input_column(n,&names,&alias,&mut columns)?);
                }
                let payload=usize::from(spec.kind.has_value());
                let part=usize::from(spec.partitions);
                let split=payload.checked_add(part).ok_or(QueryError::Overflow)?;
                if split>slots.len()||slots.len()-split>32{return Err(error("invalid window specification"));}
                let value=if payload==1{Some(slots[0].0)}else{None};
                let mut keys=Vec::new();
                for &(slot,c) in &slots[payload..split]{
                    if !key_type(types[c]){return Err(error("unsupported window partition type"));}
                    keys.push((slot,false,true));
                }
                for (i,&(slot,c)) in slots[split..].iter().enumerate(){
                    if !key_type(types[c]){return Err(error("unsupported window order type"));}
                    keys.push((slot,spec.descending&(1u32<<i)!=0,spec.nulls_first&(1u32<<i)!=0));
                }
                if spec.frame.is_some_and(offset_range){
                    if slots.len()-split!=1||!range_key_type(types[slots[split].1]){
                        return Err(error("RANGE offsets currently require a <=64-bit integral ORDER BY column"));
                    }
                }
                let output=projection.len();
                let ty=result_type(spec.kind,if payload==1{Some(types[slots[0].1])}else{None})?;
                groups.entry((part,keys)).or_default().push(Call{output,kind:spec.kind,value,frame:spec.frame,ignore_nulls:spec.ignore_nulls,ty,exclude:spec.exclude});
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
        let per=columns.len().checked_add(projection.len()).and_then(|v|v.checked_add(32)).ok_or(QueryError::Overflow)?;
        let cap=(MAX_WINDOW_CELLS/per).min(self.limits.max_result_rows);
        let mut base=s.clone();
        base.items=columns.iter().map(|&i|Item::Column(Name{qualifier:Some(alias.clone()),column:names[i].clone()})).collect();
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
                                Lag(offset)=>k.checked_sub(offset).filter(|&j|j>=start).map_or(Value::Null,at),
                                Lead(offset)=>k.checked_add(offset).filter(|&j|j<end).map_or(Value::Null,at),
                                _=>return Err(error("invalid unframed window call")),
                            };
                            output[permutation[k]][c.output]=v;
                        }
                    }
                    peer=next;
                }
                evaluate_frames(&source,&permutation,&calls,&boundaries,&peer_index,&keys[part..],&mut output)?;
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

pub(super) fn result_type(kind:WindowKind,input:Option<LogicalType>)->Result<LogicalType,DatabaseError>{
    use WindowKind::*;use LogicalType::*;
    let input_type=||input.ok_or_else(||error("window argument required"));
    match kind{
        Count|CountStar=>Ok(BigInt),
        Sum|Avg=>{
            let ty=input_type()?;
            // Bound exact prefixes: with <=100,000 default rows, any
            // signed/unsigned 64-bit input or <=18-digit decimal fits i128.
            // Checked arithmetic remains in force with custom limits.
            if !(matches!(ty,TinyInt|SmallInt|Integer|BigInt|UTinyInt|USmallInt|UInteger|UBigInt)
                ||matches!(ty,Decimal(d) if d.width()<=18)){
                return Err(error("window SUM/AVG requires <=64-bit integer or DECIMAL width <=18"));
            }
            if kind==Avg{Ok(Double)}else if let Decimal(d)=ty{
                Ok(Decimal(crate::numeric::DecimalType::new(38,d.scale()).map_err(|_|error("invalid window decimal type"))?))
            }else{Ok(HugeInt)}
        }
        Min|Max=>{
            let ty=input_type()?;if !key_type(ty){return Err(error("unsupported window extrema type"));}Ok(ty)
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
    f.unit==FrameUnit::Range&&[f.start,f.end].iter().any(|b|matches!(b,FrameBound::Preceding(_)|FrameBound::Following(_)))
}
fn range_key_type(t:LogicalType)->bool{
    matches!(t,LogicalType::TinyInt|LogicalType::SmallInt|LogicalType::Integer|LogicalType::BigInt|
        LogicalType::UTinyInt|LogicalType::USmallInt|LogicalType::UInteger|LogicalType::UBigInt)
}
// Transform DESC to an ascending exact i128 coordinate. NULL keys
// form a separate contiguous peer group and are never numeric deltas.
struct RangeCoordinates{start:usize,values:Vec<i128>}
impl RangeCoordinates{
    fn new(source:&[Vec<Value>],permutation:&[usize],start:usize,end:usize,key:SortKey)->Result<Self,DatabaseError>{
        let (slot,desc,_)=key;
        let mut first=start;let mut values=Vec::new();
        for k in start..end{
            let v=&source[permutation[k]][slot];
            if *v==Value::Null{if values.is_empty(){first=k+1;}continue;}
            let x=coefficient(v)?;
            values.push(if desc{x.checked_neg().ok_or(QueryError::Overflow)?}else{x});
        }
        Ok(Self{start:first,values})
    }
    fn boundary(&self,k:usize,peer:usize,edges:&[usize],bound:FrameBound,upper:bool)->usize{
        use FrameBound::*;
        match bound{
            UnboundedPreceding=>edges[0],
            UnboundedFollowing=>edges[edges.len()-1],
            Current=>edges[peer+usize::from(upper)],
            Preceding(n)|Following(n)=>{
                let Some(x)=k.checked_sub(self.start).and_then(|i|self.values.get(i)).copied()
                    else{return edges[peer+usize::from(upper)];};
                let target=if matches!(bound,Preceding(_)){x.saturating_sub(n as i128)}else{x.saturating_add(n as i128)};
                self.start+self.values.partition_point(|&v|if upper{v<=target}else{v<target})
            }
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
// Process each payload separately, so only one validity/sum prefix and
// one monotone extrema deque are live at a time. SUM, AVG and COUNT
// with different frames reuse the same prefix; no n-by-frame expansion.
fn evaluate_frames(source:&[Vec<Value>],permutation:&[usize],calls:&[Call],edges:&[usize],
    peer_index:&[usize],order:&[SortKey],output:&mut [Vec<Value>])->Result<(),DatabaseError>{
    use WindowKind::*;
    let start=edges[0];let end=edges[edges.len()-1];let size=end-start;
    let range=if calls.iter().any(|c|c.frame.is_some_and(offset_range)){
        Some(RangeCoordinates::new(source,permutation,start,end,*order.first().ok_or_else(||error("RANGE requires ORDER BY"))?)?)
    }else{None};
    let mut by_value=BTreeMap::<Option<usize>,Vec<&Call>>::new();
    for c in calls{if c.kind.framed()||c.ignore_nulls{by_value.entry(c.value).or_default().push(c);}}
    for (slot,group) in by_value{
        let at=|k:usize|->&Value{&source[permutation[k]][slot.expect("window payload")]};
        let valid=|k:usize|slot.is_none()||*at(k)!=Value::Null;
        let need_sum=group.iter().any(|c|matches!(c.kind,Sum|Avg));
        let scale=if need_sum{(start..end).find_map(|k|match at(k){Value::Decimal(v)=>Some(v.ty().scale()),_=>None}).unwrap_or(0)}else{0};
        let mut count=Vec::with_capacity(size+1);count.push(0usize);
        let mut sum=Vec::new();if need_sum{sum.reserve(size+1);sum.push(0i128);}
        let mut nonnull=Vec::new();
        for k in start..end{
            let is_valid=valid(k);
            count.push(count.last().copied().unwrap()+usize::from(is_valid));
            if is_valid{nonnull.push(k);}
            if need_sum{
                sum.push(sum.last().copied().unwrap().checked_add(coefficient(at(k))?).ok_or(QueryError::Overflow)?);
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
                let peer=peer_index[k-start];
                let (a,b)=if let Some(f)=c.frame.filter(|f|offset_range(*f)){
                    let r=range.as_ref().ok_or_else(||error("missing RANGE coordinates"))?;
                    let a=r.boundary(k,peer,edges,f.start,false);let b=r.boundary(k,peer,edges,f.end,true);
                    (a,b.max(a))
                }else{frame_at(c.frame,k-start,peer,edges)};
                let intervals=included(a,b,k,edges[peer],edges[peer+1],c.exclude);
                let cnt:usize=intervals.iter().map(|&(l,r)|count[r-start]-count[l-start]).sum();
                let v=match c.kind{
                    Count|CountStar=>Value::Integer(cnt as i128),
                    Sum|Avg=>{
                        if cnt==0{Value::Null}else{
                            let delta=intervals.iter().try_fold(0i128,|acc,&(l,r)|{
                                let d=sum[r-start].checked_sub(sum[l-start]).ok_or(QueryError::Overflow)?;
                                acc.checked_add(d).ok_or(QueryError::Overflow)
                            })?;
                            match c.ty{
                                LogicalType::Decimal(d)=>Value::Decimal(crate::numeric::Decimal::from_scaled(d,delta).map_err(|_|QueryError::Overflow)?),
                                LogicalType::Double=>Value::float(delta as f64/(10f64.powi(i32::from(scale))*cnt as f64)),
                                _=>Value::Integer(delta),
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
                    Lag(n)|Lead(n)=>{
                        // IGNORE NULLS uses validity-prefix ranks, not a
                        // linear backward/forward scan for every row.
                        if n==0{at(k).clone()}else{
                            let pos=if matches!(c.kind,Lag(_)){
                                count[k-start].checked_sub(n)
                            }else{
                                count[k-start+1].checked_add(n-1)
                            };
                            pos.and_then(|j|nonnull.get(j)).map_or(Value::Null,|&j|at(j).clone())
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
        let at=|k|values[k].clone();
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
