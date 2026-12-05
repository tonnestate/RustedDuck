//! Reuse bounded external sorted runs as an exact hash partitioner.
//! Hash equality is only a partitioning hint: every membership decision
//! still uses native SetRowKey equality. An ordinal preserves source
//! order within a bucket and when assembling the output.
use super::*;
use crate::database::SortKey;
use sql::{SetKind,SetOp};
use spill::{SpillBuilder,SortResult,SpillMerge};
use std::collections::hash_map::RandomState as HashRandomState;
use std::hash::{BuildHasher,Hash,Hasher};

fn schema_with_tags(names:&[String],types:&[T],tags:&[(&str,T)])->Result<(SchemaRef,Vec<T>),DatabaseError>{
    let mut names=names.to_vec();let mut types=types.to_vec();
    for &(name,ty) in tags{names.push(name.into());types.push(ty);}
    let schema=arrow_schema(&names,&types,&vec![true;types.len()]).map_err(arrow_error)?;
    Ok((schema,types))
}
pub(super) enum Cursor{Memory(std::vec::IntoIter<Vec<Value>>),Disk(SpillMerge)}
impl Cursor{
    pub(super) fn new(result:SortResult)->Self{
        match result{SortResult::Memory(r)=>Self::Memory(r.into_iter()),SortResult::Disk(r)=>Self::Disk(r)}
    }
    pub(super) fn next(&mut self)->Result<Option<Vec<Value>>,DatabaseError>{
        match self{Self::Memory(r)=>Ok(r.next()),Self::Disk(r)=>r.pop()}
    }
}
pub(super) struct Tagged{pub hash:i64,pub side:u8,pub ordinal:i64,pub row:Vec<Value>}
pub(super) struct HashRows{
    sorter:SpillBuilder,hasher:HashRandomState,width:usize,ordinal:i64,
}
impl HashRows{
    pub(super) fn new(names:&[String],types:&[T],limits:Limits)->Result<Self,DatabaseError>{
        Self::with_hasher(names,types,limits,HashRandomState::new())
    }
    pub(super) fn with_hasher(names:&[String],types:&[T],limits:Limits,hasher:HashRandomState)->Result<Self,DatabaseError>{
        let width=types.len();
        let (schema,types)=schema_with_tags(names,types,&[("__rd_hash",T::BigInt),("__rd_side",T::TinyInt),("__rd_ordinal",T::BigInt)])?;
        Ok(Self{sorter:SpillBuilder::new(schema,types,vec![(width,false,false),(width+1,false,false),(width+2,false,false)],limits.max_factor_rows.min(65_536)),
            hasher,width,ordinal:0})
    }
    pub(super) fn push(&mut self,row:Vec<Value>,key_width:usize,side:u8)->Result<(),DatabaseError>{
        if key_width>row.len(){return Err(error("hash spill key width mismatch"));}
        let key=row[..key_width].to_vec();
        self.push_key(row,key,side,false)
    }
    // A join partitions different schemas using a shared randomized
    // hasher and explicitly bound, normalized key values. NULL keys
    // cannot satisfy ordinary ON equality; spread their occurrences
    // independently to avoid a single giant NULL-only bucket.
    pub(super) fn push_key(&mut self,mut row:Vec<Value>,key:Vec<Value>,side:u8,spread_nulls:bool)->Result<(),DatabaseError>{
        if row.len()!=self.width||side>1{return Err(error("hash spill row shape mismatch"));}
        let mut hasher=self.hasher.build_hasher();
        if spread_nulls&&key.iter().any(|v|*v==Value::Null){
            ("rd_join_null",side,self.ordinal).hash(&mut hasher);
        }else{SetRowKey(key).hash(&mut hasher);}
        let hash=hasher.finish() as i64;
        row.push(Value::Integer(i128::from(hash)));row.push(Value::Integer(i128::from(side)));
        row.push(Value::Integer(i128::from(self.ordinal)));
        self.ordinal=self.ordinal.checked_add(1).ok_or_else(||error("hash spill ordinal overflow"))?;
        self.sorter.push(row)
    }
    pub(super) fn finish(self)->Result<TaggedCursor,DatabaseError>{
        Ok(TaggedCursor{cursor:Cursor::new(self.sorter.finish()?),width:self.width})
    }
}
pub(super) struct TaggedCursor{cursor:Cursor,width:usize}
impl TaggedCursor{
    pub(super) fn next(&mut self)->Result<Option<Tagged>,DatabaseError>{
        let Some(mut row)=self.cursor.next()?else{return Ok(None);};
        if row.len()!=self.width+3{return Err(error("hash spill tagged width mismatch"));}
        let mut take=||match row.pop(){Some(Value::Integer(n))=>i64::try_from(n).map_err(|_|error("hash spill tag overflow")),_=>Err(error("hash spill missing tag"))};
        let ordinal=take()?;let side=u8::try_from(take()?).map_err(|_|error("hash spill invalid side"))?;let hash=take()?;
        if side>1{return Err(error("hash spill invalid side"));}
        Ok(Some(Tagged{hash,side,ordinal,row}))
    }
}
pub(super) struct OrderedRows{sorter:SpillBuilder,width:usize}
impl OrderedRows{
    pub(super) fn new(names:&[String],types:&[T],mut order:Vec<SortKey>,limits:Limits)->Result<Self,DatabaseError>{
        let width=types.len();
        let (schema,types)=schema_with_tags(names,types,&[("__rd_ordinal",T::BigInt)])?;
        order.push((width,false,false));
        Ok(Self{sorter:SpillBuilder::new(schema,types,order,limits.max_factor_rows.min(65_536)),width})
    }
    pub(super) fn push(&mut self,mut row:Vec<Value>,ordinal:i64)->Result<(),DatabaseError>{
        if row.len()!=self.width{return Err(error("hash spill output width mismatch"));}
        row.push(Value::Integer(i128::from(ordinal)));self.sorter.push(row)
    }
    pub(super) fn finish(self)->Result<SortResult,DatabaseError>{self.sorter.finish()}
}
pub(super) struct OutputCursor{cursor:Cursor,width:usize,pending:Option<Vec<Value>>}
impl OutputCursor{
    pub(super) fn new(result:SortResult,width:usize)->Self{Self{cursor:Cursor::new(result),width,pending:None}}
    pub(super) fn next_batch(&mut self)->Result<Option<Vec<Vec<Value>>>,DatabaseError>{
        let mut rows=Vec::new();let mut bytes=0usize;
        while rows.len()<crate::query::BLOCK_ROWS{
            let next=if let Some(row)=self.pending.take(){Some(row)}else{self.cursor.next()?};
            let Some(mut row)=next else{break;};
            let size=row.iter().map(row_charge).fold(64usize,usize::saturating_add);
            if !rows.is_empty()&&bytes.saturating_add(size)>8*1024*1024{self.pending=Some(row);break;}
            if row.len()!=self.width+1{return Err(error("hash spill output tag mismatch"));}
            row.pop();bytes=bytes.saturating_add(size);rows.push(row);
        }
        Ok((!rows.is_empty()).then_some(rows))
    }
}
// Only one equal-hash bucket is resident at a time. A malicious or
// accidental collision is handled by exact key comparison, not merged.
struct KeyState{count:usize,emitted:bool}
pub(super) struct SetBucket{hash:Option<i64>,keys:HashMap<SetRowKey,KeyState>,bytes:usize,limits:Limits}
impl SetBucket{
    pub(super) fn new(limits:Limits)->Self{Self{hash:None,keys:HashMap::new(),bytes:0,limits}}
    fn ensure(&mut self,key:SetRowKey)->Result<&mut KeyState,DatabaseError>{
        if !self.keys.contains_key(&key){
            self.bytes=self.bytes.saturating_add(key.0.iter().map(row_charge).fold(128usize,usize::saturating_add));
            if self.keys.len()>=self.limits.max_groups||self.bytes>MAX_BATCH_BYTES/2{return Err(error("hash spill collision bucket limit"));}
            self.keys.insert(SetRowKey(key.0.clone()),KeyState{count:0,emitted:false});
        }
        Ok(self.keys.get_mut(&key).expect("bound spill key"))
    }
    pub(super) fn keep(&mut self,op:SetOp,row:&Tagged)->Result<bool,DatabaseError>{
        if self.hash!=Some(row.hash){self.keys.clear();self.bytes=0;self.hash=Some(row.hash);}
        let key=SetRowKey(row.row.clone());
        if op.kind==SetKind::Union{
            if op.all{return Ok(true);}
            let state=self.ensure(key)?;
            let keep=!state.emitted;state.emitted=true;return Ok(keep);
        }
        // Side zero is the entire right bag for this hash; side one
        // is the left bag in original order.
        if row.side==0{
            let state=self.ensure(key)?;
            state.count=if op.all{state.count.checked_add(1).ok_or_else(||error("set multiplicity overflow"))?}else{1};
            return Ok(false);
        }
        if op.all{
            let present=self.keys.get_mut(&key).is_some_and(|s|{if s.count==0{false}else{s.count-=1;true}});
            return Ok(present==(op.kind==SetKind::Intersect));
        }
        let present=self.keys.get(&key).is_some_and(|s|s.count!=0);
        if present!=(op.kind==SetKind::Intersect){return Ok(false);}
        let state=self.ensure(key)?;
        let keep=!state.emitted;state.emitted=true;Ok(keep)
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_collision_buckets_keep_distinct_keys_and_bag_counts(){
        let mut state=SetBucket::new(Limits::default());
        let op=SetOp{kind:SetKind::Except,all:true,by_name:false};
        let tagged=|side,row|Tagged{hash:42,side,ordinal:0,row:vec![Value::Integer(row)]};
        assert!(!state.keep(op,&tagged(0,1)).unwrap());
        assert!(!state.keep(op,&tagged(1,1)).unwrap());
        assert!(state.keep(op,&tagged(1,1)).unwrap());
        assert!(state.keep(op,&tagged(1,2)).unwrap());
        let op=SetOp{kind:SetKind::Union,all:false,by_name:false};
        let mut state=SetBucket::new(Limits::default());
        assert!(state.keep(op,&tagged(0,1)).unwrap());
        assert!(state.keep(op,&tagged(0,2)).unwrap());
        assert!(!state.keep(op,&tagged(1,1)).unwrap());
    }
    #[test]
    fn hash_spill_partitions_preserve_exact_keys_and_input_ordinals(){
        let limits=Limits{max_factor_rows:2,..Limits::default()};
        let mut input=HashRows::new(&["x".into()],&[T::BigInt],limits).unwrap();
        for n in [2,1,2,3,1,4]{input.push(vec![Value::Integer(n)],1,0).unwrap();}
        let mut input=input.finish().unwrap();
        let mut state=SetBucket::new(limits);
        let op=SetOp{kind:SetKind::Union,all:false,by_name:false};
        let mut output=OrderedRows::new(&["x".into()],&[T::BigInt],vec![],limits).unwrap();
        while let Some(row)=input.next().unwrap(){if state.keep(op,&row).unwrap(){output.push(row.row,row.ordinal).unwrap();}}
        let mut out=OutputCursor::new(output.finish().unwrap(),1);
        let mut rows=Vec::new();while let Some(batch)=out.next_batch().unwrap(){rows.extend(batch);}
        assert_eq!(rows,vec![2,1,3,4].into_iter().map(|n|vec![Value::Integer(n)]).collect::<Vec<_>>());
    }
}
