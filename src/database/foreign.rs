//! Immediate cross-table referential integrity. The required observable
//! is inclusion of non-NULL child tuples in a certified unique parent
//! support; no joined rows or permanent per-row index are constructed.
use super::{error,DatabaseError,Entry,LogicalType};
use crate::sql::{self,Statement,AlterAction,ForeignSpec};
use std::collections::{BTreeMap,BTreeSet};

type Catalog=BTreeMap<String,Entry>;
type Impact=(String,bool,Vec<usize>,Vec<(String,usize)>);
const MAX_PENDING_CELLS:usize=8_388_608;
const MAX_PENDING_KEYS:usize=1_048_576;
const MAX_WORK:usize=64*1024*1024;

fn bind(names:&[String],columns:&[String])->Result<Vec<usize>,DatabaseError>{
    if columns.is_empty()||columns.len()>sql::MAX_KEY_COLUMNS{return Err(error("foreign key column limit"));}
    let mut out=Vec::new();
    for name in columns{
        let i=names.iter().position(|n|n==name).ok_or_else(||error("unknown foreign key column"))?;
        if out.contains(&i){return Err(error("duplicate foreign key column"));}
        out.push(i);
    }
    Ok(out)
}
fn binding(child:&Entry,parent:&Entry,fk:&ForeignSpec)->Result<(Vec<usize>,Vec<usize>),DatabaseError>{
    let left=bind(&child.names,&fk.columns)?;
    let right=bind(&parent.names,&fk.referenced)?;
    if left.len()!=right.len()||left.iter().zip(&right).any(|(&a,&b)|child.types[a]!=parent.types[b]){
        return Err(error("foreign key requires matching logical types"));
    }
    let mut canonical=right.clone();canonical.sort_unstable();
    if !parent.keys.iter().any(|k|{let mut c=k.columns.clone();c.sort_unstable();k.unique&&!k.deferred&&k.index_name.is_none()&&c==canonical}){
        return Err(error("foreign key target is not a primary or unique key"));
    }
    Ok((left,right))
}
pub(super) fn validate_schema(name:&str,entry:&Entry,catalog:&Catalog)->Result<(),DatabaseError>{
    if entry.foreign.len()>sql::MAX_KEYS{return Err(error("foreign key count limit"));}
    for fk in &entry.foreign{
        if fk.parent==name{return Err(error("self-referencing foreign keys not supported"));}
        let parent=catalog.get(&fk.parent).ok_or_else(||error("unknown foreign key parent"))?;
        binding(entry,parent,fk)?;
    }
    Ok(())
}
pub(super) fn impact(catalog:&Catalog,stmt:&Statement)->Result<Option<Impact>,DatabaseError>{
    let (name,append,changed,delete)=match stmt{
        Statement::Insert(name,_,_,action)=>(name,!action.updates(),None,false),
        Statement::Update(name,assignments,_)=>{
            (name,false,Some(assignments.iter().map(|(n,_)|n.as_str()).collect::<BTreeSet<_>>()),false)
        }
        Statement::Delete(name,_) => (name,false,None,true),
        Statement::Drop(name)=>{
            if catalog.values().any(|e|e.foreign.iter().any(|f|&f.parent==name)){
                return Err(error("cannot drop referenced table"));
            }
            return Ok(None);
        }
        Statement::Alter(name,action)=>{
            let Some(entry)=catalog.get(name)else{return Ok(None);};
            let incoming=catalog.values().flat_map(|e|e.foreign.iter()).filter(|f|&f.parent==name).collect::<Vec<_>>();
            match action{
                AlterAction::RenameTable(_) if !incoming.is_empty()||!entry.foreign.is_empty()=>
                    return Err(error("rename of foreign-key-dependent table not supported")),
                AlterAction::RenameColumn(c,_)|AlterAction::Drop(c)|AlterAction::Type(c,_)=>{
                    if entry.foreign.iter().any(|f|f.columns.contains(c))||incoming.iter().any(|f|f.referenced.contains(c)){
                        return Err(error("alter of foreign-key-dependent column not supported"));
                    }
                }
                _=>{}
            }
            return Ok(None);
        }
        _=>return Ok(None),
    };
    let Some(entry)=catalog.get(name)else{return Ok(None);};
    let touches=|columns:&[String]|changed.as_ref().map_or(true,|set|columns.iter().any(|s|set.contains(s.as_str())));
    let outgoing=if delete{Vec::new()}else{entry.foreign.iter().enumerate()
        .filter(|(_,f)|touches(&f.columns)).map(|(i,_)|i).collect()};
    let mut incoming=Vec::new();
    if !append{
        for (child,e) in catalog{
            for (i,f) in e.foreign.iter().enumerate(){
                if &f.parent==name&&touches(&f.referenced){incoming.push((child.clone(),i));}
            }
        }
    }
    if outgoing.is_empty()&&incoming.is_empty(){Ok(None)}else{Ok(Some((name.clone(),append,outgoing,incoming)))}
}
fn charge(work:&mut usize,n:usize)->Result<(),DatabaseError>{
    *work=work.checked_sub(n).ok_or_else(||error("foreign key verification work limit"))?;Ok(())
}
fn check(child:&Entry,parent:&Entry,fk:&ForeignSpec,first:usize,trust:bool,work:&mut usize)->Result<(),DatabaseError>{
    let (left,right)=binding(child,parent,fk)?;
    let mut child_lanes=Vec::new();let mut parent_lanes=Vec::new();let mut text_positions=BTreeSet::new();let mut blob_positions=BTreeSet::new();
    for (&a,&b) in left.iter().zip(&right){
        let x=crate::wide::start(&child.types,a);let y=crate::wide::start(&parent.types,b);
        if child.types[a]==LogicalType::Varchar{text_positions.insert(child_lanes.len());}
        if matches!(child.types[a],LogicalType::Blob|LogicalType::BitString|LogicalType::Map(..)|LogicalType::Nested(_)|LogicalType::BigIntList|LogicalType::BigIntArray(_)|LogicalType::UBigIntList|LogicalType::UBigIntArray(_)|LogicalType::TextList|LogicalType::TextArray(_)|LogicalType::BoolList|LogicalType::BoolArray(_)|LogicalType::FloatList|LogicalType::FloatArray(_)|LogicalType::DoubleList|LogicalType::DoubleArray(_)|LogicalType::DecimalList(_)|LogicalType::DecimalArray(_,_)){blob_positions.insert(child_lanes.len());}
        child_lanes.push(x);parent_lanes.push(y);
        if child.types[a].is_wide(){child_lanes.push(x+1);parent_lanes.push(y+1);}
    }
    // Table-local text IDs are never compared across tables directly.
    // Translate once per encountered distinct code; a missing parent
    // spelling is an actual violation, not a NULL coordinate.
    let mut translation=BTreeMap::<i64,Option<i64>>::new();
    let mut binary_translation=BTreeMap::<i64,Option<i64>>::new();
    let mut pending=BTreeSet::<Vec<i64>>::new();
    let width=child_lanes.len();
    for id in first..child.table.block_count(){
        let block=child.table.block_at(id)?;
        let columns=child_lanes.iter().map(|&i|block.column(i).expect("bound child lane")).collect::<Vec<_>>();
        if columns.iter().any(|c|c.range().is_none()){continue;}
        // A certified all-valid constant tuple contributes exactly
        // one element to the required support, regardless of block size.
        let rows=if columns.iter().all(|c|c.validity_words().is_none()&&c.constant_value().is_some()){
            1
        }else{block.row_count()};
        charge(work,rows.saturating_mul(width))?;
        for row in 0..rows{
            let Some(mut tuple)=columns.iter().map(|c|c.get(row)).collect::<Option<Vec<_>>>()else{continue;};
            for &i in &text_positions{
                let code=tuple[i];
                let mapped=if let Some(&v)=translation.get(&code){v}else{
                    let text=child.dictionary.get(code).ok_or_else(||error("invalid child dictionary code"))?;
                    let p=parent.dictionary.compare(0,crate::predicate::Compare::Eq,text.as_ref());
                    let crate::predicate::Predicate::Atom(crate::predicate::Atom::Compare{value:Some(v),..})=p
                        else{return Err(error("invalid dictionary translation"));};
                    let v=(v>=0).then_some(v);translation.insert(code,v);v
                };
                tuple[i]=mapped.ok_or_else(||error("FOREIGN KEY constraint violation"))?;
            }
            for &i in &blob_positions{
                let code=tuple[i];
                let mapped=if let Some(&v)=binary_translation.get(&code){v}else{
                    let bytes=child.dictionary.get_blob(code).ok_or_else(||error("invalid child binary dictionary code"))?;
                    let v=parent.dictionary.blob_id(bytes);
                    binary_translation.insert(code,v);v
                };
                tuple[i]=mapped.ok_or_else(||error("FOREIGN KEY constraint violation"))?;
            }
            pending.insert(tuple);
            if pending.len()>MAX_PENDING_KEYS||pending.len()>MAX_PENDING_CELLS/width{
                return Err(error("foreign key pending set limit"));
            }
        }
    }
    if pending.is_empty(){return Ok(());}
    let axis=parent_lanes[0];
    for id in 0..parent.table.block_count(){
        if pending.is_empty(){break;}
        charge(work,1)?;
        let lo=pending.first().unwrap()[0];let hi=pending.last().unwrap()[0];
        if trust{
            if let Some((summary,rows))=parent.table.disk_blocks().and_then(|d|d.summary(id).zip(d.page_rows(id))){
                if parent_lanes.iter().any(|&i|summary[i].range.is_none()){continue;}
                let s=summary[axis];let (a,b)=s.range.expect("nonempty range");
                if b<lo||a>hi{continue;}
                if width==1&&pending.len()<=rows{
                    if let Some(step)=s.stride.filter(|&s|s!=0&&!summary[axis].has_null){
                        charge(work,pending.len())?;
                        pending.retain(|k|!(k[0]>=a&&k[0]<=b&&(k[0] as i128-a as i128).rem_euclid(step as i128)==0));
                        continue;
                    }
                }
            }
        }
        let block=parent.table.block_at(id)?;
        let columns=parent_lanes.iter().map(|&i|block.column(i).expect("bound parent lane")).collect::<Vec<_>>();
        if columns.iter().any(|c|c.range().is_none()){continue;}
        let (a,b)=columns[0].range().unwrap();
        if b<lo||a>hi{continue;}
        if pending.len()<=block.row_count()&&columns[0].validity_words().is_none(){
            if let Some((base,step))=columns[0].affine_parameters().filter(|&(_,s)|s!=0){
                charge(work,pending.len().saturating_mul(width))?;
                pending.retain(|key|{
                    let delta=key[0] as i128-base as i128;let step=step as i128;
                    if delta%step!=0{return true;}
                    let Ok(row)=usize::try_from(delta/step)else{return true;};
                    row>=block.row_count()||!columns.iter().zip(key).all(|(c,&v)|c.get(row)==Some(v))
                });
                continue;
            }
        }
        charge(work,block.row_count().saturating_mul(width))?;
        for row in 0..block.row_count(){
            if let Some(tuple)=columns.iter().map(|c|c.get(row)).collect::<Option<Vec<_>>>(){pending.remove(&tuple);}
            if pending.is_empty(){break;}
        }
    }
    if pending.is_empty(){Ok(())}else{Err(error("FOREIGN KEY constraint violation"))}
}
pub(super) fn validate_impact(catalog:&Catalog,name:&str,first:usize,outgoing:&[usize],incoming:&[(String,usize)])
    ->Result<(),DatabaseError>
{
    let mut work=MAX_WORK;
    let entry=&catalog[name];
    for &i in outgoing{
        let f=&entry.foreign[i];check(entry,&catalog[&f.parent],f,first,true,&mut work)?;
    }
    for (child,i) in incoming{
        let entry=&catalog[child];let f=&entry.foreign[*i];
        check(entry,&catalog[name],f,0,true,&mut work)?;
    }
    Ok(())
}
pub(super) fn validate_catalog(catalog:&Catalog)->Result<(),DatabaseError>{
    // Schema-wide index names must also remain unique after independent
    // table transactions are merged, and on every recovery path.
    let mut indexes=std::collections::BTreeSet::new();
    for (name,entry) in catalog{
        let schema=crate::sql::object_parts(name).map_or("main",|(schema,_)|schema);
        for index in entry.keys.iter().filter_map(|key|key.index_name.as_ref()){
            if !indexes.insert((schema,index.as_str())){return Err(error("duplicate index name in schema"));}
        }
        validate_schema(name,entry,catalog)?;
        let mut work=MAX_WORK;
        for f in &entry.foreign{check(entry,&catalog[&f.parent],f,0,false,&mut work)?;}
    }
    Ok(())
}
