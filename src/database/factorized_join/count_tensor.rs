//! Certified Newton tensor contraction for grouped inner COUNT(*).
//! Group identities and logical values are supplied by the existing
//! SQL profile collector. No SQL row pair or key/group pair product
//! is materialized during basis construction.
use super::{Side,GroupKey,ResultGroup,Value};
use std::collections::BTreeMap;

const MAX_DISCOVERY:usize=2_000_000;
type Series=Vec<(u64,u128)>;
struct Group{
    key:GroupKey,
    values:Vec<Value>,
    series:Series,
}
fn collect(side:&Side,work:&mut usize)->Option<Vec<Group>>{
    let mut groups=BTreeMap::<GroupKey,(Vec<Value>,Series)>::new();
    for (key,bucket) in &side.profiles{
        // NULL equality coordinates never match. NULL grouping
        // coordinates are retained as ordinary group identities.
        let Some(key)=key else{continue;};
        let [k]=key.as_slice()else{return None;};
        // Order-preserving bijection over the complete signed domain.
        let coordinate=(*k as u64)^(1u64<<63);
        for (g,p) in bucket{
            *work=work.checked_sub(2+g.len()+p.groups.len())?;
            if p.n==0{return None;}
            let entry=groups.entry(g.clone()).or_insert_with(||(p.groups.clone(),Vec::new()));
            if entry.0!=p.groups{return None;}
            entry.1.push((coordinate,p.n));
        }
    }
    Some(groups.into_iter().map(|(key,(values,series))|Group{key,values,series}).collect())
}
pub(super) fn try_contract(a:&Side,b:&Side,outputs:usize,max_groups:usize,limit:usize)
    ->Option<BTreeMap<GroupKey,ResultGroup>>{
    if outputs==0{return None;}
    // Existing path emits one profile pair per common key. Compare
    // this proxy against discovery, coefficient and output work.
    let mut baseline=0usize;
    for (key,ga) in &a.profiles{
        if key.is_some(){
            if let Some(gb)=b.profiles.get(key){
                baseline=baseline.checked_add(ga.len().checked_mul(gb.len())?)?;
            }
        }
    }
    if baseline<1024{return None;}
    // Leave a 25% margin against the conventional profile-pair proxy.
    let mut work=(baseline-baseline/4).min(limit).min(MAX_DISCOVERY);
    let mut a=collect(a,&mut work)?;let mut b=collect(b,&mut work)?;
    let cells=a.len().checked_mul(b.len())?;
    if cells==0||cells>max_groups{return None;}
    // Every output coordinate is positive once overlapping full
    // positive profiles are certified. Reserve output costs first.
    let row_width=a.first()?.key.len().checked_add(b.first()?.key.len())?;
    let value_width=a.first()?.values.len().checked_add(b.first()?.values.len())?;
    work=work.checked_sub(cells.checked_mul(8usize.checked_add(outputs)?.checked_add(row_width)?.checked_add(value_width)?)?)?;
    let x=a.iter_mut().map(|g|std::mem::take(&mut g.series)).collect::<Vec<_>>();
    let y=b.iter_mut().map(|g|std::mem::take(&mut g.series)).collect::<Vec<_>>();
    let tensor=crate::dependency::try_count_profile_tensor(&x,&y,&mut work)?;
    let mut result=BTreeMap::new();
    for (i,x) in a.iter().enumerate(){
        for (j,y) in b.iter().enumerate(){
            let count=tensor.weight(i as u64,j as u64).ok()?;
            if count==0{return None;}
            let mut key=x.key.clone();key.extend_from_slice(&y.key);
            let mut keys=x.values.clone();keys.extend_from_slice(&y.values);
            if result.insert(key,ResultGroup{keys,stats:vec![Value::Count(count);outputs],pairs:Vec::new()}).is_some(){return None;}
        }
    }
    Some(result)
}
#[cfg(test)]
mod tests{
    use super::*;
    use super::super::{Profile,Profiles,Database,ResultSet};
    fn side(start:i64,groups:usize,quadratic:bool)->Side{
        let mut profiles=Profiles::new();
        for k in start..start+96{
            let mut bucket=BTreeMap::new();
            for g in 0..groups{
                let i=(k-start) as u128;
                let n=1+g as u128+if quadratic{i*i}else{i};
                let group=if g==0{None}else{Some(g as i64)};
                bucket.insert(vec![group],Profile{n,groups:vec![group.map_or(Value::Null,|x|Value::Integer(x as i128))],
                    stats:Vec::new(),moments:Vec::new(),pairs:Vec::new()});
            }
            profiles.insert(Some(vec![k]),bucket);
        }
        // These very large NULL-key multiplicities must never be
        // observed by the inner contraction.
        let mut bucket=BTreeMap::new();
        bucket.insert(vec![None],Profile{n:u128::MAX,groups:vec![Value::Null],
            stats:Vec::new(),moments:Vec::new(),pairs:Vec::new()});
        profiles.insert(None,bucket);Side{profiles,original:None}
    }
    #[test]
    fn exact_grouped_shifted_polynomial_counts_and_declines(){
        let a=side(-17,64,true);let mut b=side(-3,64,false);
        let got=try_contract(&a,&b,2,4096,2_000_000).unwrap();
        assert_eq!(got.len(),4096);
        for (key,row) in got{
            let expected=a.profiles.iter().filter_map(|(k,ga)|{
                if k.is_none(){return None;}
                Some(ga[&vec![key[0]]].n*b.profiles.get(k)?[&vec![key[1]]].n)
            }).sum::<u128>();
            assert_eq!(row.stats,vec![Value::Count(expected);2]);
        }
        assert!(try_contract(&a,&b,1,4095,2_000_000).is_none());
        assert!(try_contract(&a,&b,1,4096,16).is_none());
        b.profiles.get_mut(&Some(vec![5])).unwrap().get_mut(&vec![Some(1)]).unwrap().n+=1;
        assert!(try_contract(&a,&b,1,4096,2_000_000).is_none());
    }
    #[test]
    fn sql_grouped_counts_and_null_groups(){
        let mut db=Database::default();
        db.execute("CREATE TABLE a(k BIGINT,g BIGINT)").unwrap();
        db.execute("CREATE TABLE b(k BIGINT,g BIGINT)").unwrap();
        for table in ["a","b"]{
            for k in -16..48{
                let rows=(0..48).map(|g|format!("({k},{})",if g==0{"NULL".into()}else{g.to_string()})).collect::<Vec<_>>().join(",");
                db.execute(&format!("INSERT INTO {table} VALUES {rows}")).unwrap();
            }
            db.execute(&format!("INSERT INTO {table} VALUES (NULL,NULL)")).unwrap();
        }
        let r=db.execute("SELECT a.g,b.g,count(*) FROM a JOIN b ON a.k=b.k GROUP BY a.g,b.g").unwrap();
        let ResultSet::Rows{rows,..}=r else{panic!("rows");};
        assert_eq!(rows.len(),48*48);
        assert!(rows.iter().all(|r|r[2]==Value::Count(64)));
        assert!(rows.iter().any(|r|r[0]==Value::Null&&r[1]==Value::Null));
    }
}
