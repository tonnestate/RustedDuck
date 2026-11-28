//! Exact bounded representation selection; scores are encoded bytes, not runtime.
use crate::predicate::{Column,Encoding};
use crate::query::BLOCK_ROWS;
use std::collections::BTreeMap;

pub(crate) fn choose(cells:Vec<Option<i64>>)->Column {
    let n=cells.len();
    if n==0 || n>BLOCK_ROWS{return Column::from_nullable(cells);}
    let mut range:Option<(i64,i64)>=None;
    let mut nullable=false;
    for &v in &cells {
        if let Some(v)=v{range=Some(range.map_or((v,v),|(lo,hi)|(lo.min(v),hi.max(v))));}
        else{nullable=true;}
    }
    let Some((lo,hi))=range else{return Column::constant(None,n);};
    if lo==hi{return Column::from_nullable(cells);}
    if !nullable && n>=2{
        let a=cells[0].expect("all valid");
        let b=cells[1].expect("all valid");
        if let Some(first)=b.checked_sub(a){
            if n>=3 && cells.iter().enumerate().all(|(i,&v)|
                v.map(i128::from)==Some(a as i128+first as i128*i as i128)){
                if let Ok(c)=Column::affine(a,first,n){return c;}
            }
            if n>=4{
                let c=cells[2].expect("all valid");
                if let Ok(second)=i64::try_from(c as i128-2*b as i128+a as i128){
                    if second!=0 && cells.iter().enumerate().all(|(i,&v)|{
                        let i=i as i128;
                        v.map(i128::from)==Some(a as i128+first as i128*i+second as i128*i*(i-1)/2)
                    }){
                        if let Ok(column)=Column::quadratic(a,first,second,n){return column;}
                    }
                }
            }
        }
    }
    // Same validity payload; require at least eight bytes saved.
    let flat=2+8*n;
    let fixed=10+2*n;
    if flat>fixed+8{
        let max=(flat-fixed-8)/8;
        let mut ids=BTreeMap::<i64,u16>::new();
        let mut values=Vec::new();
        let mut codes=Vec::with_capacity(n);
        let mut rejected=false;
        for &v in &cells{
            let code=match v{
                None=>None,
                Some(v)=>{
                    if let Some(&id)=ids.get(&v){Some(id)}
                    else{
                        if values.len()>=max{rejected=true;break;}
                        let id=values.len() as u16;
                        values.push(v);ids.insert(v,id);Some(id)
                    }
                }
            };
            codes.push(code);
        }
        if !rejected{
            if let Ok(c)=Column::dictionary(values,codes){return c;}
        }
    }
    Column::from_nullable(cells)
}
pub(crate) fn prepare(column:&Column)->Column{
    match column.encoding(){
        Encoding::Constant|Encoding::Affine|Encoding::Quadratic=>column.clone(),
        Encoding::Flat|Encoding::Dictionary|Encoding::Offset|Encoding::Binary=>choose(column.materialize()),
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_representations_and_fallback(){
        let quadratic:Vec<_>=(0..128).map(|i|Some(100-40*i+3*i*i)).collect();
        let c=choose(quadratic.clone());
        assert_eq!(c.encoding(),Encoding::Quadratic);
        assert_eq!(c.materialize(),quadratic);
        let lo=quadratic.iter().flatten().min().copied().unwrap();
        let hi=quadratic.iter().flatten().max().copied().unwrap();
        assert_eq!(c.range(),Some((lo,hi)));
        let repeated:Vec<_>=(0..128).map(|i|if i%7==0{None}else{Some(i%3)}).collect();
        let c=choose(repeated.clone());
        assert_eq!(c.encoding(),Encoding::Dictionary);
        assert_eq!(c.materialize(),repeated);
        let irregular:Vec<_>=(0..128).map(|i|Some(i*i*i)).collect();
        let c=choose(irregular.clone());
        assert_eq!(c.encoding(),Encoding::Flat);
        assert_eq!(c.materialize(),irregular);
    }
}
