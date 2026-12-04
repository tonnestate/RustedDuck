//! Exact wide integer coordinates over existing native compressed columns.
use crate::predicate::{Atom,Column,Compare,Predicate,PredicateError,PredicateBlock};
use crate::types::LogicalType;
use crate::expression::Arithmetic;

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum Integer{Signed(i128),Unsigned(u128)}
impl Integer{
    pub fn as_i128(self)->Option<i128>{match self{Self::Signed(v)=>Some(v),Self::Unsigned(v)=>i128::try_from(v).ok()}}
    pub fn as_u128(self)->Option<u128>{match self{Self::Signed(v)=>u128::try_from(v).ok(),Self::Unsigned(v)=>Some(v)}}
}
impl std::fmt::Display for Integer{
    fn fmt(&self,f:&mut std::fmt::Formatter<'_>)->std::fmt::Result{
        match self{Self::Signed(v)=>write!(f,"{v}"),Self::Unsigned(v)=>write!(f,"{v}")}
    }
}
fn bias(v:u64)->i64{(v^(1u64<<63)) as i64}
fn unbias(v:i64)->u64{(v as u64)^(1u64<<63)}
pub fn split(ty:LogicalType,value:Integer)->Option<(i64,i64)>{
    let bits=match ty{
        LogicalType::HugeInt=>value.as_i128()? as u128,
        LogicalType::UHugeInt|LogicalType::Uuid=>value.as_u128()?,
        _=>return None,
    };
    let high=(bits>>64) as u64;
    Some((if ty==LogicalType::HugeInt{high as i64}else{bias(high)},bias(bits as u64)))
}
pub fn combine(ty:LogicalType,high:i64,low:i64)->Option<Integer>{
    let high=match ty{LogicalType::HugeInt=>high as u64,LogicalType::UHugeInt|LogicalType::Uuid=>unbias(high),_=>return None};
    let bits=((high as u128)<<64)|unbias(low) as u128;
    Some(if ty==LogicalType::HugeInt{Integer::Signed(bits as i128)}else{Integer::Unsigned(bits)})
}

/// Two native AMRE lanes with a shared logical row universe.
#[derive(Clone)]
pub struct WideColumn{ty:LogicalType,high:Column,low:Column}
impl WideColumn{
    pub fn from_values(ty:LogicalType,values:&[Option<Integer>])->Result<Self,PredicateError>{
        if !matches!(ty,LogicalType::HugeInt|LogicalType::UHugeInt){return Err(PredicateError::SchemaWidth);}
        let mut high=Vec::with_capacity(values.len());let mut low=Vec::with_capacity(values.len());
        for v in values{
            let pair=v.map(|v|split(ty,v).ok_or(PredicateError::ArithmeticOverflow)).transpose()?;
            high.push(pair.map(|p|p.0));low.push(pair.map(|p|p.1));
        }
        Ok(Self{ty,high:crate::representation::choose(high),low:crate::representation::choose(low)})
    }
    pub fn from_lanes(ty:LogicalType,high:Column,low:Column)->Result<Self,PredicateError>{
        if !matches!(ty,LogicalType::HugeInt|LogicalType::UHugeInt)||high.len()!=low.len()||high.validity_words()!=low.validity_words(){
            return Err(PredicateError::ColumnLength);
        }
        Ok(Self{ty,high,low})
    }
    pub fn lanes(&self)->(&Column,&Column){(&self.high,&self.low)}
    pub fn len(&self)->usize{self.high.len()}
    pub fn is_empty(&self)->bool{self.len()==0}
    pub fn get(&self,row:usize)->Option<Integer>{combine(self.ty,self.high.get(row)?,self.low.get(row)?)}
    pub fn arithmetic(&self,rhs:&Self,op:Arithmetic)->Result<Self,PredicateError>{
        if self.ty!=rhs.ty||self.len()!=rhs.len(){return Err(PredicateError::SchemaWidth);}
        let mut values=Vec::with_capacity(self.len());
        for i in 0..self.len(){
            let v=match (self.get(i),rhs.get(i)){
                (Some(Integer::Signed(a)),Some(Integer::Signed(b)))=>Some(Integer::Signed(match op{
                    Arithmetic::Add=>a.checked_add(b),Arithmetic::Subtract=>a.checked_sub(b),
                    Arithmetic::Multiply=>a.checked_mul(b),
                }.ok_or(PredicateError::ArithmeticOverflow)?)),
                (Some(Integer::Unsigned(a)),Some(Integer::Unsigned(b)))=>Some(Integer::Unsigned(match op{
                    Arithmetic::Add=>a.checked_add(b),Arithmetic::Subtract=>a.checked_sub(b),
                    Arithmetic::Multiply=>a.checked_mul(b),
                }.ok_or(PredicateError::ArithmeticOverflow)?)),
                (None,_)|(_,None)=>None,
                _=>return Err(PredicateError::SchemaWidth),
            };
            values.push(v);
        }
        Self::from_values(self.ty,&values)
    }
}
pub(crate) fn width(types:&[LogicalType])->usize{types.iter().map(|t|if t.is_wide(){2}else{1}).sum()}
pub(crate) fn start(types:&[LogicalType],column:usize)->usize{width(&types[..column])}
pub(crate) fn lane_types(types:&[LogicalType])->Vec<LogicalType>{
    let mut out=Vec::with_capacity(width(types));
    for &t in types{if t.is_wide(){out.extend([LogicalType::BigInt;2]);}else{out.push(t);}}
    out
}
pub(crate) fn validate_pairs(types:&[LogicalType],columns:&[Column])->bool{
    if width(types)!=columns.len(){return false;}
    let mut c=0;
    for &t in types{
        if t.is_wide(){
            if columns[c].validity_words()!=columns[c+1].validity_words(){return false;}
            if let LogicalType::Decimal(d)=t{
                if (0..columns[c].len()).any(|i|columns[c].get(i).is_some_and(|h|crate::numeric::decode_decimal(d,h,columns[c+1].get(i)).is_none())){return false;}
            }
            c+=2;
        }else{
            if t==LogicalType::TimeTz&&(0..columns[c].len()).any(|i|columns[c].get(i).is_some_and(|v|crate::temporal::decode_time_tz(v).is_none())){return false;}
            if t.is_float()&&(0..columns[c].len()).any(|i|columns[c].get(i).is_some_and(|v|!crate::numeric::canonical_key(t,v))){return false;}
            c+=1;
        }
    }
    true
}
pub(crate) fn encode_value(t:LogicalType,v:Option<Integer>)->Option<Vec<Option<i64>>>{
    if t.is_decimal()||t==LogicalType::Uuid{return None;}
    if t.is_float(){return match v{None=>Some(vec![None]),Some(v)=>crate::numeric::literal_key(t,&v.to_string()).ok().map(|n|vec![Some(n)])};}
    if t.is_wide(){
        return match v{None=>Some(vec![None,None]),Some(v)=>split(t,v).map(|(h,l)|vec![Some(h),Some(l)])};
    }
    let signed=match v{
        None=>None,
        Some(v)=>Some(if t==LogicalType::Boolean{if v.as_u128()==Some(0){0}else{1}}else{v.as_i128()?}),
    };
    t.convert(signed).map(|v|vec![v])
}
fn atom(c:usize,op:Compare,value:Option<i64>)->Predicate{Predicate::Atom(Atom::Compare{column:c,op,value})}
fn and(a:Predicate,b:Predicate)->Predicate{Predicate::And(Box::new(a),Box::new(b))}
fn or(a:Predicate,b:Predicate)->Predicate{Predicate::Or(Box::new(a),Box::new(b))}
fn outside(c:usize,op:Compare,below:bool)->Predicate{
    let truth=match op{Compare::Eq=>false,Compare::Ne=>true,Compare::Lt|Compare::Le=>!below,Compare::Gt|Compare::Ge=>below};
    atom(c,if truth{Compare::Ge}else{Compare::Lt},Some(i64::MIN))
}
/// Exact strong-Kleene comparison on a shared row universe.
pub(crate) fn comparison(types:&[LogicalType],column:usize,op:Compare,v:Option<Integer>)->Predicate{
    let ty=types[column];let c=start(types,column);
    let Some(v)=v else{return atom(c,op,None);};
    // Only NULL and zero truth tests may reach this decimal path;
    // ordinary decimal comparisons bind exact scaled literals separately.
    if ty.is_decimal(){
        return crate::numeric::predicate(ty,c,op,&v.to_string()).expect("bound decimal truth test");
    }
    if ty.is_float(){return atom(c,op,Some(crate::numeric::literal_key(ty,&v.to_string()).expect("integer to float")));}
    if !ty.is_wide(){return match v.as_i128(){Some(v)=>Predicate::Atom(ty.comparison(c,op,Some(v))),None=>outside(c,op,false)};}
    let Some((h,l))=split(ty,v)else{return outside(c,op,matches!(v,Integer::Signed(n) if n<0));};
    let eq=||atom(c,Compare::Eq,Some(h));
    match op{
        Compare::Eq=>and(eq(),atom(c+1,Compare::Eq,Some(l))),
        Compare::Ne=>or(atom(c,Compare::Ne,Some(h)),atom(c+1,Compare::Ne,Some(l))),
        Compare::Lt|Compare::Le=>or(atom(c,Compare::Lt,Some(h)),and(eq(),atom(c+1,op,Some(l)))),
        Compare::Gt|Compare::Ge=>or(atom(c,Compare::Gt,Some(h)),and(eq(),atom(c+1,op,Some(l)))),
    }
}
pub(crate) fn is_null(types:&[LogicalType],column:usize)->Predicate{Predicate::Atom(Atom::IsNull{column:start(types,column)})}
pub(crate) fn value(block:&PredicateBlock,types:&[LogicalType],column:usize,row:usize)->Option<Integer>{
    let c=start(types,column);let t=types[column];let h=block.column(c)?.get(row)?;
    if t.is_float()||t.is_decimal(){return None;}
    if t.is_wide(){combine(t,h,block.column(c+1)?.get(row)?)}else{Some(Integer::Signed(t.decode(h)))}
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn full_range_and_order(){
        for (t,values) in [
            (LogicalType::HugeInt,vec![Integer::Signed(i128::MIN),Integer::Signed(-1),Integer::Signed(0),Integer::Signed(i128::MAX)]),
            (LogicalType::UHugeInt,vec![Integer::Unsigned(0),Integer::Unsigned(u64::MAX as u128),Integer::Unsigned(1u128<<127),Integer::Unsigned(u128::MAX)]),
        ]{
            let coords:Vec<_>=values.iter().map(|&v|split(t,v).unwrap()).collect();
            assert!(coords.windows(2).all(|p|p[0]<p[1]));
            for (v,(h,l)) in values.into_iter().zip(coords){assert_eq!(combine(t,h,l),Some(v));}
        }
    }
    #[test]
    fn checked_arithmetic_and_null(){
        let a=WideColumn::from_values(LogicalType::UHugeInt,&[Some(Integer::Unsigned(u64::MAX as u128)),None]).unwrap();
        let b=WideColumn::from_values(LogicalType::UHugeInt,&[Some(Integer::Unsigned(1)),Some(Integer::Unsigned(1))]).unwrap();
        let c=a.arithmetic(&b,Arithmetic::Add).unwrap();
        assert_eq!(c.get(0),Some(Integer::Unsigned(1u128<<64)));
        assert_eq!(c.get(1),None);
        let a=WideColumn::from_values(LogicalType::HugeInt,&[Some(Integer::Signed(i128::MIN))]).unwrap();
        let b=WideColumn::from_values(LogicalType::HugeInt,&[Some(Integer::Signed(1))]).unwrap();
        assert!(a.arithmetic(&b,Arithmetic::Subtract).is_err());
    }
}
