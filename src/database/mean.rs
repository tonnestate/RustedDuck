//! Exact mergeable numeric AVG state. Integer and fixed-point sums
//! need at most 192 magnitude bits for u64 non-null observations.
use super::{LogicalType,Value};
use crate::query::QueryError;

#[derive(Clone,Copy,Default,PartialEq,Eq,PartialOrd,Ord)]
struct Magnitude{hi:u128,lo:u128}
impl Magnitude{
    fn from(n:u128)->Self{Self{hi:0,lo:n}}
    fn add(self,rhs:Self)->Result<Self,QueryError>{
        let (lo,carry)=self.lo.overflowing_add(rhs.lo);
        let hi=self.hi.checked_add(rhs.hi).and_then(|n|n.checked_add(carry as u128)).ok_or(QueryError::Overflow)?;
        Ok(Self{hi,lo})
    }
    fn sub(self,rhs:Self)->Self{
        debug_assert!(self>=rhs);
        let (lo,borrow)=self.lo.overflowing_sub(rhs.lo);
        Self{hi:self.hi-rhs.hi-borrow as u128,lo}
    }
    fn twice(self)->Result<Self,QueryError>{self.add(self)}
    fn times_ten(self)->Result<Self,QueryError>{
        let two=self.twice()?;let eight=two.twice()?.twice()?;eight.add(two)
    }
    // Double-and-add; no expansion of a weighted observation.
    fn times(self,mut n:u64)->Result<Self,QueryError>{
        let mut a=self;let mut result=Self::default();
        while n!=0{
            if n&1!=0{result=result.add(a)?;}
            n>>=1;if n!=0{a=a.twice()?;}
        }
        Ok(result)
    }
    fn multiply(self,mut rhs:Self)->Result<Self,QueryError>{
        let mut a=self;let mut result=Self::default();
        while !rhs.zero(){
            if rhs.lo&1!=0{result=result.add(a)?;}
            rhs.lo=(rhs.lo>>1)|(rhs.hi<<127);rhs.hi>>=1;
            if !rhs.zero(){a=a.twice()?;}
        }
        Ok(result)
    }
    fn scale(mut self,n:u8)->Result<Self,QueryError>{
        for _ in 0..n{self=self.times_ten()?;}Ok(self)
    }
    fn zero(self)->bool{self.hi==0&&self.lo==0}
}
#[derive(Clone,Copy,Default)]
pub(super) struct ExactSum{negative:bool,magnitude:Magnitude}
impl ExactSum{
    fn add(&mut self,negative:bool,n:Magnitude)->Result<(),QueryError>{
        if self.negative==negative{self.magnitude=self.magnitude.add(n)?;}
        else if self.magnitude>=n{self.magnitude=self.magnitude.sub(n);}
        else{self.magnitude=n.sub(self.magnitude);self.negative=negative;}
        if self.magnitude.zero(){self.negative=false;}
        Ok(())
    }
    // Normalize the rational to [1,2), then extract precisely 53
    // significant bits and one exact remainder for nearest-even rounding.
    fn finish(self,count:u64,scale:u8)->Result<f64,QueryError>{
        if self.magnitude.zero(){return Ok(0.0);}
        let mut a=self.magnitude;let mut b=Magnitude::from(count.into());
        for _ in 0..scale{b=b.times_ten()?;}
        let mut exponent=0i32;
        if a>=b{
            loop{let twice=b.twice()?;if twice>a{break;}b=twice;exponent+=1;}
        }else{
            while a<b{a=a.twice()?;exponent-=1;}
        }
        let mut rem=a.sub(b);let mut significand=1u64;
        for _ in 0..52{
            rem=rem.twice()?;significand<<=1;
            if rem>=b{rem=rem.sub(b);significand|=1;}
        }
        let half=b.sub(rem);
        if rem>half||(rem==half&&significand&1!=0){significand+=1;}
        if significand==1u64<<53{significand>>=1;exponent+=1;}
        let sign=if self.negative{1u64<<63}else{0};
        Ok(f64::from_bits(sign|(((exponent+1023) as u64)<<52)|(significand&0x000f_ffff_ffff_ffff)))
    }
}
#[derive(Clone,Copy)]
pub(super) enum Mean{
    Exact{sum:ExactSum,count:u64,scale:u8},
    Floating{sum:f64,count:u64},
}
impl Mean{
    pub(super) fn supports(t:LogicalType)->bool{
        t.is_float()||t.is_decimal()||t.signed()||t.unsigned()||matches!(t,LogicalType::HugeInt|LogicalType::UHugeInt)
    }
    pub(super) fn new(t:LogicalType)->Result<Self,QueryError>{
        if !Self::supports(t){return Err(QueryError::InvalidBindings);}
        Ok(if t.is_float(){Self::Floating{sum:0.0,count:0}}else{
            let scale=if let LogicalType::Decimal(d)=t{d.scale()}else{0};
            Self::Exact{sum:ExactSum::default(),count:0,scale}
        })
    }
    pub(super) fn add(&mut self,v:&Value)->Result<(),QueryError>{
        if *v==Value::Null{return Ok(());}
        match self{
            Self::Floating{sum,count}=>{
                let v=v.as_float().ok_or(QueryError::InvalidBindings)?;
                *count=count.checked_add(1).ok_or(QueryError::Overflow)?;*sum+=v;
            }
            Self::Exact{sum,count,scale}=>{
                let (negative,magnitude)=match v{
                    Value::Integer(n) if *scale==0=>(*n<0,n.unsigned_abs()),
                    Value::Unsigned(n)|Value::Count(n) if *scale==0=>(false,*n),
                    Value::Decimal(d) if d.ty().scale()==*scale=>(d.coefficient()<0,d.coefficient().unsigned_abs()),
                    _=>return Err(QueryError::InvalidBindings),
                };
                *count=count.checked_add(1).ok_or(QueryError::Overflow)?;
                sum.add(negative,Magnitude::from(magnitude))?;
            }
        }
        Ok(())
    }
    // Consume a native compressed signed coefficient sum and count.
    pub(super) fn add_summary(&mut self,n:Option<i128>,count:u128)->Result<(),QueryError>{
        let Self::Exact{sum,count:total,..}=self else{return Err(QueryError::InvalidBindings);};
        if count==0{return if n.is_none(){Ok(())}else{Err(QueryError::InvalidBindings)};}
        let n=n.ok_or(QueryError::InvalidBindings)?;
        *total=total.checked_add(u64::try_from(count).map_err(|_|QueryError::Overflow)?).ok_or(QueryError::Overflow)?;
        sum.add(n<0,Magnitude::from(n.unsigned_abs()))
    }
    // Contract an entire local profile against the multiplicity of
    // its join partner. Check cardinality before multiplying the sum.
    pub(super) fn merge_weighted(&mut self,rhs:Self,weight:u128)->Result<(),QueryError>{
        if weight==0{return Ok(());}
        match (self,rhs){
            (Self::Exact{sum,count,scale},Self::Exact{sum:other,count:n,scale:s}) if *scale==s=>{
                if n==0{return Ok(());}
                let w=u64::try_from(weight).map_err(|_|QueryError::Overflow)?;
                let total=count.checked_add(n.checked_mul(w).ok_or(QueryError::Overflow)?).ok_or(QueryError::Overflow)?;
                let mut next=*sum;next.add(other.negative,other.magnitude.times(w)?)?;
                *sum=next;*count=total;Ok(())
            }
            (Self::Floating{sum,count},Self::Floating{sum:other,count:n})=>{
                if n==0{return Ok(());}
                let w=u64::try_from(weight).map_err(|_|QueryError::Overflow)?;
                *count=count.checked_add(n.checked_mul(w).ok_or(QueryError::Overflow)?).ok_or(QueryError::Overflow)?;
                *sum+=other*(w as f64);Ok(())
            }
            _=>Err(QueryError::InvalidBindings),
        }
    }
    pub(super) fn add_weighted(&mut self,v:&Value,weight:u128)->Result<(),QueryError>{
        if weight==0||*v==Value::Null{return Ok(());}
        let mut one=match *self{
            Self::Exact{scale,..}=>Self::Exact{sum:ExactSum::default(),count:0,scale},
            Self::Floating{..}=>Self::Floating{sum:0.0,count:0},
        };
        one.add(v)?;self.merge_weighted(one,weight)
    }
    // Each input is a local non-NULL profile. The caller has certified
    // the scalar domain at the four extrema before contracting it.
    pub(super) fn merge_cross(&mut self,a:Self,b:Self,op:crate::expression::Arithmetic)->Result<(),QueryError>{
        use crate::expression::Arithmetic;
        let (Self::Exact{sum,count,scale},Self::Exact{sum:x,count:n,scale:s},Self::Exact{sum:y,count:m,scale:t})=(self,a,b)
            else{return Err(QueryError::InvalidBindings);};
        if n==0||m==0{return Ok(());}
        let total=count.checked_add(n.checked_mul(m).ok_or(QueryError::Overflow)?).ok_or(QueryError::Overflow)?;
        let mut next=*sum;
        match op{
            Arithmetic::Multiply=>{
                if s.checked_add(t)!=Some(*scale){return Err(QueryError::InvalidBindings);}
                next.add(x.negative^y.negative,x.magnitude.multiply(y.magnitude)?)?;
            }
            Arithmetic::Add|Arithmetic::Subtract=>{
                let l=scale.checked_sub(s).ok_or(QueryError::InvalidBindings)?;
                let r=scale.checked_sub(t).ok_or(QueryError::InvalidBindings)?;
                next.add(x.negative,x.magnitude.times(m)?.scale(l)?)?;
                next.add(y.negative^(op==Arithmetic::Subtract),y.magnitude.times(n)?.scale(r)?)?;
            }
        }
        *sum=next;*count=total;Ok(())
    }
    pub(super) fn finish(self)->Result<Value,QueryError>{
        match self{
            Self::Exact{sum,count,scale}=>if count==0{Ok(Value::Null)}else{Ok(Value::float(sum.finish(count,scale)?))},
            Self::Floating{sum,count}=>if count==0{Ok(Value::Null)}else{Ok(Value::float(sum/(count as f64)))},
        }
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_mean_exceeds_i128_sum_without_overflow(){
        let mut m=Mean::new(LogicalType::HugeInt).unwrap();
        for _ in 0..100{m.add(&Value::Integer(i128::MAX)).unwrap();}
        assert_eq!(m.finish().unwrap(),Value::float(i128::MAX as f64));
        for _ in 0..100{m.add(&Value::Integer(i128::MIN)).unwrap();}
        assert_eq!(m.finish().unwrap(),Value::float(-0.5));
        let mut m=Mean::new(LogicalType::UHugeInt).unwrap();
        m.add(&Value::Unsigned(u128::MAX)).unwrap();m.add(&Value::Unsigned(u128::MAX)).unwrap();
        assert_eq!(m.finish().unwrap(),Value::float(u128::MAX as f64));
    }
    #[test]
    fn cross_mean_uses_multiword_product_and_checked_pair_count(){
        use crate::expression::Arithmetic;
        let input=LogicalType::Decimal(crate::numeric::DecimalType::new(18,0).unwrap());
        let target=LogicalType::Decimal(crate::numeric::DecimalType::new(36,0).unwrap());
        let mut a=Mean::new(input).unwrap();let mut b=Mean::new(input).unwrap();
        let d=crate::numeric::Decimal::from_scaled(crate::numeric::DecimalType::new(18,0).unwrap(),999_999_999_999_999_999).unwrap();
        a.add_weighted(&Value::Decimal(d),1_000_000_000).unwrap();
        b.add_weighted(&Value::Decimal(d),1_000_000_000).unwrap();
        let mut m=Mean::new(target).unwrap();
        m.merge_cross(a,b,Arithmetic::Multiply).unwrap();
        assert_eq!(m.finish().unwrap(),Value::float(1e36));
        let mut a=Mean::new(LogicalType::BigInt).unwrap();
        a.add_weighted(&Value::Integer(1),1u128<<32).unwrap();
        let mut m=Mean::new(LogicalType::BigInt).unwrap();
        assert!(m.merge_cross(a,a,Arithmetic::Multiply).is_err());
        assert_eq!(m.finish().unwrap(),Value::Null);
    }
    #[test]
    fn weighted_wide_mean_and_count_overflow(){
        let mut a=Mean::new(LogicalType::UHugeInt).unwrap();
        a.add_weighted(&Value::Unsigned(u128::MAX),u64::MAX as u128).unwrap();
        assert_eq!(a.finish().unwrap(),Value::float(u128::MAX as f64));
        assert!(a.add_weighted(&Value::Unsigned(1),1).is_err());
        let mut a=Mean::new(LogicalType::HugeInt).unwrap();
        let mut b=Mean::new(LogicalType::HugeInt).unwrap();
        b.add(&Value::Integer(i128::MAX)).unwrap();
        b.add(&Value::Integer(i128::MIN)).unwrap();
        a.merge_weighted(b,1_000_000_000).unwrap();
        assert_eq!(a.finish().unwrap(),Value::float(-0.5));
    }
    #[test]
    fn scaled_exact_mean_and_ties(){
        let ty=crate::numeric::DecimalType::new(38,38).unwrap();
        let mut m=Mean::new(LogicalType::Decimal(ty)).unwrap();
        m.add_summary(Some(1),3).unwrap();
        assert_eq!(m.finish().unwrap(),Value::float(3.3333333333333334e-39));
        let mut m=Mean::new(LogicalType::BigInt).unwrap();
        m.add_summary(Some((1i128<<53)+1),1).unwrap();
        assert_eq!(m.finish().unwrap(),Value::float((1u64<<53) as f64));
        let mut m=Mean::new(LogicalType::BigInt).unwrap();
        m.add(&Value::Null).unwrap();assert_eq!(m.finish().unwrap(),Value::Null);
    }
}
