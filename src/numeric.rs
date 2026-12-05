//! Typed numeric columns over the existing compressed coordinate engine.
//! This is a Rust API, not yet a SQL catalog type registration. In
//! particular, float order keys must never enter integer arithmetic.
use crate::expression::Arithmetic;
use crate::predicate::{Atom,Column,Compare,Predicate,PredicateError};
use crate::types::LogicalType;
use crate::wide::{self,Integer};
use std::fmt;

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum NumericError{
    InvalidType,InvalidLiteral,Inexact,Overflow,SchemaMismatch,
    Predicate(PredicateError),
}
impl From<PredicateError> for NumericError{
    fn from(e:PredicateError)->Self{Self::Predicate(e)}
}

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum FloatPrecision{Float,Double}

// For negative IEEE values invert the low bits but retain the sign
// bit; positive values already have ascending signed coordinates.
// Canonicalize signed zero and every NaN to SQL equality classes.
// Canonical NaN sorts above +infinity, NULL remains separate validity.
pub fn double_key(v:f64)->i64{
    let bits=if v==0.0{0}else if v.is_nan(){0x7ff8_0000_0000_0000}else{v.to_bits()};
    (if bits>>63!=0{bits^0x7fff_ffff_ffff_ffff}else{bits}) as i64
}
pub(crate) fn double_from_key(key:i64)->f64{
    let bits=key as u64;
    f64::from_bits(if key<0{bits^0x7fff_ffff_ffff_ffff}else{bits})
}
pub fn float_key(v:f32)->i64{
    let bits=if v==0.0{0}else if v.is_nan(){0x7fc0_0000}else{v.to_bits()};
    (if bits>>31!=0{bits^0x7fff_ffff}else{bits}) as i32 as i64
}
pub(crate) fn float_from_key(key:i64)->f32{
    let key=key as i32;
    let bits=key as u32;
    f32::from_bits(if key<0{bits^0x7fff_ffff}else{bits})
}

// Parse in target precision, avoiding binary64-to-binary32 double rounding.
pub(crate) fn literal_key(ty:LogicalType,text:&str)->Result<i64,String>{
    let s=text.trim();
    let special=match s.to_ascii_lowercase().as_str(){
        "nan"|"+nan"|"-nan"=>Some(f64::NAN),
        "inf"|"+inf"|"infinity"|"+infinity"=>Some(f64::INFINITY),
        "-inf"|"-infinity"=>Some(f64::NEG_INFINITY),_=>None,
    };
    match ty{
        LogicalType::Float=>match special{
            Some(v)=>Ok(float_key(v as f32)),
            None=>s.parse::<f32>().map(float_key).map_err(|_|"invalid FLOAT literal".into()),
        },
        LogicalType::Double=>match special{
            Some(v)=>Ok(double_key(v)),
            None=>s.parse::<f64>().map(double_key).map_err(|_|"invalid DOUBLE literal".into()),
        },
        _=>Err("floating literal requires FLOAT or DOUBLE".into()),
    }
}
pub(crate) fn logical_key(ty:LogicalType,physical:i64)->i64{
    if ty==LogicalType::Float{double_key(f64::from(float_from_key(physical)))}else{physical}
}
pub(crate) fn canonical_key(ty:LogicalType,key:i64)->bool{
    match ty{
        LogicalType::Float=>i32::try_from(key).is_ok()&&float_key(float_from_key(key))==key,
        LogicalType::Double=>double_key(double_from_key(key))==key,_=>true,
    }
}
pub(crate) fn predicate(ty:LogicalType,column:usize,op:Compare,text:&str)->Result<Predicate,String>{
    if let LogicalType::Decimal(t)=ty{
        let d=Decimal::parse_exact(t,text).map_err(|e|format!("DECIMAL comparison requires exact literal: {e:?}"))?;
        let n=d.coefficient();
        if t.physical_lanes()==1{return Ok(Predicate::Atom(Atom::Compare{column,op,value:Some(n as i64)}));}
        let (h,l)=wide::split(LogicalType::HugeInt,Integer::Signed(n)).expect("signed decimal");
        let a=|column,op,value|Predicate::Atom(Atom::Compare{column,op,value:Some(value)});
        let and=|a,b|Predicate::And(Box::new(a),Box::new(b));
        let or=|a,b|Predicate::Or(Box::new(a),Box::new(b));
        return Ok(match op{
            Compare::Eq=>and(a(column,Compare::Eq,h),a(column+1,Compare::Eq,l)),
            Compare::Ne=>or(a(column,Compare::Ne,h),a(column+1,Compare::Ne,l)),
            Compare::Lt|Compare::Le=>or(a(column,Compare::Lt,h),and(a(column,Compare::Eq,h),a(column+1,op,l))),
            Compare::Gt|Compare::Ge=>or(a(column,Compare::Gt,h),and(a(column,Compare::Eq,h),a(column+1,op,l))),
        });
    }
    Ok(Predicate::Atom(Atom::Compare{column,op,value:Some(literal_key(ty,text)?)}))
}

#[derive(Clone)]
pub struct FloatColumn{precision:FloatPrecision,coordinates:Column}
impl FloatColumn{
    pub(crate) fn from_coordinate(precision:FloatPrecision,coordinates:Column)->Self{
        Self{precision,coordinates}
    }
    pub fn from_f32(values:&[Option<f32>])->Self{
        Self{precision:FloatPrecision::Float,coordinates:crate::representation::choose(
            values.iter().map(|v|v.map(float_key)).collect())}
    }
    pub fn from_f64(values:&[Option<f64>])->Self{
        Self{precision:FloatPrecision::Double,coordinates:crate::representation::choose(
            values.iter().map(|v|v.map(double_key)).collect())}
    }
    pub fn precision(&self)->FloatPrecision{self.precision}
    pub fn len(&self)->usize{self.coordinates.len()}
    pub fn is_empty(&self)->bool{self.len()==0}
    /// Read-only order coordinates, suitable for equality, sorting,
    /// range pruning and predicate masks, NOT numeric arithmetic.
    pub fn coordinates(&self)->&Column{&self.coordinates}
    pub fn get(&self,row:usize)->Option<f64>{
        self.coordinates.get(row).map(|key|match self.precision{
            FloatPrecision::Float=>f64::from(float_from_key(key)),
            FloatPrecision::Double=>double_from_key(key),
        })
    }
    /// RHS is explicitly rounded to the column's own precision.
    pub fn comparison(&self,lane:usize,op:Compare,rhs:Option<f64>)->Predicate{
        Predicate::Atom(Atom::Compare{column:lane,op,value:rhs.map(|v|match self.precision{
            FloatPrecision::Float=>float_key(v as f32),FloatPrecision::Double=>double_key(v),
        })})
    }
    pub fn arithmetic(&self,rhs:&Self,op:Arithmetic)->Result<Self,NumericError>{
        if self.precision!=rhs.precision||self.len()!=rhs.len(){return Err(NumericError::SchemaMismatch);}
        // All-NULL inputs and all-valid constant blocks need no
        // per-row arithmetic. Do not ignore partial validity.
        let n=self.len();
        if self.coordinates.range().is_none()||rhs.coordinates.range().is_none(){
            return Ok(Self::from_coordinate(self.precision,Column::constant(None,n)));
        }
        let uniform=|c:&Column|c.validity_words().is_none()&&c.range().is_some_and(|(lo,hi)|lo==hi);
        if uniform(&self.coordinates)&&uniform(&rhs.coordinates){
            let a=self.get(0).expect("nonempty constant");let b=rhs.get(0).expect("nonempty constant");
            let k=match self.precision{
                FloatPrecision::Float=>{let(a,b)=(a as f32,b as f32);float_key(match op{
                    Arithmetic::Add=>a+b,Arithmetic::Subtract=>a-b,Arithmetic::Multiply=>a*b})}
                FloatPrecision::Double=>double_key(match op{
                    Arithmetic::Add=>a+b,Arithmetic::Subtract=>a-b,Arithmetic::Multiply=>a*b}),
            };
            return Ok(Self::from_coordinate(self.precision,Column::constant(Some(k),n)));
        }
        // Never add/multiply the encoded sort keys. FLOAT operations
        // run in binary32; DOUBLE operations in binary64.
        match self.precision{
            FloatPrecision::Float=>{
                let values=(0..self.len()).map(|i|{
                    let a=self.get(i)? as f32;let b=rhs.get(i)? as f32;
                    Some(match op{Arithmetic::Add=>a+b,Arithmetic::Subtract=>a-b,Arithmetic::Multiply=>a*b})
                }).collect::<Vec<_>>();
                Ok(Self::from_f32(&values))
            }
            FloatPrecision::Double=>{
                let values=(0..self.len()).map(|i|{
                    let a=self.get(i)?;let b=rhs.get(i)?;
                    Some(match op{Arithmetic::Add=>a+b,Arithmetic::Subtract=>a-b,Arithmetic::Multiply=>a*b})
                }).collect::<Vec<_>>();
                Ok(Self::from_f64(&values))
            }
        }
    }
}

#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord,Hash)]
pub struct DecimalType{width:u8,scale:u8}
impl DecimalType{
    pub fn new(width:u8,scale:u8)->Result<Self,NumericError>{
        if width==0||width>38||scale>width{return Err(NumericError::InvalidType);}
        Ok(Self{width,scale})
    }
    pub fn width(self)->u8{self.width}
    pub fn scale(self)->u8{self.scale}
    pub fn physical_lanes(self)->usize{if self.width<=18{1}else{2}}
    fn limit(self)->i128{10i128.pow(u32::from(self.width))}
    fn accepts(self,n:i128)->bool{n.unsigned_abs()<(self.limit() as u128)}
}
impl Default for DecimalType{fn default()->Self{Self{width:18,scale:3}}}

fn rescale(n:i128,from:u8,to:u8)->Result<i128,NumericError>{
    if n==0||from==to{return Ok(n);}
    if to>from{
        let factor=10i128.checked_pow(u32::from(to-from)).ok_or(NumericError::Overflow)?;
        n.checked_mul(factor).ok_or(NumericError::Overflow)
    }else{
        let factor=10i128.checked_pow(u32::from(from-to)).ok_or(NumericError::Inexact)?;
        if n%factor!=0{return Err(NumericError::Inexact);}
        Ok(n/factor)
    }
}

#[derive(Clone,Copy,Debug,PartialEq,Eq,Hash)]
pub struct Decimal{ty:DecimalType,coefficient:i128}
impl Decimal{
    pub fn from_scaled(ty:DecimalType,coefficient:i128)->Result<Self,NumericError>{
        if !ty.accepts(coefficient){return Err(NumericError::Overflow);}
        Ok(Self{ty,coefficient})
    }
    pub fn ty(self)->DecimalType{self.ty}
    pub fn coefficient(self)->i128{self.coefficient}
    /// Plain ASCII fixed-point literals, with no exponent syntax.
    /// Exact mode rejects discarded nonzero fractional digits.
    pub fn parse_exact(ty:DecimalType,text:&str)->Result<Self,NumericError>{
        Self::parse(ty,text,false)
    }
    /// Explicit half-away-from-zero rounding at the target scale.
    pub fn parse_rounded(ty:DecimalType,text:&str)->Result<Self,NumericError>{
        Self::parse(ty,text,true)
    }
    fn parse(ty:DecimalType,text:&str,round:bool)->Result<Self,NumericError>{
        if text.is_empty()||text.len()>256{return Err(NumericError::InvalidLiteral);}
        let (negative,digits)=if let Some(s)=text.strip_prefix('-'){(true,s)}
            else if let Some(s)=text.strip_prefix('+'){(false,s)}else{(false,text)};
        let mut coefficient=0i128;let mut point=false;let mut fraction=0usize;
        let mut any=false;let mut discarded=false;let mut round_up=false;
        for b in digits.bytes(){
            if b==b'.'&&!point{point=true;continue;}
            if !b.is_ascii_digit(){return Err(NumericError::InvalidLiteral);}
            any=true;let d=b-b'0';
            if point&&fraction>=usize::from(ty.scale){
                if !round&&d!=0{return Err(NumericError::Inexact);}
                if !discarded{round_up=d>=5;discarded=true;}
                continue;
            }
            if point{fraction+=1;}
            coefficient=coefficient.checked_mul(10).and_then(|v|v.checked_add(i128::from(d)))
                .ok_or(NumericError::Overflow)?;
        }
        if !any{return Err(NumericError::InvalidLiteral);}
        coefficient=rescale(coefficient,fraction as u8,ty.scale)?;
        if round&&round_up{coefficient=coefficient.checked_add(1).ok_or(NumericError::Overflow)?;}
        if negative{coefficient=-coefficient;}
        Self::from_scaled(ty,coefficient)
    }
    pub fn rescale_exact(self,target:DecimalType)->Result<Self,NumericError>{
        Self::from_scaled(target,rescale(self.coefficient,self.ty.scale,target.scale)?)
    }
    /// The caller binds the exact result type. Intermediate i128
    /// overflow or inexact rescaling is rejected, never rounded.
    pub fn arithmetic(self,rhs:Self,op:Arithmetic,target:DecimalType)->Result<Self,NumericError>{
        let n=match op{
            Arithmetic::Add|Arithmetic::Subtract=>{
                let a=rescale(self.coefficient,self.ty.scale,target.scale)?;
                let b=rescale(rhs.coefficient,rhs.ty.scale,target.scale)?;
                (if op==Arithmetic::Add{a.checked_add(b)}else{a.checked_sub(b)}).ok_or(NumericError::Overflow)?
            }
            Arithmetic::Multiply=>{
                let n=self.coefficient.checked_mul(rhs.coefficient).ok_or(NumericError::Overflow)?;
                rescale(n,self.ty.scale+rhs.ty.scale,target.scale)?
            }
        };
        Self::from_scaled(target,n)
    }
}
pub(crate) fn encode_decimal(t:DecimalType,text:&str)->Result<Vec<Option<i64>>,String>{
    let d=Decimal::parse_rounded(t,text).map_err(|e|format!("invalid DECIMAL literal: {e:?}"))?;
    if t.physical_lanes()==1{return Ok(vec![Some(d.coefficient() as i64)]);}
    let (h,l)=wide::split(LogicalType::HugeInt,Integer::Signed(d.coefficient())).expect("signed decimal");
    Ok(vec![Some(h),Some(l)])
}
pub(crate) fn decode_decimal(t:DecimalType,h:i64,l:Option<i64>)->Option<Decimal>{
    let n=if t.physical_lanes()==1{h as i128}else{wide::combine(LogicalType::HugeInt,h,l?)?.as_i128()?};
    Decimal::from_scaled(t,n).ok()
}
pub(crate) fn compare_decimal(a:Decimal,b:Decimal)->std::cmp::Ordering{
    use std::cmp::Ordering;
    let (x,y)=(a.coefficient(),b.coefficient());
    let (s,t)=(a.ty().scale(),b.ty().scale());
    if s==t{return x.cmp(&y);}
    if s>t{return compare_decimal(b,a).reverse();}
    match y.cmp(&0){
        Ordering::Equal=>return x.cmp(&0),_=>{}
    }
    match x.checked_mul(10i128.pow(u32::from(t-s))){
        Some(n)=>n.cmp(&y),
        None=>if x<0{Ordering::Less}else{Ordering::Greater},
    }
}
impl fmt::Display for Decimal{
    fn fmt(&self,f:&mut fmt::Formatter<'_>)->fmt::Result{
        let n=self.coefficient.unsigned_abs();
        if self.coefficient<0{f.write_str("-")?;}
        if self.ty.scale==0{return write!(f,"{n}");}
        let factor=10u128.pow(u32::from(self.ty.scale));
        write!(f,"{}.{:0width$}",n/factor,n%factor,width=usize::from(self.ty.scale))
    }
}

/// DECIMAL up to precision 18 reuses one existing column; wider
/// decimals reuse the joint signed HUGEINT coordinate pair.
#[derive(Clone)]
pub struct DecimalColumn{ty:DecimalType,lanes:Vec<Column>}
impl DecimalColumn{
    // Only the typed binder may construct this from already validated
    // input coordinates. Lanes remain immutable and share storage.
    pub(crate) fn from_bound_lanes(ty:DecimalType,lanes:Vec<Column>)->Result<Self,NumericError>{
        if lanes.len()!=ty.physical_lanes()||lanes.iter().any(|c|c.len()!=lanes[0].len()){
            return Err(NumericError::SchemaMismatch);
        }
        Ok(Self{ty,lanes})
    }
    pub fn from_scaled(ty:DecimalType,values:&[Option<i128>])->Result<Self,NumericError>{
        let mut high=Vec::with_capacity(values.len());let mut low=Vec::new();
        if ty.physical_lanes()==2{low.reserve(values.len());}
        for &value in values{
            if value.is_some_and(|n|!ty.accepts(n)){return Err(NumericError::Overflow);}
            if ty.physical_lanes()==1{high.push(value.map(|n|n as i64));}
            else{
                let pair=value.map(|n|wide::split(LogicalType::HugeInt,Integer::Signed(n)).expect("signed i128"));
                high.push(pair.map(|p|p.0));low.push(pair.map(|p|p.1));
            }
        }
        let mut lanes=vec![crate::representation::choose(high)];
        if ty.physical_lanes()==2{lanes.push(crate::representation::choose(low));}
        Ok(Self{ty,lanes})
    }
    pub fn ty(&self)->DecimalType{self.ty}
    pub fn len(&self)->usize{self.lanes[0].len()}
    pub fn is_empty(&self)->bool{self.len()==0}
    pub fn lanes(&self)->&[Column]{&self.lanes}
    pub fn get(&self,row:usize)->Option<Decimal>{
        let h=self.lanes[0].get(row)?;
        let coefficient=if self.lanes.len()==1{h as i128}else{
            wide::combine(LogicalType::HugeInt,h,self.lanes[1].get(row)?)?.as_i128()?
        };
        Some(Decimal{ty:self.ty,coefficient})
    }
    /// Predicate over a block containing these lanes starting at 0.
    /// The RHS must be exactly representable in the declared type.
    pub fn comparison(&self,op:Compare,rhs:Option<Decimal>)->Result<Predicate,NumericError>{
        let n=rhs.map(|v|v.rescale_exact(self.ty).map(|v|v.coefficient)).transpose()?;
        Ok(if self.lanes.len()==1{Predicate::Atom(Atom::Compare{column:0,op,value:n.map(|v|v as i64)})}
            else{wide::comparison(&[LogicalType::HugeInt],0,op,n.map(Integer::Signed))})
    }
    pub fn arithmetic(&self,rhs:&Self,op:Arithmetic,target:DecimalType)->Result<Self,NumericError>{
        if self.len()!=rhs.len(){return Err(NumericError::SchemaMismatch);}
        let direct=match op{
            Arithmetic::Add|Arithmetic::Subtract=>self.ty.scale==target.scale&&rhs.ty.scale==target.scale,
            Arithmetic::Multiply=>self.ty.scale+rhs.ty.scale==target.scale,
        };
        // Same-coordinate narrow arithmetic can preserve affine or
        // quadratic codecs. A certified range admits the result.
        if direct&&self.lanes.len()==1&&rhs.lanes.len()==1&&target.physical_lanes()==1{
            if let Ok(c)=self.lanes[0].arithmetic(&rhs.lanes[0],op){
                if c.range().map_or(true,|(lo,hi)|target.accepts(lo as i128)&&target.accepts(hi as i128)){
                    return Ok(Self{ty:target,lanes:vec![c]});
                }
            }
        }
        let values=(0..self.len()).map(|i|match(self.get(i),rhs.get(i)){
            (Some(a),Some(b))=>a.arithmetic(b,op,target).map(|v|Some(v.coefficient)),
            _=>Ok(None),
        }).collect::<Result<Vec<_>,_>>()?;
        Self::from_scaled(target,&values)
    }
}

/// Mergeable exact sufficient statistics for integer AVG. Neither
/// floating addition nor a history of input values is needed.
#[derive(Clone,Copy,Debug,Default,PartialEq,Eq)]
pub struct IntegerMean{sum:i128,count:u64}
impl IntegerMean{
    pub fn add(&mut self,v:Option<i128>)->Result<(),NumericError>{
        if let Some(v)=v{self.merge(Self{sum:v,count:1})?;}Ok(())
    }
    pub fn merge(&mut self,rhs:Self)->Result<(),NumericError>{
        let sum=self.sum.checked_add(rhs.sum).ok_or(NumericError::Overflow)?;
        let count=self.count.checked_add(rhs.count).ok_or(NumericError::Overflow)?;
        *self=Self{sum,count};Ok(())
    }
    pub fn exact(&self)->Option<(i128,u64)>{(self.count!=0).then_some((self.sum,self.count))}
    pub fn average(&self)->Option<f64>{self.exact().map(|(n,d)|rounded_ratio(n,d))}
}

// Exact denominator count * 10^scale may exceed u128. Four
// little-endian lanes are enough: denominator < 2^191, normalized
// numerator/remainder < 2^192. No arbitrary-precision dependency.
#[derive(Clone,Copy,PartialEq,Eq)]
struct RatioWord([u64;4]);
impl RatioWord{
    fn from_u128(n:u128)->Self{Self([n as u64,(n>>64) as u64,0,0])}
    fn cmp(&self,b:&Self)->std::cmp::Ordering{
        self.0.iter().rev().cmp(b.0.iter().rev())
    }
    fn mul_small(self,n:u64)->Self{
        let mut out=[0;4];let mut carry=0u128;
        for (slot,v) in out.iter_mut().zip(self.0){
            let t=v as u128*n as u128+carry;*slot=t as u64;carry=t>>64;
        }
        debug_assert_eq!(carry,0);Self(out)
    }
    fn add(self,b:Self)->Self{
        let mut out=[0;4];let mut carry=0u128;
        for i in 0..4{
            let sum=u128::from(self.0[i])+u128::from(b.0[i])+carry;
            out[i]=sum as u64;carry=sum>>64;
        }
        // A list contains at most 65536 coefficients, each below 10^38.
        debug_assert_eq!(carry,0);
        Self(out)
    }
    fn sub(self,b:Self)->Self{
        let mut out=[0;4];let mut borrow=false;
        for i in 0..4{
            let (v,a)=self.0[i].overflowing_sub(b.0[i]);
            let (v,c)=v.overflowing_sub(u64::from(borrow));out[i]=v;borrow=a||c;
        }
        debug_assert!(!borrow);Self(out)
    }
}
/// Round the exact coefficient/(count*10^scale) to binary64 once,
/// ties to even. The admitted nonzero range is entirely normal.
pub(crate) fn scaled_mean(coefficient:i128,count:u64,scale:u8)->Option<f64>{
    if count==0||scale>38{return None;}
    if coefficient==0{return Some(0.0);}
    if scale==0{return Some(rounded_ratio(coefficient,count));}
    let mut d=RatioWord::from_u128(count as u128);
    for _ in 0..scale{d=d.mul_small(10);}
    Some(rounded_words(coefficient,d))
}
/// Exact rational with a full-width JOIN multiplicity denominator.
pub(crate) fn wide_count_mean(coefficient:i128,count:u128)->Option<f64>{
    if count==0{return None;}
    if coefficient==0{return Some(0.0);}
    Some(rounded_words(coefficient,RatioWord::from_u128(count)))
}
fn rounded_words(coefficient:i128,d:RatioWord)->f64{
    rounded_magnitude(RatioWord::from_u128(coefficient.unsigned_abs()),coefficient<0,d)
}
fn rounded_magnitude(mut n:RatioWord,negative:bool,mut d:RatioWord)->f64{
    if n==RatioWord::from_u128(0){return 0.0;}
    let mut e=0i32;
    while n.cmp(&d).is_lt(){n=n.mul_small(2);e-=1;}
    loop{
        let next=d.mul_small(2);if n.cmp(&next).is_lt(){break;}
        d=next;e+=1;
    }
    let mut q=1u64;let mut r=n.sub(d);
    for _ in 0..52{
        r=r.mul_small(2);q<<=1;
        if !r.cmp(&d).is_lt(){r=r.sub(d);q|=1;}
    }
    let half=r.mul_small(2).cmp(&d);
    if half.is_gt()||(half.is_eq()&&q&1!=0){q+=1;}
    if q==1u64<<53{q>>=1;e+=1;}
    let sign=if negative{1u64<<63}else{0};
    f64::from_bits(sign|(((e+1023) as u64)<<52)|(q&0x000f_ffff_ffff_ffff))
}
// Exact bounded list accumulator. Separate positive and negative
// magnitudes avoid rejecting transient overflow before cancellation.
pub(crate) struct DecimalListAccumulator{
    positive:RatioWord,negative:RatioWord,count:u64,
}
impl DecimalListAccumulator{
    pub(crate) fn new()->Self{
        Self{positive:RatioWord::from_u128(0),negative:RatioWord::from_u128(0),count:0}
    }
    pub(crate) fn push(&mut self,n:i128){
        let v=RatioWord::from_u128(n.unsigned_abs());
        if n<0{self.negative=self.negative.add(v);}else{self.positive=self.positive.add(v);}
        self.count+=1;
    }
    fn magnitude(&self)->(RatioWord,bool){
        if self.positive.cmp(&self.negative).is_lt(){(self.negative.sub(self.positive),true)}
        else{(self.positive.sub(self.negative),false)}
    }
    pub(crate) fn sum(&self)->Result<Option<i128>,NumericError>{
        if self.count==0{return Ok(None);}
        let (m,negative)=self.magnitude();
        if !m.cmp(&RatioWord::from_u128(10u128.pow(38))).is_lt(){return Err(NumericError::Overflow);}
        let v=((u128::from(m.0[1])<<64)|u128::from(m.0[0])) as i128;
        Ok(Some(if negative{-v}else{v}))
    }
    pub(crate) fn mean(&self,scale:u8)->Option<f64>{
        if self.count==0||scale>38{return None;}
        let (m,negative)=self.magnitude();
        let mut d=RatioWord::from_u128(u128::from(self.count));
        for _ in 0..scale{d=d.mul_small(10);}
        Some(rounded_magnitude(m,negative,d))
    }
}

// Correct nearest-even rounding of the exact rational, not division
// of two independently rounded floats. Nonzero ratios in this domain
// are normal binary64 values (exponent -64 through 127).
fn rounded_ratio(n:i128,d:u64)->f64{
    if n==0{return 0.0;}
    let sign=if n<0{1u64<<63}else{0};
    let n=n.unsigned_abs();let d=u128::from(d);
    let mut e=(127-n.leading_zeros() as i32)-(127-d.leading_zeros() as i32);
    let below=if e>=0{n<d<<(e as u32)}else{(n<<((-e) as u32))<d};
    if below{e-=1;}
    let shift=52-e;
    let (a,b)=if shift>=0{(n<<(shift as u32),d)}else{(n,d<<((-shift) as u32))};
    let mut q=a/b;let r=a%b;
    if r>b-r||(r==b-r&&q&1!=0){q+=1;}
    if q==(1u128<<53){q>>=1;e+=1;}
    f64::from_bits(sign|(((e+1023) as u64)<<52)|(q as u64&0x000f_ffff_ffff_ffff))
}

#[cfg(test)]
mod tests{
    use super::*;
    use crate::predicate::{CacheLimit,PredicateBlock};
    fn limit()->CacheLimit{CacheLimit{entries:8,bitmap_bytes:4096}}
    #[test]
    fn float_sql_order_and_null_masks(){
        let values=[Some(f64::NEG_INFINITY),Some(-1.0),Some(-0.0),Some(0.0),Some(1.0),
            Some(f64::INFINITY),Some(f64::NAN),None];
        let c=FloatColumn::from_f64(&values);
        let mut b=PredicateBlock::from_columns(c.len(),vec![c.coordinates().clone()],limit()).unwrap();
        assert_eq!(double_key(-0.0),double_key(0.0));
        assert_eq!(double_key(-f64::NAN),double_key(f64::NAN));
        let m=b.evaluate(&c.comparison(0,Compare::Gt,Some(0.0))).unwrap();
        assert_eq!((m.true_count(),m.false_count(),m.unknown_count()),(3,4,1));
        assert_eq!(b.evaluate(&c.comparison(0,Compare::Eq,Some(f64::NAN))).unwrap().true_count(),1);
    }
    #[test]
    fn binary32_arithmetic_is_not_coordinate_arithmetic(){
        let a=FloatColumn::from_f32(&[Some(16_777_216.0),Some(f32::INFINITY),None]);
        let b=FloatColumn::from_f32(&[Some(1.0),Some(f32::NEG_INFINITY),Some(1.0)]);
        let c=a.arithmetic(&b,Arithmetic::Add).unwrap();
        assert_eq!(c.get(0),Some(16_777_216.0));assert!(c.get(1).unwrap().is_nan());assert_eq!(c.get(2),None);
    }
    #[test]
    fn decimal_parse_round_and_boundaries(){
        let t=DecimalType::new(4,2).unwrap();
        assert_eq!(Decimal::parse_exact(t,"-12.30").unwrap().coefficient(),-1230);
        assert_eq!(Decimal::parse_rounded(t,"-1.235").unwrap().to_string(),"-1.24");
        assert_eq!(Decimal::parse_exact(t,"1.001"),Err(NumericError::Inexact));
        assert_eq!(Decimal::parse_rounded(t,"99.995"),Err(NumericError::Overflow));
        let w=DecimalType::new(38,0).unwrap();
        assert_eq!(Decimal::parse_exact(w,"99999999999999999999999999999999999999").unwrap().coefficient(),10i128.pow(38)-1);
        assert!(DecimalType::new(39,0).is_err());
    }
    #[test]
    fn decimal_affine_addition_keeps_native_coordinates(){
        let t=DecimalType::new(12,2).unwrap();
        let a=DecimalColumn::from_scaled(t,&[Some(100),Some(200),Some(300),Some(400)]).unwrap();
        let b=DecimalColumn::from_scaled(t,&[Some(20);4]).unwrap();
        let c=a.arithmetic(&b,Arithmetic::Add,t).unwrap();
        assert_eq!(c.get(3).unwrap().to_string(),"4.20");
        assert_eq!(c.lanes()[0].affine_parameters(),Some((120,100)));
    }
    #[test]
    fn wide_decimal_comparison_preserves_joint_coordinates(){
        let t=DecimalType::new(38,2).unwrap();
        let n=1i128<<64;
        let c=DecimalColumn::from_scaled(t,&[Some(-n),Some(n),Some(n+1),None]).unwrap();
        let mut b=PredicateBlock::from_columns(c.len(),c.lanes().to_vec(),limit()).unwrap();
        let p=c.comparison(Compare::Gt,Some(Decimal::from_scaled(t,n).unwrap())).unwrap();
        let m=b.evaluate(&p).unwrap();
        assert_eq!((m.true_count(),m.false_count(),m.unknown_count()),(1,2,1));
    }
    #[test]
    fn exact_mean_merge_and_ties_even(){
        let mut a=IntegerMean::default();assert_eq!(a.average(),None);
        a.add(Some(1)).unwrap();a.add(None).unwrap();
        let mut b=IntegerMean::default();b.add(Some(2)).unwrap();a.merge(b).unwrap();
        assert_eq!(a.exact(),Some((3,2)));assert_eq!(a.average(),Some(1.5));
        assert_eq!(rounded_ratio((1i128<<53)+1,1),(1u64<<53) as f64);
        assert_eq!(rounded_ratio((1i128<<53)+3,1),((1u64<<53)+4) as f64);
        assert_eq!(rounded_ratio(i128::MIN,1),i128::MIN as f64);
        let mut c=IntegerMean{sum:i128::MAX,count:1};let before=c;
        assert_eq!(c.add(Some(1)),Err(NumericError::Overflow));assert_eq!(c,before);
    }
}


#[cfg(test)]
mod scaled_mean_tests{
    use super::*;
    #[test]
    fn rational_average_rounds_once(){
        assert_eq!(scaled_mean(0,0,38),None);
        assert_eq!(scaled_mean(15,2,1),Some(0.75));
        assert_eq!(scaled_mean(-15,2,1),Some(-0.75));
        assert_eq!(scaled_mean((1i128<<53)+1,1,0),Some((1u64<<53) as f64));
        assert_eq!(scaled_mean(1,1,38).unwrap().to_bits(),1e-38f64.to_bits());
        assert_eq!(scaled_mean(1,u64::MAX,38).unwrap().to_bits(),(5.421010862427522e-58f64).to_bits());
    }
}


#[cfg(test)]
mod wide_join_mean_tests{
    use super::*;
    #[test]
    fn u128_join_counts_are_not_narrowed(){
        assert_eq!(wide_count_mean(1,0),None);
        assert_eq!(wide_count_mean(1i128<<100,1u128<<99),Some(2.0));
        assert_eq!(wide_count_mean(-1,1u128<<80),Some(-2.0f64.powi(-80)));
        assert_eq!(wide_count_mean(i128::MIN,u128::MAX),Some(-0.5));
        assert_eq!(wide_count_mean(0,u128::MAX),Some(0.0));
    }
}

#[cfg(test)]
mod decimal_list_accumulator_tests{
    use super::*;
    #[test]
    fn exact_wide_sum_cancellation_and_mean(){
        let m=10i128.pow(38)-1;
        let mut a=DecimalListAccumulator::new();
        assert_eq!(a.sum(),Ok(None));assert_eq!(a.mean(0),None);
        for _ in 0..32768{a.push(m);}
        assert_eq!(a.sum(),Err(NumericError::Overflow));
        assert_eq!(a.mean(0),scaled_mean(m,1,0));
        for _ in 0..32767{a.push(-m);}
        a.push(-m+1);
        assert_eq!(a.sum(),Ok(Some(1)));
        assert_eq!(a.mean(38),scaled_mean(1,65536,38));
        let mut a=DecimalListAccumulator::new();
        a.push(-m);a.push(-m);a.push(m);a.push(m-1);
        assert_eq!(a.sum(),Ok(Some(-1)));assert_eq!(a.mean(2),Some(-0.0025));
    }
}


// Exact ceil(n * numerator / denominator) for a bounded list and
// fixed-point probability. The intermediate can exceed 128 bits.
pub(crate) fn quantile_decimal_rank(n:usize,numerator:u128,denominator:u128)->Option<usize>{
    if n==0||n>crate::list::MAX_ELEMENTS||denominator==0||numerator>denominator{return None;}
    let product=RatioWord::from_u128(numerator).mul_small(n as u64);
    let mut lo=0usize;let mut hi=n;
    while lo<hi{
        let mid=lo+(hi-lo)/2;
        let bound=RatioWord::from_u128(denominator).mul_small(mid as u64);
        if bound.cmp(&product).is_lt(){lo=mid+1;}else{hi=mid;}
    }
    Some(lo.saturating_sub(1))
}

// Interpolate exact coefficients with the binary64 fractional rank.
// The product is at most 181 bits; quotient/remainder separation
// rounds the final signed value toward zero, without a float cast.
pub(crate) fn quantile_interpolate_coeff(a:i128,b:i128,fraction:f64)->Option<i128>{
    if !fraction.is_finite()||!(0.0..=1.0).contains(&fraction){return None;}
    if a==b||fraction==0.0{return Some(a);}
    if fraction==1.0{return Some(b);}
    let bits=fraction.to_bits();
    let exp=((bits>>52)&0x7ff) as usize;
    let mantissa=(bits&0x000f_ffff_ffff_ffff)|if exp==0{0}else{1u64<<52};
    let shift=if exp==0{1074}else{1075-exp};
    let product=RatioWord::from_u128(a.abs_diff(b)).mul_small(mantissa);
    let mut quotient=0u128;let mut remainder=false;
    for bit in 0..256{
        if product.0[bit/64]&(1u64<<(bit%64))==0{continue;}
        if bit<shift{remainder=true;}
        else{
            if bit-shift>=128{return None;}
            quotient|=1u128<<(bit-shift);
        }
    }
    // Modular intermediate is safe: the mathematical interpolant
    // stays between two admitted signed endpoints.
    let mut v=if a<b{(a as u128).wrapping_add(quotient) as i128}
        else{(a as u128).wrapping_sub(quotient) as i128};
    if remainder{
        if a<b&&v<0{v=v.checked_add(1)?;}
        if a>b&&v>0{v=v.checked_sub(1)?;}
    }
    Some(v)
}
#[cfg(test)]
mod quantile_numeric_tests{
    use super::*;
    #[test]
    fn exact_probability_and_interpolation(){
        assert_eq!(quantile_decimal_rank(10,3,10),Some(2));
        assert_eq!(quantile_decimal_rank(10,3*10u128.pow(36),10u128.pow(37)),Some(2));
        assert_eq!(quantile_decimal_rank(65536,10u128.pow(38)-1,10u128.pow(38)),Some(65535));
        let m=10i128.pow(38)-1;
        assert_eq!(quantile_interpolate_coeff(-m,m,0.5),Some(0));
        assert_eq!(quantile_interpolate_coeff(m,-m,0.5),Some(0));
        for a in -16i128..=16{
            for b in -16i128..=16{
                for q in 0..=16{
                    assert_eq!(quantile_interpolate_coeff(a,b,q as f64/16.0),Some((a*(16-q)+b*q)/16));
                }
            }
        }
        assert_eq!(quantile_interpolate_coeff(-1,1,f64::from_bits(1)),Some(0));
        assert_eq!(quantile_interpolate_coeff(1,-1,f64::from_bits(1)),Some(0));
    }
}


/// Native mathematical scalar operations. Exact integer kernels do not
/// convert their operands through binary floating point.
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum MathFunction{
    Abs,Sign,Gcd,Lcm,Mod,Factorial,Round,RoundEven,Trunc,Ceil,Floor,
    Pow,Sqrt,Cbrt,Exp,Ln,Log2,Log10,Sin,Cos,Tan,Asin,Acos,Atan,Atan2,
    Sinh,Cosh,Tanh,Asinh,Acosh,Atanh,Cot,Degrees,Radians,Even,
    IsFinite,IsInf,IsNan,Signbit,
    Divide,IntDivide,Fdiv,Fmod,NextAfter,Pi,Gamma,Lgamma,Greatest,Least,BitCount,IntBit(crate::list::Function),
}
impl MathFunction{
    pub(crate) fn parse(s:&str)->Option<Self>{
        use MathFunction::*;
        Some(match s{
            "abs"=>Abs,"sign"=>Sign,"gcd"|"greatest_common_divisor"=>Gcd,
            "lcm"|"least_common_multiple"=>Lcm,"mod"=>Mod,"factorial"=>Factorial,
            "round"=>Round,"round_even"|"roundbankers"=>RoundEven,"trunc"=>Trunc,
            "ceil"|"ceiling"=>Ceil,"floor"=>Floor,
            "pow"|"power"=>Pow,"sqrt"=>Sqrt,"cbrt"=>Cbrt,"exp"=>Exp,
            "ln"=>Ln,"log2"=>Log2,"log"|"log10"=>Log10,
            "sin"=>Sin,"cos"=>Cos,"tan"=>Tan,"asin"=>Asin,"acos"=>Acos,"atan"=>Atan,"atan2"=>Atan2,
            "sinh"=>Sinh,"cosh"=>Cosh,"tanh"=>Tanh,"asinh"=>Asinh,"acosh"=>Acosh,"atanh"=>Atanh,
            "cot"=>Cot,"degrees"=>Degrees,"radians"=>Radians,"even"=>Even,
            "isfinite"=>IsFinite,"isinf"=>IsInf,"isnan"=>IsNan,"signbit"=>Signbit,
            "divide"=>IntDivide,"fdiv"=>Fdiv,"fmod"=>Fmod,"nextafter"=>NextAfter,
            "pi"=>Pi,"gamma"=>Gamma,"lgamma"=>Lgamma,"greatest"=>Greatest,"least"=>Least,
            _=>return None,
        })
    }
    pub(crate) fn name(self)->&'static str{
        use MathFunction::*;
        match self{
            Abs=>"abs",Sign=>"sign",Gcd=>"gcd",Lcm=>"lcm",Mod=>"mod",Factorial=>"factorial",
            Round=>"round",RoundEven=>"round_even",Trunc=>"trunc",Ceil=>"ceil",Floor=>"floor",
            Pow=>"pow",Sqrt=>"sqrt",Cbrt=>"cbrt",Exp=>"exp",Ln=>"ln",Log2=>"log2",Log10=>"log10",
            Sin=>"sin",Cos=>"cos",Tan=>"tan",Asin=>"asin",Acos=>"acos",Atan=>"atan",Atan2=>"atan2",
            Sinh=>"sinh",Cosh=>"cosh",Tanh=>"tanh",Asinh=>"asinh",Acosh=>"acosh",Atanh=>"atanh",
            Cot=>"cot",Degrees=>"degrees",Radians=>"radians",Even=>"even",
            IsFinite=>"isfinite",IsInf=>"isinf",IsNan=>"isnan",Signbit=>"signbit",
            Divide=>"/",IntDivide=>"divide",Fdiv=>"fdiv",Fmod=>"fmod",NextAfter=>"nextafter",
            Pi=>"pi",Gamma=>"gamma",Lgamma=>"lgamma",Greatest=>"greatest",Least=>"least",BitCount=>"bit_count",IntBit(op)=>op.name(),
        }
    }
    pub(crate) fn accepts_arity(self,n:usize)->bool{
        use MathFunction::*;
        match self{
            Gcd|Lcm|Mod|Pow|Atan2|RoundEven|Divide|IntDivide|Fdiv|Fmod|NextAfter=>n==2,
            IntBit(op)=>op.accepts_arity(n),
            Pi=>n==0,Greatest|Least=>(1..=32).contains(&n),
            Round=>(1..=2).contains(&n),_=>n==1,
        }
    }
    pub(crate) fn integer_only(self)->bool{matches!(self,Self::Gcd|Self::Lcm|Self::Mod|Self::Factorial)}
    pub(crate) fn classification(self)->bool{matches!(self,Self::IsFinite|Self::IsInf|Self::IsNan|Self::Signbit)}
    pub(crate) fn preserves_numeric(self)->bool{
        matches!(self,Self::Abs|Self::Sign|Self::Round|Self::RoundEven|Self::Trunc|Self::Ceil|Self::Floor)
    }
    pub(crate) fn float_value(self,x:f64,y:f64,places:i64)->Result<f64,NumericError>{
        use MathFunction::*;
        let value=match self{
            Abs=>x.abs(),Sign=>if x>0.0{1.0}else if x<0.0{-1.0}else{0.0},
            Ceil=>x.ceil(),Floor=>x.floor(),Trunc=>x.trunc(),
            Round|RoundEven=>round_float(x,places,self==RoundEven),
            Pow=>x.powf(y),Sqrt=>x.sqrt(),Cbrt=>x.cbrt(),Exp=>x.exp(),
            Divide|IntDivide=>return Ok(x/y),
            Fdiv=>return Ok((x/y).trunc()),
            Fmod|Mod=>return Ok(x%y),
            NextAfter=>return Ok(libm::nextafter(x,y)),
            Gamma=>return Ok(libm::tgamma(x)),Lgamma=>return Ok(libm::lgamma(x)),
            Pi=>std::f64::consts::PI,
            Ln=>x.ln(),Log2=>x.log2(),Log10=>x.log10(),
            Sin=>x.sin(),Cos=>x.cos(),Tan=>x.tan(),Asin=>x.asin(),Acos=>x.acos(),
            Atan=>x.atan(),Atan2=>x.atan2(y),Sinh=>x.sinh(),Cosh=>x.cosh(),Tanh=>x.tanh(),
            Asinh=>x.asinh(),Acosh=>x.acosh(),Atanh=>x.atanh(),
            Cot=>1.0/x.tan(),Degrees=>x.to_degrees(),Radians=>x.to_radians(),
            Even=>x.signum()*(x.abs()/2.0).ceil()*2.0,
            IsFinite=>if x.is_finite(){1.0}else{0.0},
            IsInf=>if x.is_infinite(){1.0}else{0.0},
            IsNan=>if x.is_nan(){1.0}else{0.0},
            Signbit=>if x.is_sign_negative(){1.0}else{0.0},
            _=>return Err(NumericError::InvalidType),
        };
        if (value.is_nan()&&!x.is_nan()&&(!matches!(self,Pow|Atan2)||!y.is_nan()))
            ||(matches!(self,Ln|Log2|Log10)&&x<=0.0)
            ||(self==Atanh&&x.abs()>=1.0){
            return Err(NumericError::InvalidLiteral);
        }
        Ok(value)
    }
}
fn round_float(x:f64,places:i64,even:bool)->f64{
    if !x.is_finite()||x==0.0{return x;}
    if places>308{return x;}
    if places< -308{return 0.0;}
    let factor=10f64.powi(places.unsigned_abs() as i32);
    let scaled=if places>=0{x*factor}else{x/factor};
    if !scaled.is_finite(){return x;}
    let r=if even{
        let lo=scaled.floor();let delta=scaled-lo;
        if delta>0.5||(delta==0.5&&lo%2.0!=0.0){lo+1.0}else{lo}
    }else{scaled.round()};
    if places>=0{r/factor}else{r*factor}
}
/// Exact fixed-point rounding: discard base-10 digits and return
/// the coefficient at the reduced scale.
pub(crate) fn rounded_coefficient(x:i128,drop:u32,f:MathFunction)->Option<i128>{
    use MathFunction::*;
    if drop==0{return Some(x);}
    if drop>38{return match f{Round|RoundEven|Trunc=>Some(0),_=>None};}
    let div=10i128.checked_pow(drop)?;
    let q=x/div;let rem=x%div;
    let sign=if x<0{-1}else{1};
    let adjust=match f{
        Round=>rem.unsigned_abs()>=(div/2) as u128,
        RoundEven=>rem.unsigned_abs()>(div/2) as u128||
            (rem.unsigned_abs()==(div/2) as u128&&q%2!=0),
        Ceil=>rem>0,Floor=>rem<0,Trunc=>false,_=>return None,
    };
    if adjust{q.checked_add(sign)}else{Some(q)}
}
fn gcd_magnitude(mut a:u128,mut b:u128)->u128{
    while b!=0{let r=a%b;a=b;b=r;}a
}
pub(crate) fn exact_math(f:MathFunction,a:i128,b:i128)->Option<i128>{
    use MathFunction::*;
    match f{
        Abs=>a.checked_abs(),Sign=>Some(a.signum()),
        Gcd=>i128::try_from(gcd_magnitude(a.unsigned_abs(),b.unsigned_abs())).ok(),
        Lcm=>{
            if a==0||b==0{return Some(0);}
            let a=a.unsigned_abs();let b=b.unsigned_abs();
            i128::try_from((a/gcd_magnitude(a,b)).checked_mul(b)?).ok()
        }
        Mod=>if b==0{None}else if b== -1{Some(0)}else{a.checked_rem(b)},
        IntDivide=>a.checked_div(b),
        Factorial=>{
            if !(0..=33).contains(&a){return None;}
            (1..=a).try_fold(1i128,|acc,i|acc.checked_mul(i))
        }
        _=>None,
    }
}
#[cfg(test)]
mod native_numeric_scalar_tests{
    use super::*;
    use MathFunction::*;
    #[test]
    fn exact_arithmetic_and_rounding(){
        assert_eq!(exact_math(Gcd,-84,30),Some(6));
        assert_eq!(exact_math(Lcm,-21,6),Some(42));
        assert_eq!(exact_math(Mod,-7,3),Some(-1));
        assert_eq!(exact_math(Abs,i128::MIN,0),None);
        assert_eq!(exact_math(Gcd,i128::MIN,0),None);
        assert_eq!(exact_math(Factorial,0,0),Some(1));
        assert_eq!(exact_math(Factorial,33,0),Some(8683317618811886495518194401280000000));
        assert_eq!(exact_math(Factorial,34,0),None);
        for (x,a,b) in [(25,3,2),(-25,-3,-2),(35,4,4),(-35,-4,-4)]{
            assert_eq!(rounded_coefficient(x,1,Round),Some(a));
            assert_eq!(rounded_coefficient(x,1,RoundEven),Some(b));
        }
        assert_eq!(rounded_coefficient(-123,2,Floor),Some(-2));
        assert_eq!(rounded_coefficient(-123,2,Ceil),Some(-1));
    }
    #[test]
    fn float_domains_and_classification(){
        assert_eq!(Sqrt.float_value(9.0,0.0,0),Ok(3.0));
        assert!(Sqrt.float_value(-1.0,0.0,0).is_err());
        assert!(Ln.float_value(0.0,0.0,0).is_err());
        assert_eq!(RoundEven.float_value(2.5,0.0,0),Ok(2.0));
        assert_eq!(Round.float_value(-2.5,0.0,0),Ok(-3.0));
        assert_eq!(IsNan.float_value(f64::NAN,0.0,0),Ok(1.0));
        assert_eq!(IsFinite.float_value(f64::INFINITY,0.0,0),Ok(0.0));
    }
}


#[cfg(test)]
mod extended_numeric_tests{
    use super::*;
    use MathFunction::*;
    #[test]
    fn exact_division_and_ieee_domains(){
        assert_eq!(exact_math(IntDivide,-7,3),Some(-2));
        assert_eq!(exact_math(IntDivide,i128::MIN,-1),None);
        assert_eq!(exact_math(IntDivide,1,0),None);
        assert_eq!(Divide.float_value(5.0,2.0,0),Ok(2.5));
        assert_eq!(Divide.float_value(1.0,0.0,0),Ok(f64::INFINITY));
        assert!(Divide.float_value(0.0,0.0,0).unwrap().is_nan());
        assert_eq!(Fdiv.float_value(-7.0,3.0,0),Ok(-2.0));
        assert_eq!(Fmod.float_value(-7.0,3.0,0),Ok(-1.0));
    }
    #[test]
    fn gamma_and_next_representable_values(){
        assert!((Gamma.float_value(5.5,0.0,0).unwrap()-52.34277778455352).abs()<1e-12);
        assert_eq!(Lgamma.float_value(2.0,0.0,0),Ok(0.0));
        assert_eq!(NextAfter.float_value(1.0,2.0,0).unwrap().to_bits(),1.0f64.to_bits()+1);
        assert_eq!(libm::nextafterf(1.0,2.0).to_bits(),1.0f32.to_bits()+1);
    }
}

/// Count set bits in the signed integer's fixed-width two's complement
/// representation, rather than in its mathematical magnitude.
pub(crate) fn signed_bit_count(value:i128,width:u32)->Option<u32>{
    Some(match width{
        8=>(i8::try_from(value).ok()? as u8).count_ones(),
        16=>(i16::try_from(value).ok()? as u16).count_ones(),
        32=>(i32::try_from(value).ok()? as u32).count_ones(),
        64=>(i64::try_from(value).ok()? as u64).count_ones(),
        128=>(value as u128).count_ones(),
        _=>return None,
    })
}

#[cfg(test)]
mod integer_bit_count_tests{
    use super::*;
    #[test]
    fn signed_width_is_not_magnitude(){
        for width in [8,16,32,64,128]{
            assert_eq!(signed_bit_count(-1,width),Some(width));
            assert_eq!(signed_bit_count(0,width),Some(0));
            assert_eq!(signed_bit_count(31,width),Some(5));
            assert_eq!(signed_bit_count(i128::MIN >> (128-width),width),Some(1));
        }
        assert_eq!(signed_bit_count(128,8),None);
    }
}

/// Fixed-width integer bit operations. All inputs have already been
/// converted to one logical integral type by the SQL binder.
pub(crate) fn integer_bit_op(
    op:crate::list::Function, ty:crate::types::LogicalType,
    left:crate::wide::Integer, right:Option<crate::wide::Integer>,
)->Option<crate::wide::Integer>{
    use crate::list::Function as F;
    use crate::types::LogicalType as T;
    use crate::wide::Integer as I;
    let (width,signed):(u32,bool)=match ty{
        T::TinyInt=>(8,true),T::SmallInt=>(16,true),T::Integer=>(32,true),T::BigInt=>(64,true),T::HugeInt=>(128,true),
        T::UTinyInt=>(8,false),T::USmallInt=>(16,false),T::UInteger=>(32,false),T::UBigInt=>(64,false),T::UHugeInt=>(128,false),
        _=>return None,
    };
    let mask=u128::MAX>>(128-width);
    let bits=|v:I|match v{I::Signed(n)=>n as u128,I::Unsigned(n)=>n};
    let a=bits(left)&mask;
    let b=right.map(|v|bits(v)&mask);
    let negative=|v:I|matches!(v,I::Signed(n) if n<0);
    let value=match op{
        F::BitwiseAnd=>a&b?,
        F::BitwiseOr=>a|b?,
        F::BitwiseXor=>a^b?,
        F::BitwiseNot=>!a&mask,
        F::BitShiftLeft=>{
            let shift=right?;
            if negative(left)||negative(shift){return None;}
            let n=shift.as_u128()?;
            if a==0{0}else{
                let max=if signed{mask>>1}else{mask};
                if n>=u128::from(width)||a>(max>>(n as u32)){return None;}
                a<<(n as u32)
            }
        }
        F::BitShiftRight=>{
            let shift=right?;
            if negative(shift)||shift.as_u128()?>=u128::from(width){0}
            else{
                let n=shift.as_u128()? as u32;
                if signed{(left.as_i128()?>>n) as u128 & mask}else{a>>n}
            }
        }
        _=>return None,
    };
    if signed{
        let shift=128-width;
        Some(I::Signed(((value<<shift) as i128)>>shift))
    }else{Some(I::Unsigned(value))}
}

#[cfg(test)]
mod integer_bit_operator_tests{
    use super::*;
    use crate::{list::Function as F,types::LogicalType as T,wide::Integer as I};
    #[test]
    fn exact_width_masks_and_checked_shifts(){
        let s=|v|I::Signed(v);
        let u=|v|I::Unsigned(v);
        assert_eq!(integer_bit_op(F::BitwiseNot,T::UTinyInt,u(0),None),Some(u(255)));
        assert_eq!(integer_bit_op(F::BitwiseNot,T::UHugeInt,u(0),None),Some(u(u128::MAX)));
        assert_eq!(integer_bit_op(F::BitwiseXor,T::HugeInt,s(i128::MIN),Some(s(-1))),Some(s(i128::MAX)));
        assert_eq!(integer_bit_op(F::BitShiftRight,T::TinyInt,s(-8),Some(s(2))),Some(s(-2)));
        assert_eq!(integer_bit_op(F::BitShiftRight,T::TinyInt,s(-8),Some(s(8))),Some(s(0)));
        assert_eq!(integer_bit_op(F::BitShiftRight,T::Integer,s(8),Some(s(-1))),Some(s(0)));
        assert_eq!(integer_bit_op(F::BitShiftLeft,T::HugeInt,s(1),Some(s(126))),Some(s(1i128<<126)));
        assert_eq!(integer_bit_op(F::BitShiftLeft,T::HugeInt,s(1),Some(s(127))),None);
        assert_eq!(integer_bit_op(F::BitShiftLeft,T::UHugeInt,u(1),Some(u(127))),Some(u(1u128<<127)));
        assert_eq!(integer_bit_op(F::BitShiftLeft,T::UHugeInt,u(2),Some(u(127))),None);
        assert_eq!(integer_bit_op(F::BitShiftLeft,T::BigInt,s(-1),Some(s(0))),None);
    }
}
