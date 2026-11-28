//! Logical SQL domains supported by the native nullable i64 representation.
//! Storage tags are stable and independent of physical codecs.
use crate::predicate::{Column,PredicateError};

#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
#[repr(u8)]
pub enum LogicalType{BigInt=0,TinyInt=1,SmallInt=2,Integer=3,
    UTinyInt=4,USmallInt=5,UInteger=6,Boolean=7}
impl LogicalType{
    pub(crate) fn parse(s:&str)->Option<Self>{
        Some(match s{
            "bigint"|"int8"|"long"|"i64"=>Self::BigInt,
            "tinyint"|"int1"|"i8"=>Self::TinyInt,
            "smallint"|"int2"|"short"|"i16"=>Self::SmallInt,
            "integer"|"int"|"int4"|"signed"|"i32"=>Self::Integer,
            "utinyint"|"u8"=>Self::UTinyInt,"usmallint"|"u16"=>Self::USmallInt,
            "uinteger"|"u32"=>Self::UInteger,
            "boolean"|"bool"|"logical"=>Self::Boolean,_=>return None,
        })
    }
    pub(crate) fn from_tag(tag:u8)->Option<Self>{Some(match tag{
        0=>Self::BigInt,1=>Self::TinyInt,2=>Self::SmallInt,3=>Self::Integer,
        4=>Self::UTinyInt,5=>Self::USmallInt,6=>Self::UInteger,7=>Self::Boolean,
        _=>return None,
    })}
    pub fn bounds(self)->(i64,i64){match self{
        Self::BigInt=>(i64::MIN,i64::MAX),Self::TinyInt=>(-128,127),
        Self::SmallInt=>(-32768,32767),Self::Integer=>(i32::MIN as i64,i32::MAX as i64),
        Self::UTinyInt=>(0,255),Self::USmallInt=>(0,65535),
        Self::UInteger=>(0,u32::MAX as i64),Self::Boolean=>(0,1),
    }}
    pub(crate) fn accepts(self,range:Option<(i64,i64)>)->bool{
        let (lo,hi)=self.bounds();
        range.map_or(true,|(a,b)|a>=lo&&b<=hi)
    }
    // Outer None denotes a failed conversion; inner None denotes NULL.
    pub(crate) fn convert(self,v:Option<i64>)->Option<Option<i64>>{
        let Some(v)=v else{return Some(None);};
        if self==Self::Boolean{return Some(Some(if v==0{0}else{1}));}
        self.accepts(Some((v,v))).then_some(Some(v))
    }
    pub(crate) fn cast(self,c:&Column,try_cast:bool)->Result<Column,PredicateError>{
        // Certified range proves that all values already fit. Retain
        // the original immutable mathematical representation.
        if self.accepts(c.range()){return Ok(c.clone());}
        if self!=Self::Boolean && !try_cast{return Err(PredicateError::ArithmeticOverflow);}
        let values=(0..c.len()).map(|i|self.convert(c.get(i)).unwrap_or(None)).collect();
        Ok(crate::representation::choose(values))
    }
    pub(crate) fn signed(self)->bool{matches!(self,Self::TinyInt|Self::SmallInt|Self::Integer|Self::BigInt)}
    pub(crate) fn unsigned(self)->bool{matches!(self,Self::UTinyInt|Self::USmallInt|Self::UInteger)}
    pub(crate) fn common(self,other:Self)->Option<Self>{
        if self==Self::Boolean || other==Self::Boolean{return None;}
        if self==other{return Some(self);}
        if (self.signed()&&other.signed())||(self.unsigned()&&other.unsigned()){
            let (a,b)=self.bounds();let(c,d)=other.bounds();
            return Some(if a<=c&&b>=d{self}else{other});
        }
        // Mixed signed/unsigned overload resolution is not yet admitted.
        None
    }
}
