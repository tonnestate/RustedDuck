//! Logical SQL domains supported by the native nullable i64 representation.
//! Storage tags are stable and independent of physical codecs.
use crate::predicate::{Column,PredicateError,Atom,Compare};
use crate::expression::Arithmetic;
pub(crate) const UNSIGNED_BIAS:i128=1i128<<63;

#[derive(Clone,Copy,Debug,PartialEq,Eq,PartialOrd,Ord)]
#[repr(u8)]
pub enum LogicalType{BigInt=0,TinyInt=1,SmallInt=2,Integer=3,
    UTinyInt=4,USmallInt=5,UInteger=6,Boolean=7,UBigInt=8,HugeInt=9,UHugeInt=10,Varchar=11,Float=12,Double=13,Decimal(crate::numeric::DecimalType)=14,Date=15,Time=16,Timestamp=17,Interval=18,TimestampS=19,TimestampMs=20,TimestampNs=21,TimestampTz=22,TimeTz=23,Uuid=24,Blob=26,BigIntList=27,BigIntArray(u32)=28,TextList=29,TextArray(u32)=30,BoolList=31,BoolArray(u32)=32,FloatList=33,FloatArray(u32)=34,DoubleList=35,DoubleArray(u32)=36,DecimalList(crate::numeric::DecimalType)=37,DecimalArray(crate::numeric::DecimalType,u32)=38,BitString=39,Map(u16,u16)=40,UBigIntList=41,UBigIntArray(u32)=42,Nested(&'static [u8])=43}
impl LogicalType{
    pub(crate) fn parse(s:&str)->Option<Self>{
        Some(match s{
            "bigint"|"int8"|"long"|"i64"=>Self::BigInt,
            "tinyint"|"int1"|"i8"=>Self::TinyInt,
            "smallint"|"int2"|"short"|"i16"=>Self::SmallInt,
            "integer"|"int"|"int4"|"signed"|"i32"=>Self::Integer,
            "utinyint"|"u8"=>Self::UTinyInt,"usmallint"|"u16"=>Self::USmallInt,
            "uinteger"|"u32"|"uint32"=>Self::UInteger,
            "ubigint"|"uint64"|"u64"=>Self::UBigInt,
            "hugeint"|"int128"=>Self::HugeInt,"uhugeint"|"uint128"=>Self::UHugeInt,
            "varchar"|"text"|"string"=>Self::Varchar,
            "date"=>Self::Date,"time"=>Self::Time,"timestamp"|"datetime"=>Self::Timestamp,"interval"=>Self::Interval,
            "timestamp_s"=>Self::TimestampS,"timestamp_ms"=>Self::TimestampMs,"timestamp_ns"=>Self::TimestampNs,"timestamptz"=>Self::TimestampTz,"timetz"=>Self::TimeTz,"uuid"=>Self::Uuid,"blob"|"bytea"|"binary"|"varbinary"=>Self::Blob,
            "bit"|"bitstring"=>Self::BitString,
            "boolean"|"bool"|"logical"=>Self::Boolean,
            "float"|"float4"|"real"=>Self::Float,"double"|"float8"=>Self::Double,_=>return None,
        })
    }
    pub(crate) fn tag(self)->u8{match self{
        Self::BigInt=>0,Self::TinyInt=>1,Self::SmallInt=>2,Self::Integer=>3,
        Self::UTinyInt=>4,Self::USmallInt=>5,Self::UInteger=>6,Self::Boolean=>7,
        Self::UBigInt=>8,Self::HugeInt=>9,Self::UHugeInt=>10,Self::Varchar=>11,
        Self::Float=>12,Self::Double=>13,Self::Decimal(_)=>14,Self::Date=>15,Self::Time=>16,Self::Timestamp=>17,Self::Interval=>18,Self::TimestampS=>19,Self::TimestampMs=>20,Self::TimestampNs=>21,Self::TimestampTz=>22,Self::TimeTz=>23,Self::Uuid=>24,Self::Blob=>26,Self::BigIntList=>27,Self::BigIntArray(_)=>28,Self::TextList=>29,Self::TextArray(_)=>30,Self::BoolList=>31,Self::BoolArray(_)=>32,Self::FloatList=>33,Self::FloatArray(_)=>34,Self::DoubleList=>35,Self::DoubleArray(_)=>36,Self::DecimalList(_)=>37,Self::DecimalArray(_,_)=>38,Self::BitString=>39,Self::Map(_,_)=>40,Self::UBigIntList=>41,Self::UBigIntArray(_)=>42,Self::Nested(_)=>43,
    }}
    pub(crate) fn from_tag(tag:u8)->Option<Self>{Some(match tag{
        0=>Self::BigInt,1=>Self::TinyInt,2=>Self::SmallInt,3=>Self::Integer,
        4=>Self::UTinyInt,5=>Self::USmallInt,6=>Self::UInteger,7=>Self::Boolean,8=>Self::UBigInt,9=>Self::HugeInt,10=>Self::UHugeInt,11=>Self::Varchar,12=>Self::Float,13=>Self::Double,15=>Self::Date,16=>Self::Time,17=>Self::Timestamp,18=>Self::Interval,19=>Self::TimestampS,20=>Self::TimestampMs,21=>Self::TimestampNs,22=>Self::TimestampTz,23=>Self::TimeTz,24=>Self::Uuid,26=>Self::Blob,27=>Self::BigIntList,29=>Self::TextList,31=>Self::BoolList,33=>Self::FloatList,35=>Self::DoubleList,39=>Self::BitString,41=>Self::UBigIntList,
        _=>return None,
    })}
    /// Bounds of the physical signed coordinate, not the logical SQL domain.
    pub(crate) fn bounds(self)->(i64,i64){match self{
        Self::BigInt|Self::UBigInt|Self::HugeInt|Self::UHugeInt|Self::Uuid=>(i64::MIN,i64::MAX),Self::TinyInt=>(-128,127),
        Self::SmallInt=>(-32768,32767),Self::Integer|Self::Date=>(i32::MIN as i64,i32::MAX as i64),
        Self::UTinyInt=>(0,255),Self::USmallInt=>(0,65535),
        Self::UInteger=>(0,u32::MAX as i64),Self::Boolean=>(0,1),
        Self::Varchar|Self::Blob|Self::BitString|Self::Map(_,_)|Self::Nested(_)|Self::BigIntList|Self::BigIntArray(_)|Self::UBigIntList|Self::UBigIntArray(_)|Self::TextList|Self::TextArray(_)|Self::BoolList|Self::BoolArray(_)|Self::FloatList|Self::FloatArray(_)|Self::DoubleList|Self::DoubleArray(_)|Self::DecimalList(_)|Self::DecimalArray(_,_)=>(0,crate::text::MAX_ENTRIES as i64-1),
        Self::Time=>(0,crate::temporal::MICROS_PER_DAY),Self::TimeTz=>(0,crate::temporal::TIME_TZ_MAX_KEY),Self::Timestamp|Self::Interval|Self::TimestampS|Self::TimestampMs|Self::TimestampNs|Self::TimestampTz=>(i64::MIN,i64::MAX),
        Self::Float=>(crate::numeric::float_key(f32::NEG_INFINITY),crate::numeric::float_key(f32::NAN)),
        Self::Double=>(crate::numeric::double_key(f64::NEG_INFINITY),crate::numeric::double_key(f64::NAN)),
        Self::Decimal(t)=>if t.physical_lanes()==2{(i64::MIN,i64::MAX)}else{let n=10i64.pow(u32::from(t.width()))-1;(-n,n)},
    }}
    pub fn is_bigint_sequence(self)->bool{matches!(self,Self::BigIntList|Self::BigIntArray(_))}
    pub fn is_ubigint_sequence(self)->bool{matches!(self,Self::UBigIntList|Self::UBigIntArray(_))}
    pub fn is_text_sequence(self)->bool{matches!(self,Self::TextList|Self::TextArray(_))}
    pub fn is_bool_sequence(self)->bool{matches!(self,Self::BoolList|Self::BoolArray(_))}
    pub fn float_element(self)->Option<Self>{match self{Self::FloatList|Self::FloatArray(_)=>Some(Self::Float),Self::DoubleList|Self::DoubleArray(_)=>Some(Self::Double),_=>None}}
    pub fn decimal_element(self)->Option<crate::numeric::DecimalType>{match self{Self::DecimalList(d)|Self::DecimalArray(d,_)=>Some(d),_=>None}}
    // Scalar child descriptors preserve the Copy catalog ABI. Decimal
    // uses bit 15 plus precision and scale in two six-bit fields.
    pub(crate) fn map_child_code(self)->Option<u16>{
        match self{
            Self::Decimal(d)=>Some(0x8000|(u16::from(d.width())<<6)|u16::from(d.scale())),
            Self::BigInt|Self::UBigInt|Self::Varchar|Self::Boolean|Self::Float|Self::Double=>Some(u16::from(self.tag())),
            _=>None,
        }
    }
    pub(crate) fn map_child_from_code(code:u16)->Option<Self>{
        let ty=if code&0x8000!=0{
            if code&0x7000!=0{return None;}
            Self::Decimal(crate::numeric::DecimalType::new(((code>>6)&63)as u8,(code&63)as u8).ok()?)
        }else{Self::from_tag(u8::try_from(code).ok()?)?};
        (ty.map_child_code()==Some(code)).then_some(ty)
    }
    pub(crate) fn map_type(key:Self,value:Self)->Option<Self>{Some(Self::Map(key.map_child_code()?,value.map_child_code()?))}
    pub(crate) fn map_children(self)->Option<(Self,Self)>{
        let Self::Map(k,v)=self else{return None;};
        Some((Self::map_child_from_code(k)?,Self::map_child_from_code(v)?))
    }
    pub fn is_nested(self)->bool{matches!(self,Self::Nested(_))}
    pub fn is_map(self)->bool{matches!(self,Self::Map(..))}
    pub fn is_sequence(self)->bool{self.is_bigint_sequence()||self.is_ubigint_sequence()||self.is_text_sequence()||self.is_bool_sequence()||self.float_element().is_some()||self.decimal_element().is_some()}
    pub fn array_length(self)->Option<u32>{match self{Self::BigIntArray(n)|Self::UBigIntArray(n)|Self::TextArray(n)|Self::BoolArray(n)|Self::FloatArray(n)|Self::DoubleArray(n)|Self::DecimalArray(_,n)=>Some(n),_=>None}}
    pub fn is_temporal(self)->bool{matches!(self,Self::Date|Self::Time|Self::Timestamp|Self::Interval|Self::TimestampS|Self::TimestampMs|Self::TimestampNs|Self::TimestampTz|Self::TimeTz)}
    pub fn timestamp_units(self)->Option<i64>{match self{Self::TimestampS=>Some(1),Self::TimestampMs=>Some(1000),Self::Timestamp=>Some(1_000_000),Self::TimestampNs=>Some(1_000_000_000),_=>None}}
    pub fn is_float(self)->bool{matches!(self,Self::Float|Self::Double)}
    pub fn is_decimal(self)->bool{matches!(self,Self::Decimal(_))}
    pub fn is_wide(self)->bool{matches!(self,Self::HugeInt|Self::UHugeInt|Self::Interval|Self::Uuid)||matches!(self,Self::Decimal(t) if t.physical_lanes()==2)}
    pub fn logical_bounds(self)->Option<(i128,i128)>{
        match self {
            Self::UHugeInt|Self::Varchar|Self::Blob|Self::BitString|Self::Map(_,_)|Self::Nested(_)|Self::BigIntList|Self::BigIntArray(_)|Self::UBigIntList|Self::UBigIntArray(_)|Self::TextList|Self::TextArray(_)|Self::BoolList|Self::BoolArray(_)|Self::FloatList|Self::FloatArray(_)|Self::DoubleList|Self::DoubleArray(_)|Self::DecimalList(_)|Self::DecimalArray(_,_)|Self::Float|Self::Double|Self::Decimal(_)|Self::Date|Self::Time|Self::Timestamp|Self::Interval|Self::TimestampS|Self::TimestampMs|Self::TimestampNs|Self::TimestampTz|Self::TimeTz|Self::Uuid=>None,
            Self::HugeInt=>Some((i128::MIN,i128::MAX)),
            Self::UBigInt=>Some((0,u64::MAX as i128)),
            _=>{let (lo,hi)=self.bounds();Some((lo as i128,hi as i128))}
        }
    }
    pub(crate) fn decode(self,v:i64)->i128{
        if self==Self::UBigInt{v as i128+UNSIGNED_BIAS}else{v as i128}
    }
    pub(crate) fn accepts_literal(self,v:Option<i128>)->bool{
        if self.is_float()||self.is_decimal()||self.is_temporal()||matches!(self,Self::Uuid|Self::Blob|Self::BitString|Self::Map(_,_)|Self::Nested(_)|Self::BigIntList|Self::BigIntArray(_)|Self::UBigIntList|Self::UBigIntArray(_)|Self::TextList|Self::TextArray(_)|Self::BoolList|Self::BoolArray(_)|Self::FloatList|Self::FloatArray(_)|Self::DoubleList|Self::DoubleArray(_)|Self::DecimalList(_)|Self::DecimalArray(_,_)){return v.is_none();}
        v.map_or(true,|v|self.logical_bounds().map_or(v>=0,|(lo,hi)|lo<=v && v<=hi))
    }
    pub(crate) fn accepts(self,range:Option<(i64,i64)>)->bool{
        let (lo,hi)=self.bounds();
        range.map_or(true,|(a,b)|a>=lo&&b<=hi)
    }
    // Outer None denotes a failed conversion; inner None denotes NULL.
    pub(crate) fn convert(self,v:Option<i128>)->Option<Option<i64>>{
        if self.is_wide()||self.is_float()||self.is_decimal()||matches!(self,Self::Varchar|Self::Blob|Self::BitString|Self::Map(_,_)|Self::Nested(_)|Self::BigIntList|Self::BigIntArray(_)|Self::UBigIntList|Self::UBigIntArray(_)|Self::TextList|Self::TextArray(_)|Self::BoolList|Self::BoolArray(_)|Self::FloatList|Self::FloatArray(_)|Self::DoubleList|Self::DoubleArray(_)|Self::DecimalList(_)|Self::DecimalArray(_,_)|Self::Date|Self::Time|Self::Timestamp|Self::TimestampS|Self::TimestampMs|Self::TimestampNs|Self::TimestampTz|Self::TimeTz){return None;}
        let Some(v)=v else{return Some(None);};
        if self==Self::Boolean{return Some(Some(if v==0{0}else{1}));}
        if !self.accepts_literal(Some(v)){return None;}
        let physical=if self==Self::UBigInt{v-UNSIGNED_BIAS}else{v};
        i64::try_from(physical).ok().map(Some)
    }

    /// Convert a logical comparison into the native signed coordinate.
    /// Out-of-domain constants become uniform-on-valid comparisons,
    /// not two-valued constants: NULL remains UNKNOWN.
    pub(crate) fn comparison(self,column:usize,op:Compare,value:Option<i128>)->Atom{
        let Some(v)=value else{return Atom::Compare{column,op,value:None};};
        let (lo,hi)=if self==Self::UBigInt{self.logical_bounds().expect("u64 domain")}
            else{(i64::MIN as i128,i64::MAX as i128)};
        if v<lo || v>hi{
            let below=v<lo;
            let truth=match op{
                Compare::Eq=>false,Compare::Ne=>true,
                Compare::Lt|Compare::Le=>!below,
                Compare::Gt|Compare::Ge=>below,
            };
            return Atom::Compare{column,op:if truth{Compare::Ge}else{Compare::Lt},value:Some(i64::MIN)};
        }
        Atom::Compare{column,op,value:Some(if self==Self::UBigInt{(v-UNSIGNED_BIAS) as i64}else{v as i64})}
    }
    pub(crate) fn cast(self,c:&Column,try_cast:bool)->Result<Column,PredicateError>{
        if self.is_wide()||self.is_float()||self.is_decimal()||matches!(self,Self::Varchar|Self::Blob|Self::BitString|Self::Map(_,_)|Self::Nested(_)|Self::BigIntList|Self::BigIntArray(_)|Self::UBigIntList|Self::UBigIntArray(_)|Self::TextList|Self::TextArray(_)|Self::BoolList|Self::BoolArray(_)|Self::FloatList|Self::FloatArray(_)|Self::DoubleList|Self::DoubleArray(_)|Self::DecimalList(_)|Self::DecimalArray(_,_)|Self::Date|Self::Time|Self::Timestamp|Self::TimestampS|Self::TimestampMs|Self::TimestampNs|Self::TimestampTz|Self::TimeTz){return Err(PredicateError::SchemaWidth);}
        if self==Self::UBigInt{return self.cast_from(c,Self::BigInt,try_cast);}
        // Certified range proves that all values already fit. Retain
        // the original immutable mathematical representation.
        if self.accepts(c.range()){return Ok(c.clone());}
        if self!=Self::Boolean && !try_cast{return Err(PredicateError::ArithmeticOverflow);}
        let values=(0..c.len()).map(|i|self.convert(c.get(i).map(i128::from)).unwrap_or(None)).collect();
        Ok(crate::representation::choose(values))
    }
    pub(crate) fn cast_from(self,c:&Column,source:Self,try_cast:bool)->Result<Column,PredicateError>{
        if self.is_wide()||source.is_wide()||self.is_float()||source.is_float()||self.is_decimal()||source.is_decimal()||matches!(self,Self::Varchar|Self::Blob|Self::BitString|Self::Map(_,_)|Self::Nested(_)|Self::BigIntList|Self::BigIntArray(_)|Self::UBigIntList|Self::UBigIntArray(_)|Self::TextList|Self::TextArray(_)|Self::BoolList|Self::BoolArray(_)|Self::FloatList|Self::FloatArray(_)|Self::DoubleList|Self::DoubleArray(_)|Self::DecimalList(_)|Self::DecimalArray(_,_)|Self::Date|Self::Time|Self::Timestamp|Self::TimestampS|Self::TimestampMs|Self::TimestampNs|Self::TimestampTz|Self::TimeTz)||matches!(source,Self::Varchar|Self::Blob|Self::BitString|Self::Map(_,_)|Self::Nested(_)|Self::BigIntList|Self::BigIntArray(_)|Self::UBigIntList|Self::UBigIntArray(_)|Self::TextList|Self::TextArray(_)|Self::BoolList|Self::BoolArray(_)|Self::FloatList|Self::FloatArray(_)|Self::DoubleList|Self::DoubleArray(_)|Self::DecimalList(_)|Self::DecimalArray(_,_)|Self::Date|Self::Time|Self::Timestamp|Self::TimestampS|Self::TimestampMs|Self::TimestampNs|Self::TimestampTz|Self::TimeTz){return Err(PredicateError::SchemaWidth);}
        if self==source{return Ok(c.clone());}
        if source!=Self::UBigInt && self!=Self::UBigInt{return self.cast(c,try_cast);}
        if let Some((lo,hi))=c.range(){
            let admitted=self.accepts_literal(Some(source.decode(lo))) &&
                self.accepts_literal(Some(source.decode(hi)));
            if !admitted && self!=Self::Boolean && !try_cast{return Err(PredicateError::ArithmeticOverflow);}
            // Signed nonnegative -> unsigned is an exact i64 offset.
            if admitted && self==Self::UBigInt{
                return Column::offset_view(c,i64::MIN);
            }
        }
        let mut values=Vec::with_capacity(c.len());
        for i in 0..c.len(){
            let v=self.convert(c.get(i).map(|v|source.decode(v)));
            values.push(match v{Some(v)=>v,None if try_cast=>None,
                None=>return Err(PredicateError::ArithmeticOverflow)});
        }
        Ok(crate::representation::choose(values))
    }
    pub(crate) fn unsigned_binary(a:&Column,b:&Column,op:Arithmetic)->Result<Column,PredicateError>{
        if a.len()!=b.len(){return Err(PredicateError::ColumnLength);}
        let mut values=Vec::with_capacity(a.len());
        for row in 0..a.len(){
            let value=match (a.get(row),b.get(row)){
                (Some(a),Some(b))=>{
                    let a=Self::UBigInt.decode(a) as u64;
                    let b=Self::UBigInt.decode(b) as u64;
                    let v=match op{Arithmetic::Add=>a.checked_add(b),Arithmetic::Subtract=>a.checked_sub(b),
                        Arithmetic::Multiply=>a.checked_mul(b)}.ok_or(PredicateError::ArithmeticOverflow)?;
                    Self::UBigInt.convert(Some(v as i128)).expect("u64 fits")
                }
                _=>None,
            };
            values.push(value);
        }
        Ok(crate::representation::choose(values))
    }
    pub(crate) fn signed(self)->bool{matches!(self,Self::TinyInt|Self::SmallInt|Self::Integer|Self::BigInt)}
    pub(crate) fn unsigned(self)->bool{matches!(self,Self::UTinyInt|Self::USmallInt|Self::UInteger|Self::UBigInt)}
    pub(crate) fn common(self,other:Self)->Option<Self>{
        if self.is_wide()||other.is_wide()||self.is_float()||other.is_float()||self.is_decimal()||other.is_decimal()||matches!(self,Self::Varchar|Self::Blob|Self::BitString|Self::Map(_,_)|Self::Nested(_)|Self::BigIntList|Self::BigIntArray(_)|Self::UBigIntList|Self::UBigIntArray(_)|Self::TextList|Self::TextArray(_)|Self::BoolList|Self::BoolArray(_)|Self::FloatList|Self::FloatArray(_)|Self::DoubleList|Self::DoubleArray(_)|Self::DecimalList(_)|Self::DecimalArray(_,_)|Self::Date|Self::Time|Self::Timestamp|Self::TimestampS|Self::TimestampMs|Self::TimestampNs|Self::TimestampTz|Self::TimeTz)||matches!(other,Self::Varchar|Self::Blob|Self::BitString|Self::Map(_,_)|Self::Nested(_)|Self::BigIntList|Self::BigIntArray(_)|Self::UBigIntList|Self::UBigIntArray(_)|Self::TextList|Self::TextArray(_)|Self::BoolList|Self::BoolArray(_)|Self::FloatList|Self::FloatArray(_)|Self::DoubleList|Self::DoubleArray(_)|Self::DecimalList(_)|Self::DecimalArray(_,_)|Self::Date|Self::Time|Self::Timestamp|Self::TimestampS|Self::TimestampMs|Self::TimestampNs|Self::TimestampTz|Self::TimeTz)||self==Self::Boolean || other==Self::Boolean{return None;}
        if self==other{return Some(self);}
        if (self.signed()&&other.signed())||(self.unsigned()&&other.unsigned()){
            let (a,b)=self.logical_bounds()?;let(c,d)=other.logical_bounds()?;
            return Some(if a<=c&&b>=d{self}else{other});
        }
        // Mixed signed/unsigned overload resolution is not yet admitted.
        None
    }
}
