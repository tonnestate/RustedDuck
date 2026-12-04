//! Native packed bitstring value codec and integer range aggregation.
//! The wire format is RustedDuck's own: a big-endian u32 bit length,
//! followed by MSB-first bytes with zero-filled unused tail bits.
use std::cmp::Ordering;

const HEADER:usize=4;
pub const MAX_BITS:usize=(crate::text::MAX_BYTES-HEADER)*8;

fn payload_len(n:usize)->usize{n.div_ceil(8)}
fn checked_len(n:usize)->Result<usize,String>{
    if n==0{return Err("BITSTRING cannot be empty".into());}
    if n>MAX_BITS{return Err("BITSTRING byte limit".into());}
    Ok(HEADER+payload_len(n))
}
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct BitString{bytes:Vec<u8>}
impl BitString{
    pub fn zeroed(n:usize)->Result<Self,String>{
        let len=checked_len(n)?;
        let mut bytes=vec![0;len];
        bytes[..HEADER].copy_from_slice(&(n as u32).to_be_bytes());
        Ok(Self{bytes})
    }
    pub fn parse(text:&str)->Result<Self,String>{
        let mut result=Self::zeroed(text.len())?;
        for (i,c) in text.bytes().enumerate(){
            match c{
                b'0'=>{},
                b'1'=>result.set(i,true)?,
                _=>return Err("BITSTRING requires only 0 and 1".into()),
            }
        }
        Ok(result)
    }
    pub fn from_bytes(bytes:&[u8])->Result<Self,String>{
        validated_len(bytes)?;
        Ok(Self{bytes:bytes.to_vec()})
    }
    pub fn as_bytes(&self)->&[u8]{&self.bytes}
    pub fn into_bytes(self)->Vec<u8>{self.bytes}
    pub fn len(&self)->usize{
        u32::from_be_bytes(self.bytes[..HEADER].try_into().expect("validated bit length"))as usize
    }
    pub fn is_empty(&self)->bool{false}
    pub fn get(&self,i:usize)->Option<bool>{
        if i>=self.len(){return None;}
        Some(self.bytes[HEADER+i/8]&(0x80>>(i%8))!=0)
    }
    pub fn set(&mut self,i:usize,value:bool)->Result<(),String>{
        if i>=self.len(){return Err("BITSTRING index out of range".into());}
        let mask=0x80>>(i%8);
        let b=&mut self.bytes[HEADER+i/8];
        if value{*b|=mask;}else{*b&=!mask;}
        Ok(())
    }
    pub fn count_ones(&self)->usize{
        self.bytes[HEADER..].iter().map(|b|b.count_ones()as usize).sum()
    }
    pub fn to_text(&self)->String{
        (0..self.len()).map(|i|if self.get(i)==Some(true){'1'}else{'0'}).collect()
    }
    pub fn union(&mut self,other:&Self)->Result<(),String>{
        if self.len()!=other.len(){return Err("BITSTRING length mismatch".into());}
        for (a,b) in self.bytes[HEADER..].iter_mut().zip(&other.bytes[HEADER..]){*a|=*b;}
        Ok(())
    }
    /// Lexical order of logical bits, shorter equal prefixes first.
    /// The length prefix itself is not a logical ordering key.
    pub fn compare(&self,other:&Self)->Ordering{
        let n=self.len().min(other.len());
        let full=n/8;
        let cmp=self.bytes[HEADER..HEADER+full].cmp(&other.bytes[HEADER..HEADER+full]);
        if cmp!=Ordering::Equal{return cmp;}
        if n%8!=0{
            let mask=0xffu8<<(8-n%8);
            let cmp=(self.bytes[HEADER+full]&mask).cmp(&(other.bytes[HEADER+full]&mask));
            if cmp!=Ordering::Equal{return cmp;}
        }
        self.len().cmp(&other.len())
    }
}
fn validated_len(bytes:&[u8])->Result<usize,String>{
    let header=bytes.get(..HEADER).ok_or("truncated BITSTRING length")?;
    let n=u32::from_be_bytes(header.try_into().map_err(|_|"invalid BITSTRING length")?)as usize;
    if checked_len(n)?!=bytes.len(){return Err("invalid BITSTRING payload length".into());}
    if n%8!=0&&bytes[bytes.len()-1]&((1u8<<(8-n%8))-1)!=0{
        return Err("noncanonical BITSTRING padding".into());
    }
    Ok(n)
}
pub fn valid(bytes:&[u8])->bool{validated_len(bytes).is_ok()}

/// Closed integer interval bitmap. Bounds are carried in the aggregate
/// state and are not part of the resulting logical BITSTRING value.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct RangeBitmap{min:i64,max:i64,bits:Option<BitString>}
impl RangeBitmap{
    pub fn new(min:i64,max:i64)->Result<Self,String>{
        range_len(min,max)?;
        Ok(Self{min,max,bits:None})
    }
    pub fn insert(&mut self,value:Option<i64>)->Result<(),String>{
        let Some(v)=value else{return Ok(());};
        if v<self.min||v>self.max{return Err("value outside BITSTRING aggregate bounds".into());}
        let i=(i128::from(v)-i128::from(self.min))as usize;
        if self.bits.is_none(){self.bits=Some(BitString::zeroed(range_len(self.min,self.max)?)?);}
        self.bits.as_mut().expect("initialized").set(i,true)
    }
    pub fn merge(&mut self,other:&Self)->Result<(),String>{
        if (self.min,self.max)!=(other.min,other.max){return Err("BITSTRING aggregate bounds mismatch".into());}
        if let Some(bits)=&other.bits{
            if let Some(target)=&mut self.bits{target.union(bits)?;}else{self.bits=Some(bits.clone());}
        }
        Ok(())
    }
    pub fn finish(self)->Option<BitString>{self.bits}
}
fn range_len(min:i64,max:i64)->Result<usize,String>{
    let n=i128::from(max)-i128::from(min)+1;
    if n<=0||n>MAX_BITS as i128{return Err("invalid or excessive BITSTRING aggregate range".into());}
    Ok(n as usize)
}

// Stream the existing signed BIGINT cells. Validate the entire input
// before deriving bounds; no integer vector is materialized.
fn visit_bigint(t:crate::types::LogicalType,b:&[u8],mut visit:impl FnMut(i64)->Result<(),String>)->Result<(),String>{
    if !t.is_bigint_sequence()||!crate::list::valid_for(t,b){return Err("invalid BIGINT sequence".into());}
    for p in b.chunks_exact(9){
        if p[0]==1{continue;}
        let v=(u64::from_be_bytes(p[1..].try_into().map_err(|_|"invalid BIGINT cell")?)^(1u64<<63))as i64;
        visit(v)?;
    }
    Ok(())
}
/// With no explicit bounds, derive the interval from this sequence.
/// This is a native extension; DuckDB may instead require statistics.
pub fn aggregate_bigint(t:crate::types::LogicalType,b:&[u8],bounds:Option<(i64,i64)>)->Result<Option<BitString>,String>{
    let bounds=if let Some(bounds)=bounds{bounds}else{
        let mut extrema=None::<(i64,i64)>;
        visit_bigint(t,b,|v|{
            extrema=Some(match extrema{None=>(v,v),Some((a,z))=>(a.min(v),z.max(v))});
            Ok(())
        })?;
        let Some(bounds)=extrema else{return Ok(None);};
        bounds
    };
    let mut state=RangeBitmap::new(bounds.0,bounds.1)?;
    visit_bigint(t,b,|v|state.insert(Some(v)))?;
    Ok(state.finish())
}

#[cfg(test)]
mod tests{
    use super::*;
    use crate::types::LogicalType;
    #[test]
    fn exhaustive_codec_and_logical_order(){
        let mut values=Vec::new();
        for n in 1..=8usize{
            for x in 0..1usize<<n{
                let s=format!("{x:0n$b}");
                let v=BitString::parse(&s).unwrap();
                assert_eq!(v.to_text(),s);
                assert_eq!(v.as_bytes().len(),HEADER+payload_len(n));
                assert_eq!(v.count_ones(),x.count_ones()as usize);
                assert_eq!(BitString::from_bytes(v.as_bytes()),Ok(v.clone()));
                values.push((s,v));
            }
        }
        for (a,x) in &values{for (b,y) in &values{assert_eq!(x.compare(y),a.cmp(b));}}
        assert!(BitString::parse("").is_err());
        assert!(BitString::parse("10x").is_err());
        assert!(!valid(&[0,0,0,1,1]));
        assert!(!valid(&[0,0,0,8]));
        assert!(BitString::zeroed(MAX_BITS+1).is_err());
    }
    #[test]
    fn closed_range_membership_and_merge(){
        let t=LogicalType::BigIntList;
        let b=crate::list::encode(&[Some(-2),None,Some(0),Some(0),Some(3)]);
        assert_eq!(aggregate_bigint(t,&b,None).unwrap().unwrap().to_text(),"101001");
        assert_eq!(aggregate_bigint(t,&b,Some((-3,4))).unwrap().unwrap().to_text(),"01010010");
        assert!(aggregate_bigint(t,&b,Some((-1,3))).is_err());
        assert_eq!(aggregate_bigint(t,&[],None),Ok(None));
        assert_eq!(aggregate_bigint(t,&crate::list::encode(&[None]),Some((0,5))),Ok(None));
        assert!(RangeBitmap::new(i64::MIN,i64::MAX).is_err());
        assert!(RangeBitmap::new(1,0).is_err());
        let mut a=RangeBitmap::new(-2,3).unwrap();let mut b=RangeBitmap::new(-2,3).unwrap();
        a.insert(Some(-2)).unwrap();a.insert(Some(0)).unwrap();
        b.insert(Some(3)).unwrap();a.merge(&b).unwrap();
        assert_eq!(a.finish().unwrap().to_text(),"101001");
        for x in [i64::MIN,i64::MAX]{
            let b=crate::list::encode(&[Some(x)]);
            assert_eq!(aggregate_bigint(t,&b,None).unwrap().unwrap().to_text(),"1");
        }
    }
    #[test]
    fn exhaustive_small_range_aggregation(){
        let t=LogicalType::BigIntList;
        for mask in 0..256u32{
            let values=(0..8).filter(|i|mask&(1<<i)!=0).map(|i|Some(i as i64-4)).chain([None]).collect::<Vec<_>>();
            let b=crate::list::encode(&values);
            let v=aggregate_bigint(t,&b,Some((-4,3))).unwrap();
            let expected=(0..8).map(|i|if mask&(1<<i)!=0{'1'}else{'0'}).collect::<String>();
            assert_eq!(v.map(|v|v.to_text()),(mask!=0).then_some(expected));
        }
    }
}


/// Compare canonical encoded values without allocating a decoded copy.
pub(crate) fn compare_encoded(a:&[u8],b:&[u8])->Option<Ordering>{
    let na=validated_len(a).ok()?;let nb=validated_len(b).ok()?;
    let n=na.min(nb);let full=n/8;
    let cmp=a[HEADER..HEADER+full].cmp(&b[HEADER..HEADER+full]);
    if cmp!=Ordering::Equal{return Some(cmp);}
    if n%8!=0{
        let mask=0xffu8<<(8-n%8);
        let cmp=(a[HEADER+full]&mask).cmp(&(b[HEADER+full]&mask));
        if cmp!=Ordering::Equal{return Some(cmp);}
    }
    Some(na.cmp(&nb))
}
pub fn format_encoded(bytes:&[u8])->Result<String,String>{
    let n=validated_len(bytes)?;
    Ok((0..n).map(|i|if bytes[HEADER+i/8]&(0x80>>(i%8))!=0{'1'}else{'0'}).collect())
}


use crate::list::Function as F;
pub(crate) enum ScalarOutput{Number(i64),Bits(BitString)}
pub(crate) fn scalar_function(f:F)->bool{
    matches!(f,F::BitCount|F::BitLength|F::BitGet|F::BitSet|F::BitPosition|F::BitPad|F::BitwiseAnd|F::BitwiseOr|F::BitwiseXor|F::BitwiseNot|F::BitShiftLeft|F::BitShiftRight)
}
pub(crate) fn numeric_arg(f:F,i:usize)->bool{
    i>0&&matches!(f,F::BitGet|F::BitSet|F::BitPad|F::BitShiftLeft|F::BitShiftRight)
}
fn bit_at(b:&[u8],i:usize)->bool{b[HEADER+i/8]&(0x80>>(i%8))!=0}
fn clear_padding(b:&mut BitString){
    let n=b.len();
    if n%8!=0{let last=b.bytes.len()-1;b.bytes[last]&=0xffu8<<(8-n%8);}
}
fn shifted(a:&[u8],n:usize,shift:i64,left:bool)->Result<BitString,String>{
    if shift<0&&left{return Err("negative left shift".into());}
    let mut out=BitString::zeroed(n)?;
    if shift<0||shift as u64>=n as u64{return Ok(out);}
    let shift=shift as usize;
    let whole=shift/8;let rem=shift%8;
    let src=&a[HEADER..];let dst=&mut out.bytes[HEADER..];
    for (i,d) in dst.iter_mut().enumerate(){
        if left{
            let j=i+whole;
            *d=src.get(j).copied().unwrap_or(0)<<rem;
            if rem!=0{*d|=src.get(j+1).copied().unwrap_or(0)>>(8-rem);}
        }else if let Some(j)=i.checked_sub(whole){
            *d=src.get(j).copied().unwrap_or(0)>>rem;
            if rem!=0&&j>0{*d|=src[j-1]<<(8-rem);}
        }
    }
    clear_padding(&mut out);Ok(out)
}
fn position(needle:&[u8],hay:&[u8])->Result<i64,String>{
    let m=validated_len(needle)?;let n=validated_len(hay)?;
    if m>n{return Ok(0);}
    // Small patterns use a rolling machine-word window, no prefix allocation.
    if m<=64{
        let mask=if m==64{u64::MAX}else{(1u64<<m)-1};
        let mut target=0u64;for i in 0..m{target=(target<<1)|u64::from(bit_at(needle,i));}
        let mut window=0u64;
        for i in 0..n{
            window=((window<<1)|u64::from(bit_at(hay,i)))&mask;
            if i+1>=m&&window==target{return Ok((i+2-m)as i64);}
        }
        return Ok(0);
    }
    // KMP for long patterns; bound auxiliary allocation by the native
    // dictionary byte budget rather than silently falling back to O(n*m).
    if m>crate::text::MAX_BYTES/4{return Err("BIT_POSITION prefix table limit".into());}
    let mut prefix=vec![0u32;m];let mut k=0usize;
    for i in 1..m{
        let x=bit_at(needle,i);
        while k>0&&bit_at(needle,k)!=x{k=prefix[k-1]as usize;}
        if bit_at(needle,k)==x{k+=1;}
        prefix[i]=k as u32;
    }
    k=0;
    for i in 0..n{
        let x=bit_at(hay,i);
        while k>0&&bit_at(needle,k)!=x{k=prefix[k-1]as usize;}
        if bit_at(needle,k)==x{k+=1;}
        if k==m{return Ok((i+2-m)as i64);}
    }
    Ok(0)
}
pub(crate) fn scalar_apply(f:F,a:&[u8],b:Option<&[u8]>,x:Option<i64>,y:Option<i64>)->Result<ScalarOutput,String>{
    let n=validated_len(a)?;
    let number=|v:usize|Ok(ScalarOutput::Number(v as i64));
    let index=||->Result<usize,String>{
        let i=usize::try_from(x.ok_or("missing bit index")?).map_err(|_|"invalid bit index")?;
        if i>=n{return Err("bit index out of range".into());}
        Ok(i)
    };
    match f{
        F::BitCount=>number(a[HEADER..].iter().map(|b|b.count_ones()as usize).sum()),
        F::BitLength|F::Length=>number(n),
        F::BitOctetLength=>number(payload_len(n)),
        F::BitGet=>number(usize::from(bit_at(a,index()?))),
        F::BitSet=>{
            let value=match y{Some(0)=>false,Some(1)=>true,_=>return Err("bit must be 0 or 1".into())};
            let mut out=BitString::from_bytes(a)?;
            out.set(index()?,value)?;Ok(ScalarOutput::Bits(out))
        }
        F::BitPosition=>Ok(ScalarOutput::Number(position(a,b.ok_or("missing bitstring")?)?)),
        F::BitPad=>{
            let len=usize::try_from(x.ok_or("missing bit length")?).map_err(|_|"invalid bit length")?;
            if len<n{return Err("BITSTRING length must not shrink".into());}
            let mut out=BitString::zeroed(len)?;
            let shift=len-n;
            for i in 0..n{if bit_at(a,i){out.set(i+shift,true)?;}}
            Ok(ScalarOutput::Bits(out))
        }
        F::BitwiseAnd|F::BitwiseOr|F::BitwiseXor=>{
            let b=b.ok_or("missing bitstring")?;
            if validated_len(b)?!=n{return Err("BITSTRING length mismatch".into());}
            let mut out=BitString::from_bytes(a)?;
            for (v,w) in out.bytes[HEADER..].iter_mut().zip(&b[HEADER..]){
                *v=match f{F::BitwiseAnd=>*v&*w,F::BitwiseOr=>*v|*w,_=>*v^*w};
            }
            Ok(ScalarOutput::Bits(out))
        }
        F::BitwiseNot=>{
            let mut out=BitString::from_bytes(a)?;
            for v in &mut out.bytes[HEADER..]{*v=!*v;}
            clear_padding(&mut out);Ok(ScalarOutput::Bits(out))
        }
        F::BitShiftLeft|F::BitShiftRight=>Ok(ScalarOutput::Bits(shifted(a,n,x.ok_or("missing shift")?,f==F::BitShiftLeft)?)),
        _=>Err("invalid BITSTRING function".into()),
    }
}
#[cfg(test)]
mod scalar_bit_tests{
    use super::*;
    #[test]
    fn exhaustive_short_shifts_and_complement(){
        for n in 1..=8usize{
            for x in 0..1u64<<n{
                let b=BitString::parse(&format!("{x:0n$b}")).unwrap();
                let mask=(1u64<<n)-1;
                for shift in 0..=n+1{
                    for f in [F::BitShiftLeft,F::BitShiftRight]{
                        let ScalarOutput::Bits(v)=scalar_apply(f,b.as_bytes(),None,Some(shift as i64),None).unwrap()else{panic!("bits")};
                        let expected=if f==F::BitShiftLeft{(x<<shift)&mask}else{x>>shift};
                        assert_eq!(v.to_text(),format!("{expected:0n$b}"));
                        assert!(valid(v.as_bytes()));
                    }
                }
                let ScalarOutput::Bits(v)=scalar_apply(F::BitwiseNot,b.as_bytes(),None,None,None).unwrap()else{panic!("bits")};
                assert_eq!(v.to_text(),format!("{:0n$b}",mask^x));
            }
        }
    }
    #[test]
    fn search_across_byte_boundaries_and_long_patterns(){
        for n in 1..=8usize{
            for x in 0..1usize<<n{
                let hay=format!("{x:0n$b}");let h=BitString::parse(&hay).unwrap();
                for m in 1..=4usize{
                    for y in 0..1usize<<m{
                        let needle=format!("{y:0m$b}");let b=BitString::parse(&needle).unwrap();
                        assert_eq!(position(b.as_bytes(),h.as_bytes()).unwrap(),hay.find(&needle).map_or(0,|i|i as i64+1));
                    }
                }
            }
        }
        let needle=format!("{}1","0".repeat(90));let hay=format!("11{needle}00");
        assert_eq!(position(BitString::parse(&needle).unwrap().as_bytes(),BitString::parse(&hay).unwrap().as_bytes()),Ok(3));
    }
}
