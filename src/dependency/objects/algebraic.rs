//! Exact finite-difference lanes for row-aligned persistent leaves.
//! Raw, constant, affine and quadratic representations are selected
//! independently for every coordinate and natural-weight lane.
//! All arithmetic is checked; unsupported signed differences fall
//! back to raw. No rounding, saturation or floating point is used.
pub(super) const MAGIC:&[u8;8]=b"RDSEGA01";
const MAX_ROWS:usize=256;
const MAX_ARITY:usize=32;
const RAW:u8=0;
const CONSTANT:u8=1;
const AFFINE:u8=2;
const QUADRATIC:u8=3;

fn delta(a:u128,b:u128)->Option<i128>{
    if b>=a{i128::try_from(b-a).ok()}else{i128::try_from(a-b).ok()?.checked_neg()}
}
fn step(a:u128,d:i128)->Option<u128>{
    if d>=0{a.checked_add(d as u128)}else{a.checked_sub(d.unsigned_abs())}
}
fn write_value(out:&mut Vec<u8>,v:u128,width:usize){
    out.extend_from_slice(&v.to_le_bytes()[..width]);
}
fn lane(values:&[u128],width:usize)->(Vec<u8>,u8){
    let mut raw=Vec::with_capacity(1+width*values.len());raw.push(RAW);
    for &v in values{write_value(&mut raw,v,width);}
    let Some(&first)=values.first()else{return(raw,RAW);};
    if values.iter().all(|&x|x==first)&&1+width<raw.len(){
        let mut out=vec![CONSTANT];write_value(&mut out,first,width);return(out,CONSTANT);
    }
    if values.len()<2{return(raw,RAW);}
    let Some(d)=delta(first,values[1])else{return(raw,RAW);};
    if 1+width+16<raw.len()&&values.windows(2).all(|p|delta(p[0],p[1])==Some(d)){
        let mut out=vec![AFFINE];write_value(&mut out,first,width);
        out.extend_from_slice(&d.to_le_bytes());return(out,AFFINE);
    }
    if values.len()<3||1+width+32>=raw.len(){return(raw,RAW);}
    let Some(dd)=delta(values[1],values[2]).and_then(|next|next.checked_sub(d))else{return(raw,RAW);};
    let mut expected=d;
    for (i,p) in values.windows(2).enumerate(){
        if delta(p[0],p[1])!=Some(expected){return(raw,RAW);}
        if i+2<values.len(){
            let Some(next)=expected.checked_add(dd)else{return(raw,RAW);};expected=next;
        }
    }
    let mut out=vec![QUADRATIC];write_value(&mut out,first,width);
    out.extend_from_slice(&d.to_le_bytes());out.extend_from_slice(&dd.to_le_bytes());(out,QUADRATIC)
}
fn dimensions(arity:usize,header:usize,n:usize)->Option<usize>{
    if arity>MAX_ARITY||n==0||n>MAX_ROWS||(header!=0&&header!=8+arity*4){return None;}
    Some(header+n*(arity*8+16))
}
/// Return only strictly smaller encodings, including typed leaf metadata.
pub(super) fn encode(bytes:&[u8],arity:usize,header:usize)->Option<(Vec<u8>,[usize;3])>{
    if arity>MAX_ARITY||header>bytes.len(){return None;}
    let stride=arity*8+16;
    let n=(bytes.len()-header)/stride;
    if dimensions(arity,header,n)?!=bytes.len(){return None;}
    let mut out=Vec::new();out.extend_from_slice(MAGIC);
    out.push(arity as u8);out.extend_from_slice(&(header as u16).to_le_bytes());
    out.extend_from_slice(&(n as u16).to_le_bytes());out.extend_from_slice(&bytes[..header]);
    let mut counts=[0usize;3];
    for column in 0..=arity{
        let width=if column==arity{16}else{8};
        let offset=column*8;
        let values=bytes[header..].chunks_exact(stride).map(|row|{
            let mut word=[0u8;16];word[..width].copy_from_slice(&row[offset..offset+width]);u128::from_le_bytes(word)
        }).collect::<Vec<_>>();
        let (encoded,mode)=lane(&values,width);
        if mode!=RAW{counts[(mode-1) as usize]+=1;}
        out.extend_from_slice(&encoded);
    }
    if out.len()>=bytes.len()+8{return None;}
    Some((out,counts))
}
struct Reader<'a>{bytes:&'a [u8],pos:usize}
impl<'a> Reader<'a>{
    fn take(&mut self,n:usize)->Option<&'a [u8]>{
        let end=self.pos.checked_add(n)?;let b=self.bytes.get(self.pos..end)?;self.pos=end;Some(b)
    }
    fn byte(&mut self)->Option<u8>{Some(self.take(1)?[0])}
    fn u16(&mut self)->Option<usize>{Some(u16::from_le_bytes(self.take(2)?.try_into().ok()?) as usize)}
    fn signed(&mut self)->Option<i128>{Some(i128::from_le_bytes(self.take(16)?.try_into().ok()?))}
    fn value(&mut self,width:usize)->Option<u128>{
        let mut b=[0u8;16];b[..width].copy_from_slice(self.take(width)?);Some(u128::from_le_bytes(b))
    }
}
/// Bounded exact reconstruction. No allocation based on an unvalidated
/// expanded size, and no arithmetic beyond the last requested term.
pub(super) fn decode(bytes:&[u8])->Option<Vec<u8>>{
    let mut r=Reader{bytes,pos:0};
    if r.take(8)?!=MAGIC{return None;}
    let arity=r.byte()? as usize;let header=r.u16()?;let n=r.u16()?;
    let size=dimensions(arity,header,n)?;
    if bytes.len()>=size+8{return None;}
    let stride=arity*8+16;
    let mut out=vec![0u8;size];out[..header].copy_from_slice(r.take(header)?);
    if header!=0&&u32::from_le_bytes(out[..4].try_into().ok()?) as usize!=arity{return None;}
    for column in 0..=arity{
        let width=if column==arity{16}else{8};
        let mode=r.byte()?;
        let (mut value,mut d,dd)=match mode{
            RAW=>(0,0,0),
            CONSTANT=>(r.value(width)?,0,0),
            AFFINE if n>=2=>(r.value(width)?,r.signed()?,0),
            QUADRATIC if n>=3=>(r.value(width)?,r.signed()?,r.signed()?),
            _=>return None,
        };
        for i in 0..n{
            if mode==RAW{value=r.value(width)?;}
            if width==8&&value>u64::MAX as u128||column==arity&&value==0{return None;}
            let offset=header+i*stride+column*8;
            out[offset..offset+width].copy_from_slice(&value.to_le_bytes()[..width]);
            if mode==AFFINE||mode==QUADRATIC{
                if i+1<n{value=step(value,d)?;}
                if mode==QUADRATIC&&i+2<n{d=d.checked_add(dd)?;}
            }
        }
    }
    if r.pos!=bytes.len(){return None;}
    Some(out)
}
// Read and validate a leaf's lane framing without allocating rows.
// Coordinates are skipped: the active checkpoint was already fully
// validated on open or produced by the trusted local writer.
pub(super) fn weight_lane(bytes:&[u8])->Option<(usize,usize,usize,&[u8],WeightLane<'_>)>{
    let mut r=Reader{bytes,pos:0};
    if r.take(8)?!=MAGIC{return None;}
    let arity=r.byte()? as usize;let header=r.u16()?;let n=r.u16()?;
    let size=dimensions(arity,header,n)?;
    if bytes.len()>=size+8{return None;}
    let prefix=r.take(header)?;
    for column in 0..=arity{
        let width=if column==arity{16}else{8};
        let mode=r.byte()?;
        let lane=match mode{
            RAW=>WeightLane::Raw(r.take(n*width)?),
            CONSTANT=>WeightLane::Polynomial(r.value(width)?,0,0),
            AFFINE if n>=2=>WeightLane::Polynomial(r.value(width)?,r.signed()?,0),
            QUADRATIC if n>=3=>WeightLane::Polynomial(r.value(width)?,r.signed()?,r.signed()?),
            _=>return None,
        };
        if column==arity{
            if r.pos!=bytes.len(){return None;}
            return Some((arity,n,size,prefix,lane));
        }
    }
    None
}
/// Certify a unary coordinate lane as consecutive ascending keys.
/// None inside the result means valid framing but an unsupported key
/// pattern; the caller can use the general exact in-memory merge.
pub(super) fn unary_run(bytes:&[u8])->Option<(Option<u64>,usize,usize,&[u8],WeightLane<'_>)>{
    let (arity,n,size,header,weights)=weight_lane(bytes)?;
    if arity!=1{return None;}
    let mut r=Reader{bytes,pos:13+header.len()};
    let first=match r.byte()?{
        RAW=>{
            let first=u64::try_from(r.value(8)?).ok()?;
            let mut consecutive=true;
            for i in 1..n{
                let key=u64::try_from(r.value(8)?).ok()?;
                if first.checked_add(i as u64)!=Some(key){consecutive=false;}
            }
            if consecutive{Some(first)}else{None}
        },
        CONSTANT=>{
            let first=u64::try_from(r.value(8)?).ok()?;
            (n==1).then_some(first)
        },
        AFFINE=>{
            let first=u64::try_from(r.value(8)?).ok()?;let d=r.signed()?;
            (d==1&&first.checked_add((n-1) as u64).is_some()).then_some(first)
        },
        QUADRATIC=>{
            let first=u64::try_from(r.value(8)?).ok()?;let d=r.signed()?;let dd=r.signed()?;
            (d==1&&dd==0&&first.checked_add((n-1) as u64).is_some()).then_some(first)
        },
        _=>return None,
    };
    Some((first,n,size,header,weights))
}
#[derive(Clone,Copy)]
pub(super) enum WeightLane<'a>{Raw(&'a [u8]),Polynomial(u128,i128,i128)}
/// Parse exactly three lanes of a rank-two leaf without reconstructing rows.
pub(super) fn matrix_lanes(bytes:&[u8])->Option<(usize,usize,&[u8],[WeightLane<'_>;3])>{
    let (arity,n,size,header,weights)=weight_lane(bytes)?;
    if arity!=2{return None;}
    let mut r=Reader{bytes,pos:13+header.len()};
    let mut lanes=[weights;3];
    for lane in &mut lanes[..2]{
        *lane=match r.byte()?{
            RAW=>WeightLane::Raw(r.take(n*8)?),
            CONSTANT=>WeightLane::Polynomial(r.value(8)?,0,0),
            AFFINE if n>=2=>WeightLane::Polynomial(r.value(8)?,r.signed()?,0),
            QUADRATIC if n>=3=>WeightLane::Polynomial(r.value(8)?,r.signed()?,r.signed()?),
            _=>return None,
        };
    }
    Some((n,size,header,lanes))
}
#[cfg(test)]
mod tests{
    use super::*;
    fn rows(n:usize,weight:impl Fn(usize)->u128)->Vec<u8>{
        let mut out=Vec::new();
        for i in 0..n{
            out.extend_from_slice(&(i as u64).to_le_bytes());
            out.extend_from_slice(&weight(i).to_le_bytes());
        }
        out
    }
    #[test]
    fn exact_modes_and_full_unsigned_domain(){
        for (f,mode) in [
            (rows(128,|_|u128::MAX),0usize),
            (rows(128,|i|u128::MAX-i as u128*3),1),
            (rows(128,|i|1+(i*i+3*i) as u128),2),
        ]{
            let (encoded,counts)=encode(&f,1,0).unwrap();
            assert!(counts[mode]>0);assert_eq!(decode(&encoded).unwrap(),f);
            for n in 0..encoded.len(){assert!(decode(&encoded[..n]).is_none());}
        }
        let mixed=rows(128,|i|if i%2==0{u128::MAX}else{1});
        let (e,_)=encode(&mixed,1,0).unwrap();
        assert_eq!(decode(&e).unwrap(),mixed);
    }
    #[test]
    fn malformed_modes_bounds_and_overflow(){
        let f=rows(128,|i|i as u128+1);
        let (mut e,_)=encode(&f,1,0).unwrap();
        e[8]=33;assert!(decode(&e).is_none());
        let (mut e,_)=encode(&f,1,0).unwrap();
        e[13]=99;assert!(decode(&e).is_none());
        let (mut e,_)=encode(&f,1,0).unwrap();
        // First coordinate lane is affine: overwrite start with max.
        e[14..22].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(decode(&e).is_none());
    }
}
