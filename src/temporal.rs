//! One ordered signed day coordinate per logical DATE.
use crate::predicate::{Atom,Compare,Predicate};
const EPOCH:i64=719468;
fn leap(y:i64)->bool{y%4==0&&(y%100!=0||y%400==0)}
fn month_days(y:i64,m:i64)->i64{
    match m{1|3|5|7|8|10|12=>31,4|6|9|11=>30,2=>if leap(y){29}else{28},_=>0}
}
// March-based 400-year cycles with Euclidean division for BC years.
fn coordinate(y:i64,m:i64,d:i64)->i64{
    let y=y-i64::from(m<=2);
    let era=y.div_euclid(400);let within=y.rem_euclid(400);
    let march=m+if m>2{-3}else{9};
    era*146097+within*365+within/4-within/100+(153*march+2)/5+d-1-EPOCH
}
pub fn parse_date(text:&str)->Result<i32,String>{
    let s=text.trim();
    if s.eq_ignore_ascii_case("infinity"){return Ok(i32::MAX);}
    if s.eq_ignore_ascii_case("-infinity"){return Ok(i32::MIN);}
    let (s,bc)=if let Some(s)=s.strip_suffix(" (BC)"){(s,true)}else{(s,false)};
    let mut parts=s.split('-');
    let parse=|part:Option<&str>|->Option<i64>{
        let p=part?;
        if p.is_empty()||p.len()>7||!p.bytes().all(|b|b.is_ascii_digit()){return None;}
        p.parse().ok()
    };
    let year=parse(parts.next()).ok_or("invalid DATE year")?;
    let month=parse(parts.next()).ok_or("invalid DATE month")?;
    let day=parse(parts.next()).ok_or("invalid DATE day")?;
    if parts.next().is_some()||year==0{return Err("invalid DATE".into());}
    let year=if bc{1-year}else{year};
    if day<1||day>month_days(year,month){return Err("invalid calendar DATE".into());}
    let n=i32::try_from(coordinate(year,month,day)).map_err(|_|"DATE out of range")?;
    if n==i32::MIN||n==i32::MAX{return Err("DATE out of range".into());}
    Ok(n)
}
fn civil_parts(days:i32)->(i64,i64,i64){
    let z=i64::from(days)+EPOCH;
    let era=z.div_euclid(146097);let doe=z.rem_euclid(146097);
    let yoe=(doe-doe/1460+doe/36524-doe/146096)/365;
    let y=yoe+era*400;let doy=doe-(365*yoe+yoe/4-yoe/100);
    let mp=(5*doy+2)/153;let d=doy-(153*mp+2)/5+1;
    let m=mp+if mp<10{3}else{-9};let y=y+i64::from(m<=2);
    (y,m,d)
}
pub fn format_date(days:i32)->String{
    if days==i32::MAX{return "infinity".into();}
    if days==i32::MIN{return "-infinity".into();}
    let (y,m,d)=civil_parts(days);
    if y<=0{format!("{:04}-{m:02}-{d:02} (BC)",1-y)}
    else{format!("{y:04}-{m:02}-{d:02}")}
}
pub const MICROS_PER_DAY:i64=86_400_000_000;
const MICROS_PER_SECOND:i64=1_000_000;
/// A civil time, with microsecond precision and the valid 24:00 endpoint.
/// Additional fractional digits are truncated, never parsed as floats.
pub fn parse_time(text:&str)->Result<i64,String>{
    let s=text.trim();
    let mut parts=s.split(':');
    let field=|s:Option<&str>|->Option<i64>{
        let s=s?;
        if s.is_empty()||s.len()>2||!s.bytes().all(|b|b.is_ascii_digit()){return None;}
        s.parse().ok()
    };
    let h=field(parts.next()).ok_or("invalid TIME hour")?;
    let m=field(parts.next()).ok_or("invalid TIME minute")?;
    let tail=parts.next().unwrap_or("0");
    if parts.next().is_some(){return Err("invalid TIME".into());}
    let (seconds,fraction)=tail.split_once('.').unwrap_or((tail,""));
    let sec=field(Some(seconds)).ok_or("invalid TIME second")?;
    if fraction.len()>256||!fraction.bytes().all(|b|b.is_ascii_digit())||tail.ends_with('.'){
        return Err("invalid TIME fraction".into());
    }
    let mut micros=0i64;
    for b in fraction.bytes().take(6){micros=micros*10+i64::from(b-b'0');}
    for _ in fraction.len().min(6)..6{micros*=10;}
    if h>24||m>=60||sec>60||(h==24&&(m!=0||sec!=0||fraction.bytes().any(|b|b!=b'0'))){
        return Err("TIME out of range".into());
    }
    let value=((h*60+m)*60+sec)*MICROS_PER_SECOND+micros;
    if value>MICROS_PER_DAY{return Err("TIME out of range".into());}
    Ok(value)
}
pub fn format_time(micros:i64)->String{
    let seconds=micros/MICROS_PER_SECOND;
    let fraction=micros%MICROS_PER_SECOND;
    let mut text=format!("{:02}:{:02}:{:02}",seconds/3600,(seconds/60)%60,seconds%60);
    if fraction!=0{
        let f=format!("{fraction:06}");
        text.push('.');text.push_str(f.trim_end_matches('0'));
    }
    text
}
pub fn date_to_timestamp(day:i32)->Result<i64,String>{
    if day==i32::MIN{return Ok(i64::MIN);}
    if day==i32::MAX{return Ok(i64::MAX);}
    let n=i64::from(day).checked_mul(MICROS_PER_DAY).ok_or("TIMESTAMP out of range")?;
    if n==i64::MIN||n==i64::MAX{return Err("TIMESTAMP out of range".into());}
    Ok(n)
}
pub fn parse_timestamp(text:&str)->Result<i64,String>{
    let s=text.trim();
    if let Ok(date)=parse_date(s){return date_to_timestamp(date);}
    let (s,bc)=if let Some(s)=s.strip_suffix(" (BC)"){(s,true)}else{(s,false)};
    let split=s.find(|c|c==' '||c=='T').ok_or("invalid TIMESTAMP")?;
    let date=if bc{format!("{} (BC)",&s[..split])}else{s[..split].to_owned()};
    let day=parse_date(&date)?;
    if day==i32::MIN||day==i32::MAX{return Err("invalid TIMESTAMP date".into());}
    let time=parse_time(s[split+1..].trim())?;
    // Use i128 for the intermediate to admit all representable instants
    // even when the midnight of the earliest day lies outside i64.
    let n=i64::try_from(i128::from(day)*i128::from(MICROS_PER_DAY)+i128::from(time))
        .map_err(|_|"TIMESTAMP out of range")?;
    if n==i64::MIN||n==i64::MAX{return Err("TIMESTAMP out of range".into());}
    Ok(n)
}
pub fn timestamp_to_date(n:i64)->i32{
    if n==i64::MIN{return i32::MIN;}
    if n==i64::MAX{return i32::MAX;}
    n.div_euclid(MICROS_PER_DAY) as i32
}
pub fn format_timestamp(n:i64)->String{
    if n==i64::MIN{return "-infinity".into();}
    if n==i64::MAX{return "infinity".into();}
    let date=format_date(timestamp_to_date(n));
    let time=format_time(n.rem_euclid(MICROS_PER_DAY));
    if let Some(date)=date.strip_suffix(" (BC)"){format!("{date} {time} (BC)")}
    else{format!("{date} {time}")}
}
pub(crate) fn parse_coordinate(t:crate::types::LogicalType,text:&str)->Result<i64,String>{
    use crate::types::LogicalType::*;
    match t{Date=>parse_date(text).map(i64::from),Time=>parse_time(text),Timestamp=>parse_timestamp(text),TimestampS|TimestampMs|TimestampNs=>parse_precise_timestamp(t,text),TimestampTz=>parse_timestamp_tz(text),TimeTz=>parse_time_tz(text),_=>Err("not a temporal type".into())}
}
pub(crate) fn temporal_predicate(t:crate::types::LogicalType,column:usize,op:Compare,text:&str)->Result<Predicate,String>{
    Ok(Predicate::Atom(Atom::Compare{column,op,value:Some(parse_coordinate(t,text)?)}))
}
pub(crate) fn cast_coordinate(source:crate::types::LogicalType,target:crate::types::LogicalType,n:i64)->Result<i64,String>{
    use crate::types::LogicalType::*;
    if source==TimeTz&&target==Time{return decode_time_tz(n).map(|(local,_)|local).ok_or("invalid TIMETZ coordinate".into());}
    if source==Time&&target==TimeTz{return encode_time_tz(n,0);}
    if source==TimestampTz||target==TimestampTz{
        let source=if source==TimestampTz{Timestamp}else{source};
        let target=if target==TimestampTz{Timestamp}else{target};
        if source==target{return Ok(n);}
        return cast_coordinate(source,target,n);
    }
    if source.timestamp_units().is_some()&&target.timestamp_units().is_some(){return rescale_timestamp(source,target,n);}
    if source==Date&&target.timestamp_units().is_some(){return rescale_timestamp(Timestamp,target,date_to_timestamp(i32::try_from(n).map_err(|_|"invalid DATE")?)?);}
    if source.timestamp_units().is_some()&&matches!(target,Date|Time)&&source!=Timestamp{return cast_coordinate(Timestamp,target,rescale_timestamp(source,Timestamp,n)?);}
    match (source,target){
        (Date,Timestamp)=>date_to_timestamp(i32::try_from(n).map_err(|_|"invalid DATE coordinate")?),
        (Timestamp,Date)=>Ok(i64::from(timestamp_to_date(n))),
        (Timestamp,Time) if n!=i64::MIN&&n!=i64::MAX=>Ok(n.rem_euclid(MICROS_PER_DAY)),
        _=>Err("unsupported temporal CAST".into()),
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn epoch_leap_centuries_and_extremes(){
        assert_eq!(parse_date("1970-01-01"),Ok(0));
        assert_eq!(parse_date("1969-12-31"),Ok(-1));
        assert_eq!(parse_date("2000-02-29"),Ok(11016));
        assert!(parse_date("1900-02-29").is_err());
        assert!(parse_date("2026-04-31").is_err());
        assert!(parse_date("0000-01-01").is_err());
        for day in [i32::MIN,i32::MIN+1,-719528,-719162,-1,0,1,11016,2932896,i32::MAX-1,i32::MAX]{
            assert_eq!(parse_date(&format_date(day)),Ok(day));
        }
    }
}

#[cfg(test)]
mod time_timestamp_tests{
    use super::*;
    #[test]
    fn exact_microseconds_and_day_boundaries(){
        assert_eq!(parse_time("12:34:56.123456789"),Ok(45_296_123_456));
        assert_eq!(parse_time("24:00:00"),Ok(MICROS_PER_DAY));
        assert!(parse_time("24:00:01").is_err());
        assert!(parse_time("12:60:00").is_err());
        assert_eq!(parse_timestamp("1969-12-31 23:59:59.999999"),Ok(-1));
        assert_eq!(parse_timestamp("1970-01-01 24:00:00"),Ok(MICROS_PER_DAY));
        assert_eq!(timestamp_to_date(-1),-1);
        for n in [i64::MIN,i64::MIN+1,-MICROS_PER_DAY,-1,0,1,MICROS_PER_DAY,i64::MAX-1,i64::MAX]{
            assert_eq!(parse_timestamp(&format_timestamp(n)),Ok(n));
        }
    }
}

use crate::expression::Arithmetic;
use crate::types::LogicalType;
pub(crate) fn binary_coordinate(op:Arithmetic,a:LogicalType,b:LogicalType,x:i64,y:i64)->Result<i64,String>{
    use LogicalType::*;
    let finite=|n:i64|n>i64::from(i32::MIN)&&n<i64::from(i32::MAX);
    let offset=|day:i64,delta:i64,subtract:bool|->Result<i64,String>{
        let delta=i64::from(i32::try_from(delta).map_err(|_|"DATE offset outside INTEGER range")?);
        if !finite(day){return Ok(day);}
        let result=if subtract{day-delta}else{day+delta};
        if !finite(result){return Err("DATE arithmetic out of range".into());}
        Ok(result)
    };
    let combine=|day:i64,time:i64|->Result<i64,String>{
        if day==i64::from(i32::MIN){return Ok(i64::MIN);}
        if day==i64::from(i32::MAX){return Ok(i64::MAX);}
        let result=i64::try_from(i128::from(day)*i128::from(MICROS_PER_DAY)+i128::from(time))
            .map_err(|_|"TIMESTAMP arithmetic out of range")?;
        if result==i64::MIN||result==i64::MAX{return Err("TIMESTAMP arithmetic out of range".into());}
        Ok(result)
    };
    match (op,a,b){
        (Arithmetic::Subtract,Date,Date)=>{
            if !finite(x)||!finite(y){return Err("DATE difference with infinity is not supported".into());}
            Ok(x-y)
        }
        (Arithmetic::Add,Date,Time)=>combine(x,y),
        (Arithmetic::Add,Time,Date)=>combine(y,x),
        (Arithmetic::Add,Date,_)=>offset(x,y,false),
        (Arithmetic::Add,_,Date)=>offset(y,x,false),
        (Arithmetic::Subtract,Date,_)=>offset(x,y,true),
        _=>Err("unsupported temporal operation".into()),
    }
}
/// An affine operation is safe without examining individual rows if all
/// source intervals are finite and all rectangle extrema fit the output.
pub(crate) fn affine_binary_certificate(op:Arithmetic,a:LogicalType,b:LogicalType,l:(i64,i64),r:(i64,i64),lp:(i64,i64),rp:(i64,i64))->Option<(i64,i64)>{
    use LogicalType::*;
    let finite=|t:LogicalType,(lo,hi):(i64,i64)|t!=Date||(lo>i64::from(i32::MIN)&&hi<i64::from(i32::MAX));
    if !finite(a,l)||!finite(b,r){return None;}
    for x in [l.0,l.1]{for y in [r.0,r.1]{binary_coordinate(op,a,b,x,y).ok()?;}}
    let base=binary_coordinate(op,a,b,lp.0,rp.0).ok()?;
    let step=match (op,a,b){
        (Arithmetic::Add,Date,Time)=>i128::from(lp.1)*i128::from(MICROS_PER_DAY)+i128::from(rp.1),
        (Arithmetic::Add,Time,Date)=>i128::from(lp.1)+i128::from(rp.1)*i128::from(MICROS_PER_DAY),
        (Arithmetic::Add,_,_)=>i128::from(lp.1)+i128::from(rp.1),
        (Arithmetic::Subtract,_,_)=>i128::from(lp.1)-i128::from(rp.1),
        _=>return None,
    };
    Some((base,i64::try_from(step).ok()?))
}
#[cfg(test)]
mod temporal_arithmetic_tests{
    use super::*;
    #[test]
    fn date_arithmetic_boundaries(){
        use LogicalType::*;
        assert_eq!(binary_coordinate(Arithmetic::Add,Date,Integer,11015,1),Ok(11016));
        assert_eq!(binary_coordinate(Arithmetic::Subtract,Date,Date,11016,11015),Ok(1));
        assert_eq!(binary_coordinate(Arithmetic::Add,Date,Time,-1,MICROS_PER_DAY-1),Ok(-1));
        assert!(binary_coordinate(Arithmetic::Add,Date,Integer,i64::from(i32::MAX)-1,1).is_err());
        assert_eq!(binary_coordinate(Arithmetic::Add,Date,Integer,i64::from(i32::MAX),1),Ok(i64::from(i32::MAX)));
        assert_eq!(affine_binary_certificate(Arithmetic::Add,Date,Integer,(0,99),(1,1),(0,1),(1,0)),Some((1,1)));
        assert_eq!(affine_binary_certificate(Arithmetic::Subtract,Date,Date,(0,99),(1,100),(0,1),(1,1)),Some((-1,0)));
    }
}

// Three independent components, stored losslessly in two signed lanes.
// No conversion of calendar months to fixed days in arithmetic.
#[derive(Clone,Copy,Debug,PartialEq,Eq,Hash)]
pub struct Interval{pub months:i32,pub days:i32,pub micros:i64}
impl Interval{
    pub fn lanes(self)->(i64,i64){
        ((i64::from(self.months)<<32)|i64::from(self.days as u32),self.micros)
    }
    pub fn from_lanes(h:i64,l:i64)->Self{
        Self{months:(h>>32) as i32,days:h as i32,micros:l}
    }
    pub fn parse(text:&str)->Result<Self,String>{
        let mut fields=text.split_whitespace();
        let mut m=0i128;let mut d=0i128;let mut u=0i128;
        let mut seen=false;
        while let Some(value)=fields.next(){
            seen=true;
            if value.contains(':'){
                let (negative,time)=if let Some(v)=value.strip_prefix('-'){(true,v)}
                    else{(false,value.strip_prefix('+').unwrap_or(value))};
                let n=i128::from(parse_time(time)?);
                u=u.checked_add(if negative{-n}else{n}).ok_or("INTERVAL overflow")?;
                continue;
            }
            let n=value.parse::<i128>().map_err(|_|"INTERVAL requires integer unit quantities")?;
            let unit=fields.next().ok_or("INTERVAL unit missing")?.to_ascii_lowercase();
            let (dst,factor)=match unit.as_str(){
                "year"|"years"=>(&mut m,12),
                "month"|"months"=>(&mut m,1),
                "week"|"weeks"=>(&mut d,7),
                "day"|"days"=>(&mut d,1),
                "hour"|"hours"=>(&mut u,3_600_000_000),
                "minute"|"minutes"=>(&mut u,60_000_000),
                "second"|"seconds"=>(&mut u,1_000_000),
                "millisecond"|"milliseconds"=>(&mut u,1000),
                "microsecond"|"microseconds"=>(&mut u,1),
                _=>return Err("unsupported INTERVAL unit".into()),
            };
            *dst=dst.checked_add(n.checked_mul(factor).ok_or("INTERVAL overflow")?).ok_or("INTERVAL overflow")?;
        }
        if !seen{return Err("empty INTERVAL".into());}
        Ok(Self{months:i32::try_from(m).map_err(|_|"INTERVAL months overflow")?,
            days:i32::try_from(d).map_err(|_|"INTERVAL days overflow")?,
            micros:i64::try_from(u).map_err(|_|"INTERVAL microseconds overflow")?})
    }
    pub fn format(self)->String{
        format!("{} months {} days {} microseconds",self.months,self.days,self.micros)
    }
    /// Normalize using DuckDB's 30-day comparison month, without
    /// changing the semantics of ordinary calendar arithmetic.
    pub(crate) fn normalized(self)->Result<Self,String>{
        let day=i128::from(MICROS_PER_DAY);
        let mut micros=i128::from(self.micros);
        let mut days=i128::from(self.days)+micros/day;
        micros%=day;
        let months=i128::from(self.months)+days/30;
        days%=30;
        let bounded_months=months.clamp(i128::from(i32::MIN),i128::from(i32::MAX));
        days+=(months-bounded_months)*30;
        let bounded_days=days.clamp(i128::from(i32::MIN),i128::from(i32::MAX));
        micros+=(days-bounded_days)*day;
        Ok(Self{months:bounded_months as i32,days:bounded_days as i32,
            micros:i64::try_from(micros).map_err(|_|"normalized INTERVAL overflow")?})
    }
    pub(crate) fn scale_integer(self,factor:i64)->Result<Self,String>{
        let small=i32::try_from(factor).map_err(|_|"INTERVAL scale overflow")?;
        Ok(Self{months:self.months.checked_mul(small).ok_or("INTERVAL month overflow")?,
            days:self.days.checked_mul(small).ok_or("INTERVAL day overflow")?,
            micros:self.micros.checked_mul(factor).ok_or("INTERVAL microsecond overflow")?})
    }
    pub(crate) fn scale_float(self,factor:f64)->Result<Self,String>{
        let component=|v:f64|->Result<i32,String>{
            if !v.is_finite()||v<i32::MIN as f64||v>i32::MAX as f64{return Err("INTERVAL scale overflow".into());}
            Ok(v.trunc() as i32)
        };
        let month_product=f64::from(self.months)*factor;
        let day_product=f64::from(self.days)*factor;
        let months=component(month_product)?;
        let mut days=component(day_product)?;
        let round=|x:f64|(x*1_000_000.0).round_ties_even()/1_000_000.0;
        let month_remainder=round((month_product-f64::from(months))*30.0);
        let day_remainder=component(month_remainder)?;
        let mut seconds=round((day_product-f64::from(days)+month_remainder-f64::from(day_remainder))*86_400.0);
        if seconds.abs()>=86_400.0{
            let carry=component(seconds/86_400.0)?;
            days=days.checked_add(carry).ok_or("INTERVAL day overflow")?;
            seconds-=f64::from(carry)*86_400.0;
        }
        days=days.checked_add(day_remainder).ok_or("INTERVAL day overflow")?;
        let micros=scaled_epoch_micros(self.micros as f64*factor+seconds*1_000_000.0,1.0)?;
        Ok(Self{months,days,micros})
    }
    pub fn arithmetic(self,rhs:Self,subtract:bool)->Option<Self>{
        Some(if subtract{Self{months:self.months.checked_sub(rhs.months)?,days:self.days.checked_sub(rhs.days)?,micros:self.micros.checked_sub(rhs.micros)?}}
            else{Self{months:self.months.checked_add(rhs.months)?,days:self.days.checked_add(rhs.days)?,micros:self.micros.checked_add(rhs.micros)?}})
    }
}
#[cfg(test)]
mod interval_tests{
    use super::*;
    #[test]
    fn exact_components_and_lane_roundtrip(){
        let a=Interval::parse("1 year -2 months 3 weeks -4 days 05:06:07.000008").unwrap();
        assert_eq!(a,Interval{months:10,days:17,micros:18_367_000_008});
        for a in [a,Interval{months:i32::MIN,days:i32::MAX,micros:i64::MIN},Interval{months:i32::MAX,days:i32::MIN,micros:i64::MAX}]{
            let (h,l)=a.lanes();assert_eq!(Interval::from_lanes(h,l),a);
            assert_eq!(Interval::parse(&a.format()).unwrap(),a);
        }
        assert!(Interval::parse("2147483648 months").is_err());
        assert!(Interval::parse("9223372036854775808 microseconds").is_err());
        assert!(Interval::parse("1 nonsense").is_err());
    }
}

// Calendar arithmetic deliberately applies months before days and micros.
// Month transport uses astronomical years and Euclidean division.
fn shift_months(day:i32,months:i32)->Result<i32,String>{
    if months==0{return Ok(day);}
    let(y,m,d)=civil_parts(day);
    let absolute=y*12+(m-1)+i64::from(months);
    let year=absolute.div_euclid(12);let month=absolute.rem_euclid(12)+1;
    let result=i32::try_from(coordinate(year,month,d.min(month_days(year,month))))
        .map_err(|_|"calendar month overflow")?;
    if result==i32::MIN||result==i32::MAX{return Err("calendar month overflow".into());}
    Ok(result)
}
impl Interval{
    pub fn checked_neg(self)->Option<Self>{
        Some(Self{months:self.months.checked_neg()?,days:self.days.checked_neg()?,micros:self.micros.checked_neg()?})
    }
}
/// DATE +/- INTERVAL produces TIMESTAMP. TIMESTAMP +/- INTERVAL
/// preserves local civil time, applying the Gregorian month clamp first.
pub(crate) fn apply_interval(ty:LogicalType,value:i64,interval:Interval,subtract:bool)->Result<i64,String>{
    let delta=if subtract{interval.checked_neg().ok_or("INTERVAL negation overflow")?}else{interval};
    let (day,time)=match ty{
        LogicalType::Date=>{
            let day=i32::try_from(value).map_err(|_|"invalid DATE")?;
            if day==i32::MIN{return Ok(i64::MIN);}
            if day==i32::MAX{return Ok(i64::MAX);}
            (day,0)
        }
        LogicalType::Timestamp=>{
            if value==i64::MIN||value==i64::MAX{return Ok(value);}
            (timestamp_to_date(value),value.rem_euclid(MICROS_PER_DAY))
        }
        _=>return Err("unsupported calendar INTERVAL operand".into()),
    };
    let shifted=shift_months(day,delta.months)?;
    let shifted=shifted.checked_add(delta.days).ok_or("calendar day overflow")?;
    let whole_days=i32::try_from(delta.micros/MICROS_PER_DAY).map_err(|_|"calendar microsecond overflow")?;
    let shifted=shifted.checked_add(whole_days).ok_or("calendar day overflow")?;
    if shifted==i32::MIN||shifted==i32::MAX{return Err("calendar day overflow".into());}
    let result=i128::from(shifted)*i128::from(MICROS_PER_DAY)+i128::from(time)+i128::from(delta.micros%MICROS_PER_DAY);
    let result=i64::try_from(result).map_err(|_|"TIMESTAMP overflow")?;
    if result==i64::MIN||result==i64::MAX{return Err("TIMESTAMP overflow".into());}
    Ok(result)
}
pub(crate) fn timestamp_difference(left:i64,right:i64)->Result<Interval,String>{
    if [left,right].iter().any(|&v|v==i64::MIN||v==i64::MAX){return Err("cannot subtract infinite timestamps".into());}
    let delta=i128::from(left)-i128::from(right);
    Ok(Interval{months:0,days:i32::try_from(delta/i128::from(MICROS_PER_DAY)).map_err(|_|"TIMESTAMP difference overflow")?,
        micros:(delta%i128::from(MICROS_PER_DAY)) as i64})
}
#[cfg(test)]
mod calendar_interval_tests{
    use super::*;
    fn interval(months:i32,days:i32,micros:i64)->Interval{Interval{months,days,micros}}
    #[test]
    fn month_clamps_and_negative_time(){
        let cases=[
            ("2000-01-31 12:00:00",interval(1,0,0),false,"2000-02-29 12:00:00"),
            ("1900-01-31 12:00:00",interval(1,0,0),false,"1900-02-28 12:00:00"),
            ("2000-03-31 00:00:00",interval(1,0,0),true,"2000-02-29 00:00:00"),
            ("2000-01-31 00:00:00",interval(1,1,-1),false,"2000-02-29 23:59:59.999999"),
            ("1970-01-01 00:00:00",interval(0,0,-1),false,"1969-12-31 23:59:59.999999"),
            ("0001-01-31 00:00:00",interval(-1,0,0),false,"0001-12-31 00:00:00 (BC)"),
        ];
        for (src,i,sub,expected) in cases{
            let v=apply_interval(LogicalType::Timestamp,parse_timestamp(src).unwrap(),i,sub).unwrap();
            assert_eq!(v,parse_timestamp(expected).unwrap());
        }
        assert_eq!(apply_interval(LogicalType::Date,i64::from(i32::MAX),interval(1,0,0),false),Ok(i64::MAX));
        assert!(apply_interval(LogicalType::Timestamp,i64::MAX-1,interval(0,0,1),false).is_err());
        assert!(apply_interval(LogicalType::Timestamp,0,interval(i32::MIN,0,0),true).is_err());
    }
    #[test]
    fn exact_timestamp_difference(){
        assert_eq!(timestamp_difference(-1,MICROS_PER_DAY),Ok(interval(0,-1,-1)));
        assert_eq!(timestamp_difference(MICROS_PER_DAY,-1),Ok(interval(0,1,1)));
        let v=timestamp_difference(i64::MAX-1,i64::MIN+1).unwrap();
        assert_eq!(i128::from(v.days)*i128::from(MICROS_PER_DAY)+i128::from(v.micros),i128::from(i64::MAX-1)-i128::from(i64::MIN+1));
        assert!(timestamp_difference(i64::MAX,0).is_err());
    }
}

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum Part{Year,IsoYear,Quarter,Month,Week,YearWeek,Day,DayOfYear,DayOfWeek,IsoDayOfWeek,Hour,Minute,Second,Millisecond,Microsecond,Nanosecond,Decade,Century,Millennium,Era,Timezone,TimezoneHour,TimezoneMinute}
impl Part{
    pub(crate) fn named_function(name:&str)->Option<&'static str>{
        Some(match name{
            "year"=>"year","isoyear"=>"isoyear","quarter"=>"quarter","month"=>"month",
            "week"|"weekofyear"=>"week","yearweek"=>"yearweek","day"|"dayofmonth"=>"day",
            "dayofyear"=>"doy","dayofweek"|"weekday"=>"dow","isodow"=>"isodow",
            "hour"=>"hour","minute"=>"minute","second"=>"second",
            "millisecond"=>"millisecond","microsecond"=>"microsecond","nanosecond"=>"nanosecond",
            "decade"=>"decade","century"=>"century","millennium"=>"millennium","era"=>"era",
            "timezone"=>"timezone","timezone_hour"=>"timezone_hour","timezone_minute"=>"timezone_minute",
            _=>return None,
        })
    }
    pub(crate) fn parse(text:&str)->Option<Self>{
        use Part::*;
        Some(match text.to_ascii_lowercase().as_str(){
            "year"|"years"|"y"|"yr"|"yrs"=>Year,"quarter"|"quarters"=>Quarter,"month"|"months"|"mon"|"mons"=>Month,
            "week"|"weeks"|"w"=>Week,"isoyear"=>IsoYear,"yearweek"=>YearWeek,
            "day"|"days"|"d"|"dayofmonth"=>Day,"doy"|"dayofyear"=>DayOfYear,
            "dow"|"dayofweek"|"weekday"=>DayOfWeek,"isodow"=>IsoDayOfWeek,
            "hour"|"hours"|"h"|"hr"|"hrs"=>Hour,"minute"|"minutes"|"m"|"min"|"mins"=>Minute,"second"|"seconds"|"s"|"sec"|"secs"=>Second,
            "millisecond"|"milliseconds"|"ms"|"msec"|"msecs"|"msecond"|"mseconds"=>Millisecond,
            "microsecond"|"microseconds"|"us"|"usec"|"usecs"|"usecond"|"useconds"=>Microsecond,
            "nanosecond"|"nanoseconds"=>Nanosecond,"decade"|"decades"|"dec"|"decs"=>Decade,"century"|"centuries"|"cent"|"c"=>Century,
            "millennium"|"millennia"|"millenniums"|"millenia"|"millenium"|"mil"|"mils"=>Millennium,"era"=>Era,"timezone"=>Timezone,
            "timezone_hour"=>TimezoneHour,"timezone_minute"=>TimezoneMinute,
            _=>return None,
        })
    }
    pub(crate) fn output_type(self,ty:LogicalType,truncate:bool)->Option<LogicalType>{
        use Part::*;
        let clock=matches!(self,Hour|Minute|Second|Millisecond|Microsecond|Nanosecond);
        let zone=matches!(self,Timezone|TimezoneHour|TimezoneMinute);
        if truncate{
            if matches!(self,Era|Timezone|TimezoneHour|TimezoneMinute|Nanosecond){return None;}
            if ty==LogicalType::Interval{return Some(LogicalType::Interval);}
            if ty==LogicalType::TimestampTz{return Some(LogicalType::TimestampTz);}
            if !matches!(ty,LogicalType::Date|LogicalType::Timestamp){return None;}
            return Some(LogicalType::Timestamp);
        }
        let supported=match ty{
            LogicalType::Date|LogicalType::Timestamp|LogicalType::TimestampTz|LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs=>true,
            LogicalType::Time=>clock,
            LogicalType::TimeTz=>clock||zone,
            LogicalType::Interval=>matches!(self,Year|Quarter|Month|Day|Decade|Century|Millennium)||clock,
            _=>false,
        };
        supported.then_some(LogicalType::BigInt)
    }
    pub(crate) fn truncate_interval(self,mut v:Interval)->Result<Interval,String>{
        use Part::*;
        let month_unit=match self{
            Millennium=>12000,Century=>1200,Decade=>120,Year|IsoYear=>12,Quarter=>3,Month=>1,_=>0,
        };
        if month_unit!=0{
            v.months=(v.months/month_unit)*month_unit;
            v.days=0;v.micros=0;
        }else{
            match self{
                Week|YearWeek=>{v.days=(v.days/7)*7;v.micros=0;}
                Day|DayOfYear|DayOfWeek|IsoDayOfWeek=>v.micros=0,
                Hour|Minute|Second|Millisecond|Microsecond=>{
                    let unit=i64::try_from(self.clock_unit().ok_or("invalid clock unit")?).map_err(|_|"invalid clock unit")?;
                    v.micros=(v.micros/unit)*unit;
                }
                _=>return Err("unsupported INTERVAL truncation".into()),
            }
        }
        Ok(v)
    }
    pub(crate) fn interval_part(self,v:Interval)->Result<i64,String>{
        use Part::*;
        let months=i64::from(v.months);
        let micros=v.micros;
        Ok(match self{
            Year=>months/12,Month=>months%12,Quarter=>(months%12)/3+1,
            Decade=>months/120,Century=>months/1200,Millennium=>months/12000,
            Day=>i64::from(v.days),Hour=>micros/3_600_000_000,
            Minute=>(micros%3_600_000_000)/60_000_000,
            Second=>(micros%60_000_000)/1_000_000,
            Millisecond=>(micros%60_000_000)/1000,Microsecond=>micros%60_000_000,
            Nanosecond=>(micros%60_000_000)*1000,
            _=>return Err("unsupported INTERVAL part".into()),
        })
    }
    pub(crate) fn evaluate(self,ty:LogicalType,v:i64,truncate:bool)->Result<Option<i64>,String>{
        use Part::*;
        if self.output_type(ty,truncate).is_none(){return Err("unsupported temporal part".into());}
        let infinite=(ty==LogicalType::Date&&(v==i64::from(i32::MIN)||v==i64::from(i32::MAX)))||
            ((ty.timestamp_units().is_some()||ty==LogicalType::TimestampTz)&&(v==i64::MIN||v==i64::MAX));
        if infinite{
            return if truncate{Ok(Some(if v<0{i64::MIN}else{i64::MAX}))}else{Ok(None)};
        }
        let mut extra_nanos=0;
        let mut zone_offset=0;
        let (day,time)=match ty{
            LogicalType::Date=>(i32::try_from(v).map_err(|_|"invalid DATE")?,0),
            LogicalType::Timestamp|LogicalType::TimestampTz=>(timestamp_to_date(v),v.rem_euclid(MICROS_PER_DAY)),
            LogicalType::TimestampS|LogicalType::TimestampMs|LogicalType::TimestampNs=>{
                let units=ty.timestamp_units().ok_or("invalid timestamp units")?;
                let day_units=86_400*units;
                let nanos=v.rem_euclid(day_units)*(1_000_000_000/units);
                extra_nanos=nanos%1000;
                (i32::try_from(v.div_euclid(day_units)).map_err(|_|"DATE out of range")?,nanos/1000)
            }
            LogicalType::Time=>(0,v),
            LogicalType::TimeTz=>{
                let (local,offset)=decode_time_tz(v).ok_or("invalid TIME_TZ")?;
                zone_offset=offset;
                (0,local)
            }
            _=>return Err("unsupported temporal input".into()),
        };
        let (y,m,d)=civil_parts(day);
        if truncate{
            let (new_day,new_time)=match self{
                Year=>(coordinate(y,1,1),0),
                Decade=>(coordinate((y/10)*10,1,1),0),
                Century=>(coordinate((y/100)*100,1,1),0),
                Millennium=>(coordinate((y/1000)*1000,1,1),0),
                IsoYear=>(iso_week_start(iso_week(day).0),0),
                Week|YearWeek=>(i64::from(day)-(i64::from(day)+3).rem_euclid(7),0),
                Quarter=>(coordinate(y,((m-1)/3)*3+1,1),0),
                Month=>(coordinate(y,m,1),0),
                Day|DayOfYear|DayOfWeek|IsoDayOfWeek=>(i64::from(day),0),
                Hour|Minute|Second|Millisecond|Microsecond=>{
                    let unit=match self{Hour=>3_600_000_000,Minute=>60_000_000,Second=>1_000_000,Millisecond=>1000,_=>1};
                    (i64::from(day),time.div_euclid(unit)*unit)
                }
                _=>return Err("unsupported DATE_TRUNC part".into()),
            };
            let n=i64::try_from(i128::from(new_day)*i128::from(MICROS_PER_DAY)+i128::from(new_time)).map_err(|_|"DATE_TRUNC overflow")?;
            if n==i64::MIN||n==i64::MAX{return Err("DATE_TRUNC overflow".into());}
            return Ok(Some(n));
        }
        Ok(Some(match self{
            Year=>y,IsoYear=>iso_week(day).0,Week=>iso_week(day).1,YearWeek=>{let(y,w)=iso_week(day);y*100+w},Quarter=>(m-1)/3+1,Month=>m,Day=>d,
            DayOfYear=>i64::from(day)-coordinate(y,1,1)+1,
            DayOfWeek=>(i64::from(day)+4).rem_euclid(7),
            IsoDayOfWeek=>(i64::from(day)+3).rem_euclid(7)+1,
            Hour=>time/3_600_000_000,Minute=>(time/60_000_000)%60,
            Second=>(time/1_000_000)%60,Millisecond=>(time/1000)%60_000,
            Microsecond=>time%60_000_000,
            Nanosecond=>(time%60_000_000)*1000+extra_nanos,
            Decade=>y/10,Century=>if y>0{(y-1)/100+1}else{y/100-1},
            Millennium=>if y>0{(y-1)/1000+1}else{y/1000-1},Era=>i64::from(y>0),
            Timezone=>zone_offset,TimezoneHour=>zone_offset/3600,TimezoneMinute=>(zone_offset%3600)/60,
        }))
    }
}
#[cfg(test)]
mod part_tests{
    use super::*;
    #[test]
    fn exact_calendar_parts_and_truncation(){
        let t=parse_timestamp("2000-02-29 12:34:56.123456").unwrap();
        assert_eq!(Part::DayOfYear.evaluate(LogicalType::Timestamp,t,false),Ok(Some(60)));
        assert_eq!(Part::IsoDayOfWeek.evaluate(LogicalType::Timestamp,t,false),Ok(Some(2)));
        assert_eq!(Part::Microsecond.evaluate(LogicalType::Timestamp,t,false),Ok(Some(56_123_456)));
        assert_eq!(Part::Month.evaluate(LogicalType::Timestamp,t,true),Ok(Some(parse_timestamp("2000-02-01").unwrap())));
        assert_eq!(Part::Hour.evaluate(LogicalType::Timestamp,-1,true),Ok(Some(-3_600_000_000)));
        assert_eq!(Part::Year.evaluate(LogicalType::Date,i64::from(i32::MAX),false),Ok(None));
    }
}

// ISO week 1 contains January 4. Use signed day coordinates throughout;
// the boundary of an ISO year may lie in the preceding Gregorian year.
fn iso_week_start(year:i64)->i64{
    let jan4=coordinate(year,1,4);
    jan4-(jan4+3).rem_euclid(7)
}
fn iso_week(day:i32)->(i64,i64){
    let (year,_,_)=civil_parts(day);
    let day=i64::from(day);
    let year=if day<iso_week_start(year){year-1}else if day>=iso_week_start(year+1){year+1}else{year};
    (year,(day-iso_week_start(year))/7+1)
}
impl Part{
    fn clock_unit(self)->Option<i128>{
        use Part::*;
        Some(match self{Hour=>3_600_000_000,Minute=>60_000_000,Second=>1_000_000,Millisecond=>1000,Microsecond=>1,_=>return None})
    }
    pub(crate) fn parse_difference(text:&str)->Option<Self>{
        match text.to_ascii_lowercase().as_str(){
            "epoch"=>Some(Self::Second),
            "julian"=>Some(Self::Day),
            _=>Self::parse(text),
        }
    }
    pub(crate) fn supports_difference(self,ty:LogicalType,_complete:bool)->bool{
        if matches!(self,Self::Nanosecond|Self::Era|Self::Timezone|Self::TimezoneHour|Self::TimezoneMinute){return false;}
        if ty==LogicalType::Time{return self.clock_unit().is_some();}
        matches!(ty,LogicalType::Date|LogicalType::Timestamp|LogicalType::TimestampTz)
    }
    /// Difference of calendar coordinates vs complete elapsed units.
    /// i128 intermediates cover the full admitted DATE domain.
    pub(crate) fn difference(self,ty:LogicalType,start:i64,end:i64,complete:bool)->Result<Option<i64>,String>{
        use Part::*;
        if !self.supports_difference(ty,complete){return Err("unsupported temporal difference".into());}
        let infinity=|v:i64|match ty{
            LogicalType::Date=>v==i64::from(i32::MIN)||v==i64::from(i32::MAX),
            LogicalType::Timestamp|LogicalType::TimestampTz=>v==i64::MIN||v==i64::MAX,
            _=>false,
        };
        if infinity(start)||infinity(end){return Ok(None);}
        let as_micros=|v:i64|if ty==LogicalType::Date{i128::from(v)*i128::from(MICROS_PER_DAY)}else{i128::from(v)};
        let (a,b)=(as_micros(start),as_micros(end));
        if let Some(unit)=self.clock_unit(){
            let result=if complete{(b-a)/unit}else{b.div_euclid(unit)-a.div_euclid(unit)};
            return i64::try_from(result).map(Some).map_err(|_|"temporal difference overflow".into());
        }
        let day=|v:i128|->Result<i32,String>{i32::try_from(v.div_euclid(i128::from(MICROS_PER_DAY))).map_err(|_|"invalid day coordinate".into())};
        let (ad,bd)=(day(a)?,day(b)?);
        let (ay,am,aa)=civil_parts(ad);
        let (by,bm,bb)=civil_parts(bd);
        let months=(by-ay)*12+bm-am;
        let result=if complete{
            match self{
                Year|IsoYear|Quarter|Month|Decade|Century|Millennium=>{
                    // Compute positive complete months, then restore sign.
                    if a>b{return self.difference(ty,end,start,true).map(|n|n.map(|v|-v));}
                    let last=month_days(by,bm);
                    let start_day=if bb==last{aa.min(last)}else{aa};
                    let start_time=a.rem_euclid(i128::from(MICROS_PER_DAY));
                    let end_time=b.rem_euclid(i128::from(MICROS_PER_DAY));
                    let count=months-i64::from((bb,end_time)<(start_day,start_time));
                    let divisor=match self{Year|IsoYear=>12,Quarter=>3,Decade=>120,Century=>1200,Millennium=>12000,_=>1};
                    i128::from(count/divisor)
                }
                Week|YearWeek=>(b-a)/(7*i128::from(MICROS_PER_DAY)),
                Day|DayOfYear|DayOfWeek|IsoDayOfWeek=>(b-a)/i128::from(MICROS_PER_DAY),
                _=>return Err("unsupported complete calendar unit".into()),
            }
        }else{
            i128::from(match self{
                Year=>by-ay,Quarter=>(by*12+bm-1)/3-(ay*12+am-1)/3,Month=>months,
                IsoYear=>iso_week(bd).0-iso_week(ad).0,
                Decade=>by/10-ay/10,Century=>by/100-ay/100,Millennium=>by/1000-ay/1000,
                Week|YearWeek=>(i64::from(bd)-i64::from(ad))/7,
                Day|DayOfYear|DayOfWeek|IsoDayOfWeek=>i64::from(bd)-i64::from(ad),
                _=>return Err("unsupported calendar unit".into()),
            })
        };
        i64::try_from(result).map(Some).map_err(|_|"temporal difference overflow".into())
    }
}
#[cfg(test)]
mod difference_tests{
    use super::*;
    #[test]
    fn iso_week_boundaries(){
        assert_eq!(iso_week(parse_date("2021-01-01").unwrap()),(2020,53));
        assert_eq!(iso_week(parse_date("2021-01-04").unwrap()),(2021,1));
        assert_eq!(iso_week(parse_date("2018-12-31").unwrap()),(2019,1));
    }
    #[test]
    fn complete_units_and_boundary_counts(){
        let a=parse_timestamp("2024-01-31 12:00:00").unwrap();
        let b=parse_timestamp("2024-02-29 12:00:00").unwrap();
        let c=parse_timestamp("2024-02-29 11:59:59").unwrap();
        assert_eq!(Part::Month.difference(LogicalType::Timestamp,a,b,true),Ok(Some(1)));
        assert_eq!(Part::Month.difference(LogicalType::Timestamp,a,c,true),Ok(Some(0)));
        assert_eq!(Part::Month.difference(LogicalType::Timestamp,b,a,true),Ok(Some(-1)));
        assert_eq!(Part::Month.difference(LogicalType::Timestamp,a,c,false),Ok(Some(1)));
        assert_eq!(Part::Second.difference(LogicalType::Timestamp,-1,0,false),Ok(Some(1)));
        assert_eq!(Part::Second.difference(LogicalType::Timestamp,-1,0,true),Ok(Some(0)));
        assert_eq!(Part::Day.difference(LogicalType::Timestamp,i64::MIN,0,false),Ok(None));
    }
}

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum CalendarCall{MakeDate,MakeTime,MakeTimestamp,MakeTimestampMs,MakeTimestampNs,LastDay,Epoch,EpochMs,EpochUs,EpochNs,Julian,DayName,MonthName,DynamicPart,DynamicTrunc,DynamicDiff,DynamicSub,ToInterval(Part),ToTimestamp,NormalizedInterval,TimeBucket,MakeTimestampTz,TimezoneConvert,Age,CurrentDate,CurrentTimestamp,CurrentTime,LocalTimestamp,LocalTime}
impl CalendarCall{
    pub(crate) fn parse(s:&str)->Option<Self>{
        use CalendarCall::*;
        Some(match s{
            "make_date"=>MakeDate,"make_time"=>MakeTime,"make_timestamp"=>MakeTimestamp,
            "make_timestamp_ms"=>MakeTimestampMs,"make_timestamp_ns"=>MakeTimestampNs,
            "julian"=>Julian,"dayname"=>DayName,"monthname"=>MonthName,
            "to_millennia"=>ToInterval(Part::Millennium),"to_centuries"=>ToInterval(Part::Century),
            "to_decades"=>ToInterval(Part::Decade),"to_years"=>ToInterval(Part::Year),
            "to_quarters"=>ToInterval(Part::Quarter),"to_months"=>ToInterval(Part::Month),
            "to_weeks"=>ToInterval(Part::Week),"to_days"=>ToInterval(Part::Day),
            "to_hours"=>ToInterval(Part::Hour),"to_minutes"=>ToInterval(Part::Minute),
            "to_seconds"=>ToInterval(Part::Second),"to_milliseconds"=>ToInterval(Part::Millisecond),
            "to_microseconds"=>ToInterval(Part::Microsecond),
            "to_timestamp"=>ToTimestamp,"normalized_interval"=>NormalizedInterval,"time_bucket"=>TimeBucket,"make_timestamptz"=>MakeTimestampTz,
            "age"=>Age,"today"=>CurrentDate,"current_date"=>CurrentDate,"now"|"get_current_timestamp"|"transaction_timestamp"|"current_timestamp"=>CurrentTimestamp,
            "current_time"=>CurrentTime,"localtimestamp"=>LocalTimestamp,"localtime"=>LocalTime,
            "last_day"=>LastDay,"epoch"=>Epoch,"epoch_ms"=>EpochMs,"epoch_us"=>EpochUs,"epoch_ns"=>EpochNs,
            _=>return None,
        })
    }
    pub(crate) fn name(self)->&'static str{
        use CalendarCall::*;
        match self{MakeDate=>"make_date",MakeTime=>"make_time",MakeTimestamp=>"make_timestamp",
            MakeTimestampMs=>"make_timestamp_ms",MakeTimestampNs=>"make_timestamp_ns",
            LastDay=>"last_day",Epoch=>"epoch",EpochMs=>"epoch_ms",EpochUs=>"epoch_us",EpochNs=>"epoch_ns",
            Julian=>"julian",DayName=>"dayname",MonthName=>"monthname",
            DynamicPart=>"date_part",DynamicTrunc=>"date_trunc",DynamicDiff=>"date_diff",DynamicSub=>"date_sub",
            ToInterval(p)=>match p{
                Part::Millennium=>"to_millennia",Part::Century=>"to_centuries",Part::Decade=>"to_decades",
                Part::Year=>"to_years",Part::Quarter=>"to_quarters",Part::Month=>"to_months",
                Part::Week=>"to_weeks",Part::Day=>"to_days",Part::Hour=>"to_hours",Part::Minute=>"to_minutes",
                Part::Second=>"to_seconds",Part::Millisecond=>"to_milliseconds",Part::Microsecond=>"to_microseconds",
                _=>"unsupported_interval_unit",
            },ToTimestamp=>"to_timestamp",NormalizedInterval=>"normalized_interval",TimeBucket=>"time_bucket",MakeTimestampTz=>"make_timestamptz",TimezoneConvert=>"timezone",Age=>"age",CurrentDate=>"current_date",CurrentTimestamp=>"current_timestamp",CurrentTime=>"current_time",LocalTimestamp=>"localtimestamp",LocalTime=>"localtime"}
    }
    pub(crate) fn accepts_arity(self,n:usize)->bool{
        use CalendarCall::*;
        match self{MakeDate|MakeTime|DynamicDiff|DynamicSub=>n==3,DynamicPart|DynamicTrunc=>n==2,Age=>n==1||n==2,CurrentDate|CurrentTimestamp|CurrentTime|LocalTimestamp|LocalTime=>n==0,TimeBucket=>n==2||n==3,TimezoneConvert=>n==2,MakeTimestampTz=>n==1||n==6||n==7,MakeTimestamp=>n==1||n==6,_=>n==1}
    }
    pub(crate) fn is_clock(self)->bool{matches!(self,Self::CurrentDate|Self::CurrentTimestamp|Self::CurrentTime|Self::LocalTimestamp|Self::LocalTime)}
    pub(crate) fn clock_value(self,t:i64)->Result<i64,String>{
        use CalendarCall::*;
        match self{
            CurrentDate=>Ok(i64::from(timestamp_to_date(t))),
            CurrentTimestamp|LocalTimestamp=>Ok(t),
            LocalTime=>Ok(t.rem_euclid(MICROS_PER_DAY)),
            CurrentTime=>encode_time_tz(t.rem_euclid(MICROS_PER_DAY),0),
            _=>Err("not a clock function".into()),
        }
    }
    pub(crate) fn is_dynamic(self)->bool{matches!(self,Self::DynamicPart|Self::DynamicTrunc|Self::DynamicDiff|Self::DynamicSub)}
    pub(crate) fn is_constructor(self)->bool{matches!(self,Self::MakeDate|Self::MakeTime|Self::MakeTimestamp|Self::MakeTimestampMs|Self::MakeTimestampNs|Self::MakeTimestampTz)}
    pub(crate) fn has_seconds(self,n:usize)->bool{self==Self::MakeTime||(matches!(self,Self::MakeTimestamp|Self::MakeTimestampTz)&&n==6)}
    pub(crate) fn result_type(self)->LogicalType{
        use CalendarCall::*;
        match self{MakeDate|LastDay=>LogicalType::Date,MakeTime=>LogicalType::Time,MakeTimestamp|MakeTimestampMs=>LogicalType::Timestamp,
            MakeTimestampNs=>LogicalType::TimestampNs,DynamicTrunc=>LogicalType::Timestamp,Epoch|Julian=>LogicalType::Double,
            ToTimestamp|MakeTimestampTz=>LogicalType::TimestampTz,TimeBucket|TimezoneConvert=>LogicalType::Timestamp,ToInterval(_)|NormalizedInterval|Age=>LogicalType::Interval,
            CurrentDate=>LogicalType::Date,CurrentTimestamp=>LogicalType::TimestampTz,CurrentTime=>LogicalType::TimeTz,
            LocalTimestamp=>LogicalType::Timestamp,LocalTime=>LogicalType::Time,
            DayName|MonthName=>LogicalType::Varchar,_=>LogicalType::BigInt}
    }
    pub(crate) fn construct(self,ints:&[i64],seconds:Option<f64>)->Result<i64,String>{
        use CalendarCall::*;
        if self==MakeTimestampTz{return MakeTimestamp.construct(ints,seconds);}
        match (self,ints,seconds){
            (MakeDate,[y,m,d],None)=>make_date_coordinate(*y,*m,*d).map(i64::from),
            (MakeTime,[h,m],Some(s))=>make_time_coordinate(*h,*m,s),
            (MakeTimestamp,[n],None) if *n!=i64::MIN&&*n!=i64::MAX=>Ok(*n),
            (MakeTimestampMs,[n],None)=>n.checked_mul(1000).filter(|v|*v!=i64::MIN&&*v!=i64::MAX).ok_or("TIMESTAMP overflow".into()),
            (MakeTimestampNs,[n],None) if *n!=i64::MIN&&*n!=i64::MAX=>Ok(*n),
            (MakeTimestamp,[y,m,d,h,min],Some(s))=>{
                let day=make_date_coordinate(*y,*m,*d)?;
                let time=make_time_coordinate(*h,*min,s)?;
                let n=i64::try_from(i128::from(day)*i128::from(MICROS_PER_DAY)+i128::from(time)).map_err(|_|"TIMESTAMP overflow")?;
                if n==i64::MIN||n==i64::MAX{return Err("TIMESTAMP overflow".into());}
                Ok(n)
            }
            _=>Err("invalid temporal constructor arguments".into()),
        }
    }
    pub(crate) fn interval_epoch(self,v:Interval)->Result<i64,String>{
        use CalendarCall::*;
        if self==Epoch{
            let years=i64::from(v.months)/12;
            let days=365*years+30*(i64::from(v.months)%12)+i64::from(v.days);
            let seconds=days*86_400+years*21_600;
            return Ok(crate::numeric::double_key(seconds as f64+v.micros as f64/1_000_000.0));
        }
        let scale=if self==EpochMs{1000}else{1};
        let month=i64::from(v.months).checked_mul(30*MICROS_PER_DAY/scale).ok_or("INTERVAL epoch overflow")?;
        let day=i64::from(v.days).checked_mul(MICROS_PER_DAY/scale).ok_or("INTERVAL epoch overflow")?;
        let value=(v.micros/scale).checked_add(month).and_then(|n|n.checked_add(day)).ok_or("INTERVAL epoch overflow")?;
        match self{EpochMs|EpochUs=>Ok(value),EpochNs=>value.checked_mul(1000).ok_or("INTERVAL epoch overflow".into()),
            _=>Err("unsupported INTERVAL epoch function".into())}
    }
    pub(crate) fn unary(self,ty:LogicalType,v:i64)->Result<Option<i64>,String>{
        use CalendarCall::*;
        if ty==LogicalType::TimeTz{
            if !matches!(self,Epoch|EpochMs|EpochUs|EpochNs){return Err("unsupported TIMETZ function".into());}
            let(local,_)=decode_time_tz(v).ok_or("invalid TIMETZ")?;
            return self.unary(LogicalType::Time,local);
        }
        let infinite=match ty{
            LogicalType::Date=>v==i64::from(i32::MIN)||v==i64::from(i32::MAX),
            LogicalType::Time=>false,
            _=>v==i64::MIN||v==i64::MAX,
        };
        if infinite{return Ok(None);}
        if matches!(self,LastDay|Julian|DayName|MonthName){
            let day=match ty{
                LogicalType::Date=>i32::try_from(v).map_err(|_|"invalid DATE")?,
                LogicalType::Timestamp|LogicalType::TimestampTz=>timestamp_to_date(v),
                _=>return Err("unsupported calendar operand".into()),
            };
            let(y,m,_)=civil_parts(day);
            return match self{
                LastDay=>make_date_coordinate(y,m,month_days(y,m)).map(|d|Some(i64::from(d))),
                Julian=>{
                    let fraction=if matches!(ty,LogicalType::Timestamp|LogicalType::TimestampTz){v.rem_euclid(MICROS_PER_DAY) as f64/MICROS_PER_DAY as f64}else{0.0};
                    Ok(Some(crate::numeric::double_key(i64::from(day) as f64+2440588.0+fraction)))
                }
                DayName=>Ok(Some((i64::from(day)+4).rem_euclid(7))),
                MonthName=>Ok(Some(m-1)),
                _=>unreachable!(),
            };
        }
        let nanos=match ty{
            LogicalType::Date=>i128::from(v)*i128::from(MICROS_PER_DAY)*1000,
            LogicalType::Timestamp|LogicalType::TimestampTz|LogicalType::Time=>i128::from(v)*1000,
            LogicalType::TimestampS=>i128::from(v)*1_000_000_000,
            LogicalType::TimestampMs=>i128::from(v)*1_000_000,
            LogicalType::TimestampNs=>i128::from(v),
            _=>return Err("unsupported epoch operand".into()),
        };
        if self==Epoch{return Ok(Some(crate::numeric::double_key(nanos as f64/1_000_000_000.0)));}
        let result=match self{EpochMs=>nanos/1_000_000,EpochUs=>nanos/1000,EpochNs=>nanos,
            _=>return Err("unsupported epoch operation".into())};
        i64::try_from(result).map(Some).map_err(|_|"epoch overflow".into())
    }
}
fn make_date_coordinate(y:i64,m:i64,d:i64)->Result<i32,String>{
    // Bound year before using the cycle arithmetic; coordinates are i32.
    if !(-6_000_000..=6_000_000).contains(&y)||!(1..=12).contains(&m)||d<1||d>month_days(y,m){
        return Err("invalid calendar DATE".into());
    }
    let n=i32::try_from(coordinate(y,m,d)).map_err(|_|"DATE out of range")?;
    if n==i32::MIN||n==i32::MAX{return Err("DATE out of range".into());}
    Ok(n)
}
fn make_time_coordinate(h:i64,m:i64,s:f64)->Result<i64,String>{
    if !(0..=24).contains(&h)||!(0..60).contains(&m)||!s.is_finite()||s<0.0||s>=61.0{
        return Err("invalid TIME components".into());
    }
    let whole=s.floor();
    let fraction=((s-whole)*1_000_000.0).round() as i64;
    let seconds=whole as i64;
    if h==24&&(m!=0||seconds!=0||fraction!=0){return Err("TIME out of range".into());}
    let n=((h*60+m)*60+seconds)*1_000_000+fraction;
    if n>MICROS_PER_DAY{return Err("TIME out of range".into());}
    Ok(n)
}
#[cfg(test)]
mod calendar_constructor_tests{
    use super::*;
    #[test]
    fn constructor_calendar_and_precision(){
        assert_eq!(make_date_coordinate(2000,2,29),Ok(11016));
        assert!(make_date_coordinate(1900,2,29).is_err());
        assert_eq!(make_time_coordinate(12,34,56.123456),Ok(45_296_123_456));
        assert_eq!(make_time_coordinate(23,59,59.9999999),Ok(MICROS_PER_DAY));
        assert!(make_time_coordinate(24,0,1.0).is_err());
        assert!(make_time_coordinate(0,0,f64::NAN).is_err());
        assert_eq!(CalendarCall::MakeTimestamp.construct(&[-1],None),Ok(-1));
        assert_eq!(CalendarCall::MakeTimestamp.construct(&[1970,1,1,0,0],Some(0.5)),Ok(500_000));
        assert!(CalendarCall::MakeTimestamp.construct(&[i64::MAX],None).is_err());
    }
    #[test]
    fn calendar_end_and_epoch_overflow(){
        let day=i64::from(parse_date("2024-02-01").unwrap());
        assert_eq!(CalendarCall::LastDay.unary(LogicalType::Date,day),Ok(Some(i64::from(parse_date("2024-02-29").unwrap()))));
        assert_eq!(CalendarCall::EpochUs.unary(LogicalType::Timestamp,-1),Ok(Some(-1)));
        assert_eq!(CalendarCall::EpochNs.unary(LogicalType::Timestamp,-1),Ok(Some(-1000)));
        assert!(CalendarCall::EpochNs.unary(LogicalType::Timestamp,i64::MAX-1).is_err());
        assert_eq!(CalendarCall::Epoch.unary(LogicalType::Timestamp,500_000),Ok(Some(crate::numeric::double_key(0.5))));
    }
}

/** Native timestamp precision scaling. Reducing precision rounds half
 * away from the epoch, using signed integer arithmetic. */
pub(crate) fn rescale_timestamp(source:LogicalType,target:LogicalType,value:i64)->Result<i64,String>{
    let s=i128::from(source.timestamp_units().ok_or("not a timestamp")?);
    let t=i128::from(target.timestamp_units().ok_or("not a timestamp")?);
    if value==i64::MIN||value==i64::MAX||s==t{return Ok(value);}
    let numerator=i128::from(value)*t;
    let q=numerator/s;
    let r=numerator%s;
    let rounded=q+if r.abs()*2>=s{r.signum()}else{0};
    let n=i64::try_from(rounded).map_err(|_|"TIMESTAMP precision overflow")?;
    if n==i64::MIN||n==i64::MAX{return Err("TIMESTAMP precision overflow".into());}
    if t<1_000_000 {
        let us=i128::from(n)*(1_000_000/t);
        if us<=i128::from(i64::MIN)||us>=i128::from(i64::MAX){return Err("TIMESTAMP precision overflow".into());}
    }
    Ok(n)
}
fn parse_precise_timestamp(ty:LogicalType,text:&str)->Result<i64,String>{
    let us=parse_timestamp(text)?;
    if ty!=LogicalType::TimestampNs||us==i64::MIN||us==i64::MAX{
        return rescale_timestamp(LogicalType::Timestamp,ty,us);
    }
    // The microsecond parser validates the calendar and clock. Recover
    // the remaining three fractional digits without a floating conversion.
    let fraction=text.trim().split_once('.').map(|(_,tail)|tail.split_whitespace().next().unwrap_or(""));
    let mut extra=0i64;
    if let Some(f)=fraction{
        for i in 6..9{extra=extra*10+i64::from(f.as_bytes().get(i).map_or(0,|b|b-b'0'));}
    }
    let n=i64::try_from(i128::from(us)*1000+i128::from(extra)).map_err(|_|"TIMESTAMP_NS overflow")?;
    if n==i64::MIN||n==i64::MAX{return Err("TIMESTAMP_NS overflow".into());}
    Ok(n)
}
pub fn format_precise_timestamp(ty:LogicalType,value:i64)->String{
    if value==i64::MIN{return "-infinity".into();}
    if value==i64::MAX{return "infinity".into();}
    let units=ty.timestamp_units().expect("timestamp precision");
    let day_units=86_400*units;
    let day=value.div_euclid(day_units);
    let time=value.rem_euclid(day_units);
    let sec=time/units;
    let nanos=(time%units)*(1_000_000_000/units);
    let mut clock=format!("{:02}:{:02}:{:02}",sec/3600,(sec/60)%60,sec%60);
    if nanos!=0{
        let f=format!("{nanos:09}");
        clock.push('.');clock.push_str(f.trim_end_matches('0'));
    }
    // The finite i64 second range can exceed DATE's day domain if
    // a corrupted storage coordinate was supplied. Fail closed.
    let Ok(day)=i32::try_from(day)else{return "out of range".into();};
    let date=format_date(day);
    if let Some(date)=date.strip_suffix(" (BC)"){format!("{date} {clock} (BC)")}
    else{format!("{date} {clock}")}
}
#[cfg(test)]
mod timestamp_precision_tests{
    use super::*;
    #[test]
    fn nanoseconds_roundtrip_and_precision_cast(){
        use LogicalType::*;
        let n=parse_coordinate(TimestampNs,"1970-01-01 00:00:00.123456789").unwrap();
        assert_eq!(n,123456789);
        assert_eq!(format_precise_timestamp(TimestampNs,n),"1970-01-01 00:00:00.123456789");
        assert_eq!(parse_coordinate(TimestampNs,"1969-12-31 23:59:59.999999999"),Ok(-1));
        assert_eq!(rescale_timestamp(TimestampNs,Timestamp,123456789),Ok(123457));
        assert_eq!(rescale_timestamp(TimestampNs,Timestamp,-1500),Ok(-2));
        assert_eq!(rescale_timestamp(TimestampNs,Timestamp,-499),Ok(0));
        assert_eq!(rescale_timestamp(TimestampMs,TimestampNs,1),Ok(1_000_000));
        assert_eq!(rescale_timestamp(TimestampS,TimestampNs,i64::MAX),Ok(i64::MAX));
        assert!(rescale_timestamp(Timestamp,i64_type(),i64::MAX-1).is_err());
        for v in [i64::MIN+1,-1,0,1,i64::MAX-1]{
            assert_eq!(parse_coordinate(TimestampNs,&format_precise_timestamp(TimestampNs,v)),Ok(v));
        }
    }
    fn i64_type()->LogicalType{LogicalType::TimestampNs}
}

// UTC is the deterministic session zone for this initial TIMESTAMPTZ
// implementation. Named zones and daylight-saving transitions are not
// approximated using a fixed offset.
pub fn parse_timestamp_tz(text:&str)->Result<i64,String>{
    let s=text.trim();
    if let Some(base)=s.strip_suffix('Z').or_else(||s.strip_suffix('z')).or_else(||s.strip_suffix(" UTC")){
        return parse_timestamp(base.trim_end());
    }
    // Offset signs are recognized only after a date/time separator.
    // Date hyphens and the BC suffix are not time-zone offsets.
    let split=s.find(|c|c==' '||c=='T');
    let offset=split.and_then(|i|s[i+1..].char_indices().find(|(_,c)|*c=='+'||*c=='-').map(|(j,c)|(i+1+j,c)));
    let Some((at,sign))=offset else{return parse_timestamp(s);};
    let raw=&s[at+1..];
    let digit=|v:&str|->Result<i64,String>{
        if v.len()!=2||!v.bytes().all(|b|b.is_ascii_digit()){return Err("invalid UTC offset".into());}
        v.parse().map_err(|_|"invalid UTC offset".into())
    };
    let (h,m,sec)=if raw.contains(':'){
        let fields=raw.split(':').collect::<Vec<_>>();
        match fields.as_slice(){[h,m]=>(digit(h)?,digit(m)?,0),[h,m,s]=>(digit(h)?,digit(m)?,digit(s)?),_=>return Err("invalid UTC offset".into())}
    }else{
        if !raw.is_ascii(){return Err("invalid UTC offset".into());}
        match raw.len(){2=>(digit(raw)?,0,0),4=>(digit(&raw[..2])?,digit(&raw[2..])?,0),6=>(digit(&raw[..2])?,digit(&raw[2..4])?,digit(&raw[4..])?),_=>return Err("invalid UTC offset".into())}
    };
    if h>23||m>59||sec>59{return Err("UTC offset out of range".into());}
    let local=parse_timestamp(s[..at].trim_end())?;
    if local==i64::MIN||local==i64::MAX{return Err("invalid offset on infinity".into());}
    let delta=(h*3600+m*60+sec)*1_000_000;
    let utc=if sign=='+'{local.checked_sub(delta)}else{local.checked_add(delta)}.ok_or("TIMESTAMPTZ overflow")?;
    if utc==i64::MIN||utc==i64::MAX{return Err("TIMESTAMPTZ overflow".into());}
    Ok(utc)
}
pub fn format_timestamp_tz(n:i64)->String{
    if n==i64::MIN||n==i64::MAX{return format_timestamp(n);}
    format!("{}+00",format_timestamp(n))
}
#[cfg(test)]
mod timezone_tests{
    use super::*;
    #[test]
    fn explicit_offsets_and_utc_roundtrip(){
        assert_eq!(parse_timestamp_tz("1970-01-01 01:00:00+01"),Ok(0));
        assert_eq!(parse_timestamp_tz("1969-12-31 19:00:00-05:00"),Ok(0));
        assert_eq!(parse_timestamp_tz("1970-01-01 05:30:00+0530"),Ok(0));
        assert_eq!(parse_timestamp_tz("1970-01-01T00:00:00Z"),Ok(0));
        assert_eq!(parse_timestamp_tz("1970-01-01 00:00:00.000001+00:00"),Ok(1));
        assert!(parse_timestamp_tz("1970-01-01 00:00:00+24:00").is_err());
        assert!(parse_timestamp_tz("1970-01-01 00:00:00 Europe/Berlin").is_err());
        for v in [-1,0,1,1_000_000,i64::MIN,i64::MAX]{
            assert_eq!(parse_timestamp_tz(&format_timestamp_tz(v)),Ok(v));
        }
    }
}

// A mixed-radix coordinate ordered by UTC-relative time and then
// reverse offset. Retains the original civil time and offset exactly.
// No modulo-day normalization: ordering follows the SQL TIME TZ domain.
const TZ_MAX_OFFSET:i64=57_599;
const TZ_RADIX:i64=2*TZ_MAX_OFFSET+1;
pub(crate) const TIME_TZ_MAX_KEY:i64=(MICROS_PER_DAY+2*TZ_MAX_OFFSET*MICROS_PER_SECOND)*TZ_RADIX+TZ_RADIX-1;
pub(crate) fn encode_time_tz(local:i64,offset:i64)->Result<i64,String>{
    if !(0..=MICROS_PER_DAY).contains(&local)||!(-TZ_MAX_OFFSET..=TZ_MAX_OFFSET).contains(&offset){
        return Err("TIMETZ out of range".into());
    }
    let reverse=TZ_MAX_OFFSET-offset;
    Ok((local+reverse*MICROS_PER_SECOND)*TZ_RADIX+reverse)
}
pub(crate) fn decode_time_tz(key:i64)->Option<(i64,i64)>{
    if !(0..=TIME_TZ_MAX_KEY).contains(&key){return None;}
    let reverse=key%TZ_RADIX;
    let local=key/TZ_RADIX-reverse*MICROS_PER_SECOND;
    if !(0..=MICROS_PER_DAY).contains(&local){return None;}
    Some((local,TZ_MAX_OFFSET-reverse))
}
pub fn parse_time_tz(text:&str)->Result<i64,String>{
    let s=text.trim();
    if let Some(base)=s.strip_suffix('Z').or_else(||s.strip_suffix('z')).or_else(||s.strip_suffix(" UTC")){
        return encode_time_tz(parse_time(base.trim_end())?,0);
    }
    let Some((at,sign))=s.char_indices().find(|(_,c)|*c=='+'||*c=='-')else{
        return encode_time_tz(parse_time(s)?,0);
    };
    let raw=&s[at+1..];
    let digit=|v:&str|->Result<i64,String>{
        if v.len()!=2||!v.bytes().all(|b|b.is_ascii_digit()){return Err("invalid TIME offset".into());}
        v.parse().map_err(|_|"invalid TIME offset".into())
    };
    let(h,m,sec)=if raw.contains(':'){
        let fields=raw.split(':').collect::<Vec<_>>();
        match fields.as_slice(){[h,m]=>(digit(h)?,digit(m)?,0),[h,m,s]=>(digit(h)?,digit(m)?,digit(s)?),_=>return Err("invalid TIME offset".into())}
    }else{
        if !raw.is_ascii(){return Err("invalid TIME offset".into());}
        match raw.len(){2=>(digit(raw)?,0,0),4=>(digit(&raw[..2])?,digit(&raw[2..])?,0),6=>(digit(&raw[..2])?,digit(&raw[2..4])?,digit(&raw[4..])?),_=>return Err("invalid TIME offset".into())}
    };
    if m>59||sec>59{return Err("TIME offset out of range".into());}
    let offset=(h*3600+m*60+sec)*if sign=='-'{-1}else{1};
    encode_time_tz(parse_time(s[..at].trim_end())?,offset)
}
pub fn format_time_tz(key:i64)->String{
    let Some((local,offset))=decode_time_tz(key)else{return "invalid TIMETZ".into();};
    let sign=if offset<0{'-'}else{'+'};
    let n=offset.abs();
    let mut out=format!("{}{sign}{:02}",format_time(local),n/3600);
    if n%3600!=0{out.push_str(&format!(":{:02}",(n/60)%60));}
    if n%60!=0{out.push_str(&format!(":{:02}",n%60));}
    out
}
#[cfg(test)]
mod time_tz_tests{
    use super::*;
    #[test]
    fn exact_offset_order_and_roundtrip(){
        let a=parse_time_tz("13:00:00+01").unwrap();
        let b=parse_time_tz("12:00:00+00").unwrap();
        let c=parse_time_tz("11:00:00-01").unwrap();
        assert!(a<b&&b<c);
        for local in [0,1,43_200_000_001,MICROS_PER_DAY]{
            for offset in [-TZ_MAX_OFFSET,-3600,0,19800,TZ_MAX_OFFSET]{
                let key=encode_time_tz(local,offset).unwrap();
                assert_eq!(decode_time_tz(key),Some((local,offset)));
                assert_eq!(parse_time_tz(&format_time_tz(key)),Ok(key));
            }
        }
        assert!(parse_time_tz("12:00:00+16").is_err());
        assert!(parse_time_tz("12:00:00+01:60").is_err());
        assert!(decode_time_tz(1).is_none());
    }
}

#[cfg(test)]
mod extended_calendar_function_tests{
    use super::*;
    #[test]
    fn exact_epoch_units_and_constructors(){
        use CalendarCall::*;
        assert_eq!(MakeTimestampMs.construct(&[-123],None),Ok(-123000));
        assert_eq!(MakeTimestampNs.construct(&[-123456789],None),Ok(-123456789));
        assert!(MakeTimestampMs.construct(&[i64::MAX],None).is_err());
        assert_eq!(EpochNs.unary(LogicalType::TimestampNs,-123456789),Ok(Some(-123456789)));
        assert_eq!(EpochMs.unary(LogicalType::TimestampMs,-123),Ok(Some(-123)));
        assert_eq!(EpochUs.unary(LogicalType::TimestampS,2),Ok(Some(2000000)));
        assert_eq!(EpochNs.unary(LogicalType::TimestampTz,2),Ok(Some(2000)));
        assert_eq!(EpochUs.unary(LogicalType::Time,1234567),Ok(Some(1234567)));
        assert_eq!(EpochNs.unary(LogicalType::TimestampNs,i64::MAX),Ok(None));
        assert_eq!(Julian.unary(LogicalType::Date,0),Ok(Some(crate::numeric::double_key(2440588.0))));
        assert_eq!(Julian.unary(LogicalType::Timestamp,43200000000),Ok(Some(crate::numeric::double_key(2440588.5))));
        assert_eq!(DayName.unary(LogicalType::Date,0),Ok(Some(4)));
        assert_eq!(MonthName.unary(LogicalType::Date,0),Ok(Some(0)));
    }
}

#[cfg(test)]
mod extended_part_tests{
    use super::*;
    #[test]
    fn exact_subsecond_extraction_and_calendar_periods(){
        use Part::*;
        assert_eq!(Nanosecond.evaluate(LogicalType::TimestampNs,-1,false),Ok(Some(59_999_999_999)));
        assert_eq!(Microsecond.evaluate(LogicalType::TimestampNs,-1,false),Ok(Some(59_999_999)));
        assert_eq!(Second.evaluate(LogicalType::TimestampMs,-1,false),Ok(Some(59)));
        let day=i64::from(parse_date("2000-01-01").unwrap());
        assert_eq!(Century.evaluate(LogicalType::Date,day,false),Ok(Some(20)));
        assert_eq!(Millennium.evaluate(LogicalType::Date,day,false),Ok(Some(2)));
        assert_eq!(Decade.evaluate(LogicalType::Date,day,false),Ok(Some(200)));
        assert_eq!(Era.evaluate(LogicalType::Date,day,false),Ok(Some(1)));
        assert_eq!(Hour.evaluate(LogicalType::Date,day,false),Ok(Some(0)));
        assert_eq!(Nanosecond.evaluate(LogicalType::TimestampNs,i64::MAX,false),Ok(None));
    }
    #[test]
    fn interval_components_keep_signed_remainders(){
        use Part::*;
        let v=Interval{months:-14,days:-3,micros:-3_661_234_567};
        assert_eq!(Year.interval_part(v),Ok(-1));
        assert_eq!(Month.interval_part(v),Ok(-2));
        assert_eq!(Day.interval_part(v),Ok(-3));
        assert_eq!(Hour.interval_part(v),Ok(-1));
        assert_eq!(Minute.interval_part(v),Ok(-1));
        assert_eq!(Nanosecond.interval_part(v),Ok(-1_234_567_000));
        assert!(Era.interval_part(v).is_err());
    }
}

#[cfg(test)]
mod extended_temporal_difference_tests{
    use super::*;
    #[test]
    fn large_calendar_units_distinguish_crossings_from_complete_units(){
        use Part::*;
        let a=i64::from(parse_date("1999-12-31").unwrap());
        let b=i64::from(parse_date("2000-01-01").unwrap());
        for p in [Decade,Century,Millennium]{
            assert_eq!(p.difference(LogicalType::Date,a,b,false),Ok(Some(1)));
            assert_eq!(p.difference(LogicalType::Date,a,b,true),Ok(Some(0)));
            assert_eq!(p.difference(LogicalType::Date,b,a,false),Ok(Some(-1)));
        }
        let c=i64::from(parse_date("2020-01-01").unwrap());
        let d=i64::from(parse_date("2021-01-01").unwrap());
        assert_eq!(IsoYear.difference(LogicalType::Date,c,d,true),Ok(Some(1)));
        assert_eq!(IsoYear.difference(LogicalType::Date,c,d,false),Ok(Some(0)));
        assert_eq!(Part::parse_difference("epoch"),Some(Second));
        assert_eq!(Part::parse_difference("julian"),Some(Day));
    }
    #[test]
    fn truncate_interval_preserves_independent_signed_components(){
        use Part::*;
        let v=Interval{months:-14,days:-9,micros:-3_661_234_567};
        assert_eq!(Year.truncate_interval(v),Ok(Interval{months:-12,days:0,micros:0}));
        assert_eq!(Week.truncate_interval(v),Ok(Interval{months:-14,days:-7,micros:0}));
        assert_eq!(Hour.truncate_interval(v),Ok(Interval{months:-14,days:-9,micros:-3_600_000_000}));
        assert_eq!(Millisecond.truncate_interval(v),Ok(Interval{months:-14,days:-9,micros:-3_661_234_000}));
        assert_eq!(Microsecond.truncate_interval(v),Ok(v));
    }
}

/// Construct an INTERVAL in exactly one physical component.
pub(crate) fn interval_from_integer(unit:Part,value:i64)->Result<Interval,String>{
    use Part::*;
    let (months,days,micros)=match unit{
        Millennium|Century|Decade|Year|Quarter|Month=>{
            let factor=match unit{Millennium=>12000,Century=>1200,Decade=>120,Year=>12,Quarter=>3,_=>1};
            let v=i32::try_from(value).ok().and_then(|v|v.checked_mul(factor)).ok_or("INTERVAL month overflow")?;
            (v,0,0)
        }
        Week|Day=>{
            let factor=if unit==Week{7}else{1};
            let v=i32::try_from(value).ok().and_then(|v|v.checked_mul(factor)).ok_or("INTERVAL day overflow")?;
            (0,v,0)
        }
        Hour|Minute|Microsecond=>{
            let factor=match unit{Hour=>3_600_000_000,Minute=>60_000_000,_=>1};
            (0,0,value.checked_mul(factor).ok_or("INTERVAL microsecond overflow")?)
        }
        _=>return Err("unsupported integer INTERVAL unit".into()),
    };
    Ok(Interval{months,days,micros})
}
pub(crate) fn scaled_epoch_micros(value:f64,factor:f64)->Result<i64,String>{
    let rounded=(value*factor).round_ties_even();
    if !rounded.is_finite()||rounded < -9223372036854775808.0||rounded >= 9223372036854775808.0{
        return Err("temporal microsecond overflow".into());
    }
    Ok(rounded as i64)
}
pub(crate) fn interval_from_fraction(unit:Part,value:f64)->Result<Interval,String>{
    let factor=match unit{Part::Second=>1_000_000.0,Part::Millisecond=>1000.0,_=>return Err("unsupported fractional INTERVAL unit".into())};
    Ok(Interval{months:0,days:0,micros:scaled_epoch_micros(value,factor)?})
}

#[cfg(test)]
mod interval_constructor_compatibility_tests{
    use super::*;
    #[test]
    fn exact_components_and_checked_limits(){
        use Part::*;
        for (unit,n) in [(Millennium,12000),(Century,1200),(Decade,120),(Year,12),(Quarter,3),(Month,1)]{
            assert_eq!(interval_from_integer(unit,-1).unwrap().months,-n);
        }
        assert_eq!(interval_from_integer(Week,2).unwrap().days,14);
        assert_eq!(interval_from_integer(Hour,25).unwrap().micros,90_000_000_000);
        assert_eq!(interval_from_integer(Microsecond,i64::MIN).unwrap().micros,i64::MIN);
        assert!(interval_from_integer(Year,i64::MAX).is_err());
        assert!(interval_from_integer(Hour,i64::MAX).is_err());
    }
    #[test]
    fn fractional_scales_and_normalization(){
        assert_eq!(interval_from_fraction(Part::Second,-1.25).unwrap().micros,-1_250_000);
        assert_eq!(interval_from_fraction(Part::Millisecond,1.25).unwrap().micros,1250);
        assert!(scaled_epoch_micros(f64::INFINITY,1_000_000.0).is_err());
        assert!(scaled_epoch_micros(f64::NAN,1_000_000.0).is_err());
        let v=Interval{months:1,days:31,micros:MICROS_PER_DAY+7};
        assert_eq!(v.normalized().unwrap(),Interval{months:2,days:2,micros:7});
        let v=Interval{months:i32::MAX,days:30,micros:0};
        assert_eq!(v.normalized().unwrap(),v);
    }
}


/// TIME_BUCKET's third argument selects either a calendar offset or
/// a grid origin. Month grids use calendar coordinates; day/time grids
/// use exact microsecond coordinates.
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum BucketAnchor{Default,Offset(Interval),Origin(i64)}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum BucketWidth{Months(i64),Micros(i64)}
impl BucketWidth{
    pub(crate) fn new(width:Interval)->Result<Self,String>{
        if width.months==0{
            let micros=i64::try_from(i128::from(width.days)*i128::from(MICROS_PER_DAY)+i128::from(width.micros))
                .map_err(|_|"TIME_BUCKET width overflow")?;
            if micros<=0{return Err("TIME_BUCKET period must be positive".into());}
            Ok(Self::Micros(micros))
        }else if width.days==0&&width.micros==0&&width.months>0{
            Ok(Self::Months(i64::from(width.months)))
        }else{Err("TIME_BUCKET requires a positive month-only or day/time interval".into())}
    }
    pub(crate) fn evaluate(self,ty:LogicalType,value:i64,anchor:BucketAnchor)->Result<Option<i64>,String>{
        if !matches!(ty,LogicalType::Date|LogicalType::Timestamp|LogicalType::TimestampTz){return Err("unsupported TIME_BUCKET type".into());}
        let infinity=|v:i64|if ty==LogicalType::Date{
            v==i64::from(i32::MIN)||v==i64::from(i32::MAX)
        }else{v==i64::MIN||v==i64::MAX};
        if matches!(anchor,BucketAnchor::Origin(v) if infinity(v)){return Ok(None);}
        if infinity(value){return Ok(Some(value));}
        let to_micros=|v:i64|if ty==LogicalType::Date{
            date_to_timestamp(i32::try_from(v).map_err(|_|"invalid DATE")?)
        }else{Ok(v)};
        let from_micros=|v:i64|if ty==LogicalType::Date{
            Ok(i64::from(timestamp_to_date(v)))
        }else{Ok(v)};
        let mut ts=to_micros(value)?;
        if let BucketAnchor::Offset(offset)=anchor{
            ts=apply_interval(LogicalType::Timestamp,ts,offset,true)?;
            // For DATE month grids, DuckDB's intermediate calendar
            // conversion discards the time-of-day before bucketing.
        }
        let result=match self{
            Self::Micros(width)=>{
                let origin=match anchor{
                    BucketAnchor::Origin(v)=>to_micros(v)?,
                    _=>10959*MICROS_PER_DAY,
                };
                let w=i128::from(width);
                let origin=i128::from(origin)%w;
                let x=i128::from(ts)-origin;
                i64::try_from(x.div_euclid(w)*w+origin).map_err(|_|"TIME_BUCKET overflow")?
            }
            Self::Months(width)=>{
                let epoch_months=|t:i64|{
                    let(y,m,_)=civil_parts(timestamp_to_date(t));
                    (y-1970)*12+m-1
                };
                let origin=match anchor{
                    BucketAnchor::Origin(v)=>epoch_months(to_micros(v)?),
                    _=>360,
                };
                let m=epoch_months(ts);
                let bucket=(m-origin).div_euclid(width)*width+origin;
                let day=make_date_coordinate(1970+bucket.div_euclid(12),bucket.rem_euclid(12)+1,1)?;
                date_to_timestamp(day)?
            }
        };
        if result==i64::MIN||result==i64::MAX{return Err("TIME_BUCKET overflow".into());}
        let result=if let BucketAnchor::Offset(offset)=anchor{
            apply_interval(LogicalType::Timestamp,result,offset,false)?
        }else{result};
        from_micros(result).map(Some)
    }
}
#[cfg(test)]
mod time_bucket_kernel_tests{
    use super::*;
    #[test]
    fn exact_floor_and_origins(){
        let w=BucketWidth::new(Interval{months:0,days:0,micros:10}).unwrap();
        assert_eq!(w.evaluate(LogicalType::Timestamp,-1,BucketAnchor::Origin(0)),Ok(Some(-10)));
        assert_eq!(w.evaluate(LogicalType::Timestamp,12,BucketAnchor::Origin(3)),Ok(Some(3)));
        assert_eq!(w.evaluate(LogicalType::Timestamp,13,BucketAnchor::Origin(3)),Ok(Some(13)));
        assert_eq!(w.evaluate(LogicalType::Timestamp,i64::MAX,BucketAnchor::Origin(0)),Ok(Some(i64::MAX)));
        assert_eq!(w.evaluate(LogicalType::Timestamp,0,BucketAnchor::Origin(i64::MAX)),Ok(None));
        let offset=Interval{months:0,days:0,micros:3};
        assert_eq!(w.evaluate(LogicalType::Timestamp,12,BucketAnchor::Offset(offset)),Ok(Some(3)));
    }
    #[test]
    fn calendar_grid_and_width_validation(){
        let w=BucketWidth::new(Interval{months:2,days:0,micros:0}).unwrap();
        let d=|s|i64::from(parse_date(s).unwrap());
        assert_eq!(w.evaluate(LogicalType::Date,d("1999-12-31"),BucketAnchor::Default),Ok(Some(d("1999-11-01"))));
        assert_eq!(w.evaluate(LogicalType::Date,d("2024-04-15"),BucketAnchor::Origin(d("2024-02-20"))),Ok(Some(d("2024-04-01"))));
        assert_eq!(w.evaluate(LogicalType::Date,d("2024-04-15"),BucketAnchor::Offset(Interval{months:1,days:0,micros:0})),Ok(Some(d("2024-04-01"))));
        assert!(BucketWidth::new(Interval{months:1,days:1,micros:0}).is_err());
        assert!(BucketWidth::new(Interval{months:0,days:0,micros:0}).is_err());
        assert!(BucketWidth::new(Interval{months:0,days:-1,micros:0}).is_err());
    }
}

 
/// The engine currently uses UTC for civil operations on TIMESTAMPTZ.
/// Refuse zone names that require an IANA transition database.
pub(crate) fn require_utc_zone(name:&str)->Result<(),String>{
    if ["UTC","GMT","Etc/UTC","Etc/GMT"].iter().any(|z|name.eq_ignore_ascii_case(z)){
        Ok(())
    }else{Err(format!("TIME ZONE {name} requires an IANA time zone database"))}
}
#[cfg(test)]
mod utc_timestamp_function_tests{
    use super::*;
    #[test]
    fn utc_calendar_parts_and_bucket(){
        let t=parse_timestamp_tz("2024-01-01 01:30:00+02").unwrap();
        assert_eq!(Part::Year.evaluate(LogicalType::TimestampTz,t,false),Ok(Some(2023)));
        assert_eq!(Part::Hour.evaluate(LogicalType::TimestampTz,t,false),Ok(Some(23)));
        assert_eq!(Part::Timezone.evaluate(LogicalType::TimestampTz,t,false),Ok(Some(0)));
        assert_eq!(Part::Day.evaluate(LogicalType::TimestampTz,i64::MAX,false),Ok(None));
        let w=BucketWidth::new(Interval{months:0,days:1,micros:0}).unwrap();
        let d=parse_timestamp("2023-12-31").unwrap();
        assert_eq!(w.evaluate(LogicalType::TimestampTz,t,BucketAnchor::Default),Ok(Some(d)));
        assert_eq!(Part::Day.difference(LogicalType::TimestampTz,t,t+3_600_000_000,false),Ok(Some(1)));
    }
    #[test]
    fn constructor_and_zone_validation(){
        assert_eq!(CalendarCall::MakeTimestampTz.construct(&[-1],None),Ok(-1));
        assert_eq!(CalendarCall::MakeTimestampTz.construct(&[1970,1,1,0,0],Some(0.25)),Ok(250_000));
        assert!(require_utc_zone("Etc/UTC").is_ok());
        assert!(require_utc_zone("Europe/Berlin").is_err());
    }
}


/// Symbolic calendar difference: borrow a negative time component into
/// days, then borrow days using the earlier operand's calendar month.
pub(crate) fn calendar_age(left:i64,right:i64)->Result<Option<Interval>,String>{
    if [left,right].iter().any(|&v|v==i64::MIN||v==i64::MAX){return Ok(None);}
    if left<right{
        return calendar_age(right,left)?.map(|v|v.checked_neg().ok_or("AGE overflow".into())).transpose();
    }
    let(y1,m1,d1)=civil_parts(timestamp_to_date(left));
    let(y2,m2,d2)=civil_parts(timestamp_to_date(right));
    let mut months=(y1-y2)*12+m1-m2;
    let mut days=d1-d2;
    let micros=left.rem_euclid(MICROS_PER_DAY)-right.rem_euclid(MICROS_PER_DAY);
    if micros<0{days-=1;}
    while days<0{
        days+=month_days(y2,m2);
        months-=1;
    }
    Ok(Some(Interval{
        months:i32::try_from(months).map_err(|_|"AGE month overflow")?,
        days:i32::try_from(days).map_err(|_|"AGE day overflow")?,
        micros:micros.rem_euclid(MICROS_PER_DAY),
    }))
}
#[cfg(test)]
mod age_and_interval_epoch_tests{
    use super::*;
    #[test]
    fn symbolic_calendar_borrows_and_sign(){
        let a=parse_timestamp("2024-02-29 12:00:00").unwrap();
        let b=parse_timestamp("2024-01-31 13:00:00").unwrap();
        let v=Interval{months:0,days:28,micros:23*3_600_000_000};
        assert_eq!(calendar_age(a,b),Ok(Some(v)));
        assert_eq!(calendar_age(b,a),Ok(v.checked_neg()));
        assert_eq!(calendar_age(a,a),Ok(Some(Interval{months:0,days:0,micros:0})));
        assert_eq!(calendar_age(i64::MAX,b),Ok(None));
    }
    #[test]
    fn epoch_units_have_distinct_month_conventions(){
        let v=Interval{months:12,days:0,micros:0};
        assert_eq!(CalendarCall::Epoch.interval_epoch(v),Ok(crate::numeric::double_key(31_557_600.0)));
        assert_eq!(CalendarCall::EpochUs.interval_epoch(v),Ok(31_104_000_000_000));
        assert_eq!(CalendarCall::EpochMs.interval_epoch(Interval{months:0,days:1,micros:-1}),Ok(86_400_000));
        assert!(CalendarCall::EpochNs.interval_epoch(Interval{months:i32::MAX,days:0,micros:0}).is_err());
    }
}

#[cfg(test)]
mod clock_coordinate_tests{
    use super::*;
    #[test]
    fn pre_epoch_clock_uses_euclidean_days(){
        use CalendarCall::*;
        assert_eq!(CurrentDate.clock_value(-1),Ok(-1));
        assert_eq!(CurrentTimestamp.clock_value(-1),Ok(-1));
        assert_eq!(LocalTimestamp.clock_value(-1),Ok(-1));
        assert_eq!(LocalTime.clock_value(-1),Ok(MICROS_PER_DAY-1));
        assert_eq!(CurrentTime.clock_value(-1).ok().and_then(decode_time_tz),Some((MICROS_PER_DAY-1,0)));
    }
}

#[cfg(test)]
mod interval_scale_tests{
    use super::*;
    #[test]
    fn integer_scale_preserves_components_and_checks_bounds(){
        let v=Interval{months:1,days:2,micros:3};
        assert_eq!(v.scale_integer(-2),Ok(Interval{months:-2,days:-4,micros:-6}));
        assert_eq!(v.scale_integer(0),Ok(Interval{months:0,days:0,micros:0}));
        assert!(v.scale_integer(i64::MAX).is_err());
        assert!(Interval{months:i32::MAX,days:0,micros:0}.scale_integer(2).is_err());
        assert!(Interval{months:0,days:0,micros:i64::MIN}.scale_integer(-1).is_err());
    }
    #[test]
    fn fractional_scale_cascades_and_rounds(){
        let v=Interval{months:1,days:1,micros:0};
        assert_eq!(v.scale_float(0.5),Ok(Interval{months:0,days:15,micros:43_200_000_000}));
        assert_eq!(v.scale_float(-0.5),Ok(Interval{months:0,days:-15,micros:-43_200_000_000}));
        assert_eq!(Interval{months:0,days:0,micros:5}.scale_float(0.5),Ok(Interval{months:0,days:0,micros:2}));
        assert!(v.scale_float(f64::NAN).is_err());
        assert!(v.scale_float(f64::INFINITY).is_err());
    }
}


/// Temporal infinity uses reserved physical endpoints rather than a
/// floating-point conversion. DATE has a distinct 32-bit domain.
pub(crate) fn infinity_coordinate(ty:LogicalType,value:i64)->Option<bool>{
    match ty{
        LogicalType::Date=>Some(value==i64::from(i32::MIN)||value==i64::from(i32::MAX)),
        LogicalType::Timestamp|LogicalType::TimestampS|LogicalType::TimestampMs|
        LogicalType::TimestampNs|LogicalType::TimestampTz=>Some(value==i64::MIN||value==i64::MAX),
        _=>None,
    }
}

#[cfg(test)]
mod date_part_alias_and_infinity_tests{
    use super::*;
    #[test]
    fn documented_unit_synonyms(){
        use Part::*;
        let families:&[(Part,&[&str])]=&[
            (Year,&["year","years","y","yr","yrs"]),(Month,&["month","months","mon","mons"]),
            (Day,&["day","days","d","dayofmonth"]),(Week,&["week","weeks","w"]),
            (DayOfWeek,&["dow","dayofweek","weekday"]),(Hour,&["hour","hours","hr","hrs","h"]),
            (Minute,&["minute","minutes","min","mins","m"]),(Second,&["second","seconds","sec","secs","s"]),
            (Millisecond,&["millisecond","milliseconds","ms","msec","msecs","msecond","mseconds"]),
            (Microsecond,&["microsecond","microseconds","us","usec","usecs","usecond","useconds"]),
            (Decade,&["decade","decades","dec","decs"]),(Century,&["century","centuries","cent","c"]),
            (Millennium,&["millennium","millennia","millenniums","millenia","millenium","mil","mils"]),
        ];
        for (part,aliases) in families{for alias in *aliases{
            assert_eq!(Part::parse(alias),Some(*part));
            assert_eq!(Part::parse(&alias.to_ascii_uppercase()),Some(*part));
        }}
        assert_eq!(Part::parse("invalid unit"),None);
    }
    #[test]
    fn date_and_timestamp_endpoints_have_distinct_widths(){
        assert_eq!(infinity_coordinate(LogicalType::Date,i64::from(i32::MAX)),Some(true));
        assert_eq!(infinity_coordinate(LogicalType::Date,i64::from(i32::MIN)),Some(true));
        for ty in [LogicalType::Timestamp,LogicalType::TimestampS,LogicalType::TimestampMs,LogicalType::TimestampNs,LogicalType::TimestampTz]{
            assert_eq!(infinity_coordinate(ty,i64::MAX),Some(true));
            assert_eq!(infinity_coordinate(ty,i64::MIN),Some(true));
            assert_eq!(infinity_coordinate(ty,i64::from(i32::MAX)),Some(false));
            assert_eq!(infinity_coordinate(ty,0),Some(false));
        }
        assert_eq!(infinity_coordinate(LogicalType::Interval,i64::MAX),None);
    }
}
