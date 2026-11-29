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
pub fn format_date(days:i32)->String{
    if days==i32::MAX{return "infinity".into();}
    if days==i32::MIN{return "-infinity".into();}
    let z=i64::from(days)+EPOCH;
    let era=z.div_euclid(146097);let doe=z.rem_euclid(146097);
    let yoe=(doe-doe/1460+doe/36524-doe/146096)/365;
    let y=yoe+era*400;let doy=doe-(365*yoe+yoe/4-yoe/100);
    let mp=(5*doy+2)/153;let d=doy-(153*mp+2)/5+1;
    let m=mp+if mp<10{3}else{-9};let y=y+i64::from(m<=2);
    if y<=0{format!("{:04}-{m:02}-{d:02} (BC)",1-y)}
    else{format!("{y:04}-{m:02}-{d:02}")}
}
pub(crate) fn date_predicate(column:usize,op:Compare,text:&str)->Result<Predicate,String>{
    Ok(Predicate::Atom(Atom::Compare{column,op,value:Some(i64::from(parse_date(text)?))}))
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
