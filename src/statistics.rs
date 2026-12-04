
//! Mergeable centered second moments for paired integer observations.
//! Integer origins are retained until differences are taken, preserving
//! unit spacing even near the endpoints of the BIGINT domain.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub(crate) enum Statistic{VarPop,VarSamp,StddevPop,StddevSamp,CovarPop,CovarSamp,Corr,Slope,Intercept,R2,Count,AvgX,AvgY,Sxx,Syy}
impl Statistic{
   pub(crate) fn parse(s:&str)->Option<Self>{Some(match s{
       "var_pop"=>Self::VarPop,"var_samp"|"variance"=>Self::VarSamp,
       "stddev_pop"=>Self::StddevPop,"stddev_samp"|"stddev"=>Self::StddevSamp,
       "covar_pop"=>Self::CovarPop,"covar_samp"|"regr_sxy"=>Self::CovarSamp,"corr"=>Self::Corr,
       "regr_slope"=>Self::Slope,"regr_intercept"=>Self::Intercept,"regr_r2"=>Self::R2,
       "regr_count"=>Self::Count,"regr_avgx"=>Self::AvgX,"regr_avgy"=>Self::AvgY,"regr_sxx"=>Self::Sxx,"regr_syy"=>Self::Syy,_=>return None,
   })}
   pub(crate) fn name(self)->&'static str{match self{
       Self::VarPop=>"var_pop",Self::VarSamp=>"var_samp",Self::StddevPop=>"stddev_pop",Self::StddevSamp=>"stddev_samp",
       Self::CovarPop=>"covar_pop",Self::CovarSamp=>"covar_samp",Self::Corr=>"corr",Self::Slope=>"regr_slope",
       Self::Intercept=>"regr_intercept",Self::R2=>"regr_r2",Self::Count=>"regr_count",Self::AvgX=>"regr_avgx",Self::AvgY=>"regr_avgy",Self::Sxx=>"regr_sxx",Self::Syy=>"regr_syy",
   }}
   pub(crate) fn arity(self)->usize{if matches!(self,Self::VarPop|Self::VarSamp|Self::StddevPop|Self::StddevSamp){1}else{2}}
}
#[derive(Clone,Copy,Debug,Default)]
pub(crate) struct PairMoments{
   pub count:u128,
   ox:i64,oy:i64,
   mx:f64,my:f64,
   xx:f64,yy:f64,xy:f64,
}
impl PairMoments{
   /// Add m copies of (x0 + dx*i, y0 + dy*i), 0 <= i < n.
   /// No row enumeration; exact counts, integer endpoint checks, then
   /// centered floating moments in the SQL DOUBLE result domain.
   pub(crate) fn add_affine(&mut self,x0:i64,dx:i64,y0:i64,dy:i64,n:u128,m:u128)->Option<()>{
       if n==0||m==0{return Some(());}
       let last=i128::try_from(n-1).ok()?;
       for (a,d) in [(x0,dx),(y0,dy)]{
           i64::try_from(i128::from(a).checked_add(i128::from(d).checked_mul(last)?)?).ok()?;
       }
       let count=n.checked_mul(m)?;
       let nf=n as f64;
       let center=(n-1) as f64*0.5;
       let q=(count as f64)*((n-1) as f64)*(nf+1.0)/12.0;
       let dx=dx as f64;let dy=dy as f64;
       self.merge(Self{count,ox:x0,oy:y0,mx:dx*center,my:dy*center,xx:dx*dx*q,yy:dy*dy*q,xy:dx*dy*q})
   }
   /// The selected-index moments are integer-exact. Compute the central
   /// numerator before conversion to DOUBLE, avoiding cancellation.
   pub(crate) fn add_selected_affine(&mut self,x0:i64,dx:i64,y0:i64,dy:i64,n:i128,sum:i128,pairs:i128)->Option<()>{
       if n==0{return Some(());}
       if n<0{return None;}
       let square=pairs.checked_mul(2)?.checked_add(sum)?;
       let central=n.checked_mul(square)?.checked_sub(sum.checked_mul(sum)?)?;
       if central<0{return None;}
       let count=u128::try_from(n).ok()?;
       let center=sum as f64/n as f64;
       let q=central as f64/n as f64;
       let dx=dx as f64;let dy=dy as f64;
       self.merge(Self{count,ox:x0,oy:y0,mx:dx*center,my:dy*center,xx:dx*dx*q,yy:dy*dy*q,xy:dx*dy*q})
   }
   /// Repeating observations scales counts and central sums, not means.
   pub(crate) fn repeated(mut self,m:u128)->Option<Self>{
       if m==0||self.count==0{return Some(Self::default());}
       self.count=self.count.checked_mul(m)?;
       let w=m as f64;
       self.xx*=w;self.yy*=w;self.xy*=w;
       if [self.xx,self.yy,self.xy].iter().any(|v|!v.is_finite()){return None;}
       Some(self)
   }
   /// Cartesian product of two valid univariate profiles. Centered
   /// cross sum is zero inside a product; merge adds between-key terms.
   pub(crate) fn cartesian(x:Self,y:Self)->Option<Self>{
       if x.count==0||y.count==0{return Some(Self::default());}
       let count=x.count.checked_mul(y.count)?;
       let xx=x.xx*y.count as f64;let yy=y.yy*x.count as f64;
       if !xx.is_finite()||!yy.is_finite(){return None;}
       Some(Self{count,ox:x.ox,oy:y.oy,mx:x.mx,my:y.my,xx,yy,xy:0.0})
   }
   /// Finalize exact shifted raw observations only after contraction.
   /// All cancellation in the central numerator occurs in checked
   /// integer arithmetic, before conversion to the DOUBLE domain.
   pub(crate) fn from_shifted_raw(count:u128,ox:i64,oy:i64,sx:i128,sy:i128,sxx:i128,syy:i128,sxy:i128)->Option<Self>{
       if count==0{return Some(Self::default());}
       let n=i128::try_from(count).ok()?;
       let centered=|square:i128,a:i128,b:i128|->Option<i128>{
           n.checked_mul(square)?.checked_sub(a.checked_mul(b)?)
       };
       let xx=centered(sxx,sx,sx)?;
       let yy=centered(syy,sy,sy)?;
       let xy=centered(sxy,sx,sy)?;
       if xx<0||yy<0{return None;}
       let nf=count as f64;
       Some(Self{count,ox,oy,mx:sx as f64/nf,my:sy as f64/nf,xx:xx as f64/nf,yy:yy as f64/nf,xy:xy as f64/nf})
   }
   pub(crate) fn merge(&mut self,b:Self)->Option<()>{
       if b.count==0{return Some(());}
       if self.count==0{*self=b;return Some(());}
       let count=self.count.checked_add(b.count)?;
       let dx=(i128::from(b.ox)-i128::from(self.ox)) as f64+b.mx-self.mx;
       let dy=(i128::from(b.oy)-i128::from(self.oy)) as f64+b.my-self.my;
       let weight=b.count as f64/count as f64;
       let cross=self.count as f64*weight;
       let next=Self{count,ox:self.ox,oy:self.oy,mx:self.mx+dx*weight,my:self.my+dy*weight,
           xx:self.xx+b.xx+dx*dx*cross,yy:self.yy+b.yy+dy*dy*cross,xy:self.xy+b.xy+dx*dy*cross};
       if [next.mx,next.my,next.xx,next.yy,next.xy].iter().any(|v|!v.is_finite()){return None;}
       *self=next;Some(())
   }
   pub(crate) fn value(&self,kind:Statistic)->Option<f64>{
       use Statistic::*;
       if self.count==0{return None;}
       let n=self.count as f64;
       let sample=||if self.count>1{Some((self.count-1) as f64)}else{None};
       let corr=||if self.xx==0.0||self.yy==0.0{f64::NAN}else{(self.xy/self.xx.sqrt()/self.yy.sqrt()).clamp(-1.0,1.0)};
       let slope=||if self.xx==0.0{None}else{Some(self.xy/self.xx)};
       Some(match kind{
           VarPop=>self.yy/n,VarSamp=>self.yy/sample()?,
           StddevPop=>(self.yy/n).sqrt(),StddevSamp=>(self.yy/sample()?).sqrt(),
           CovarPop=>self.xy/n,CovarSamp=>self.xy/sample()?,Corr=>corr(),
           Slope=>slope()?,Intercept=>{
               let k=slope()?;
               (-k).mul_add(self.ox as f64,self.oy as f64)+(-k).mul_add(self.mx,self.my)
           },
           R2=>if self.xx==0.0{return None;}else if self.yy==0.0{1.0}else{let r=corr();r*r},
           Count=>n,AvgX=>self.ox as f64+self.mx,AvgY=>self.oy as f64+self.my,Sxx=>self.xx/sample()?,Syy=>self.yy/sample()?,
       })
   }
}
#[cfg(test)]
mod tests{
   use super::*;
   #[test]
   fn exact_spacing_near_bigint_limits(){
       let mut p=PairMoments::default();
       p.add_affine(1,1,i64::MAX-3,1,4,3).unwrap();
       assert_eq!(p.count,12);
       assert_eq!(p.value(Statistic::VarPop),Some(1.25));
       assert_eq!(p.value(Statistic::Slope),Some(1.0));
       assert!((p.value(Statistic::Corr).unwrap()-1.0).abs()<1e-14);
   }
   #[test]
   fn weighted_merges_and_singletons(){
       let mut p=PairMoments::default();
       p.add_affine(1,1,10,-2,3,2).unwrap();
       p.add_affine(1,1,20,3,2,1).unwrap();
       let data=[(1.,10.),(2.,8.),(3.,6.),(1.,10.),(2.,8.),(3.,6.),(1.,20.),(2.,23.)];
       let mx=data.iter().map(|p|p.0).sum::<f64>()/8.0;
       let my=data.iter().map(|p|p.1).sum::<f64>()/8.0;
       let v=data.iter().map(|p|(p.1-my)*(p.1-my)).sum::<f64>()/8.0;
       let c=data.iter().map(|p|(p.0-mx)*(p.1-my)).sum::<f64>()/7.0;
       assert!((p.value(Statistic::VarPop).unwrap()-v).abs()<1e-12);
       assert!((p.value(Statistic::CovarSamp).unwrap()-c).abs()<1e-12);
       let mut q=PairMoments::default();
       assert_eq!(q.value(Statistic::VarPop),None);
       q.add_affine(0,1,7,1,1,1).unwrap();
       assert_eq!(q.value(Statistic::VarPop),Some(0.0));
       assert_eq!(q.value(Statistic::VarSamp),None);
       assert!(q.value(Statistic::Corr).unwrap().is_nan());
   }
}
