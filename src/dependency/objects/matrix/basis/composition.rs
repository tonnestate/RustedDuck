//! Compose certified natural-valued tensor products without expanding
//! either operand. Coefficient arithmetic is signed; a uniform bound
//! certifies the representability of every output coordinate.
use super::{AlgebraicTensor,AlgebraicTensorResult,fold,safe};
use crate::dependency::{charge,DependencyError,Result,Value,MAX_ROWS};
use crate::{Error,Var};

#[derive(Clone,Debug,PartialEq,Eq)]
pub struct AlgebraicTensorComposition{
    pub result:AlgebraicTensorResult,
    pub shared_keys:usize,
    pub input_widths:(usize,usize),
    pub core_cells:usize,
    pub core_products:usize,
    pub output_cells_evaluated:usize,
    /// Arithmetic/coordinate work proxy, not elapsed time or RSS.
    pub work_units:usize,
}
struct Side<'a>{
    outer_var:Var,
    outer_keys:&'a [u64],
    inner_keys:&'a [u64],
    outer:&'a [Vec<i128>],
    inner:&'a [Vec<i128>],
    rank:usize,
    contracted_axis:usize,
    tensor:&'a AlgebraicTensor,
}
impl<'a> Side<'a>{
    fn new(t:&'a AlgebraicTensor,var:Var)->Result<Self>{
        let k=t.scope.binary_search(&var).map_err(|_|DependencyError::InvalidScope)?;
        let (outer,inner)=if k==0{(&t.right,&t.left)}else{(&t.left,&t.right)};
        Ok(Self{outer_var:t.scope[1-k],outer_keys:&t.keys[1-k],inner_keys:&t.keys[k],
            outer,inner,rank:t.rank,contracted_axis:k,tensor:t})
    }
    fn weight(&self,outer:usize,inner:usize)->Result<u128>{
        if self.contracted_axis==0{self.tensor.at(inner,outer)}else{self.tensor.at(outer,inner)}
    }
}
fn matches(a:&[u64],b:&[u64],left:&mut usize)->Result<Vec<(usize,usize)>>{
    charge(left,a.len().checked_add(b.len()).ok_or(DependencyError::WorkLimit)?)?;
    let mut out=Vec::new();let (mut i,mut j)=(0,0);
    while i<a.len()&&j<b.len(){
        match a[i].cmp(&b[j]){
            std::cmp::Ordering::Less=>i+=1,
            std::cmp::Ordering::Greater=>j+=1,
            std::cmp::Ordering::Equal=>{out.push((i,j));i+=1;j+=1;}
        }
    }
    Ok(out)
}
fn core(a:&Side<'_>,b:&Side<'_>,shared:&[(usize,usize)])->Option<Vec<Vec<i128>>>{
    let mut h=vec![vec![0i128;b.rank];a.rank];
    for &(i,j) in shared{
        for (p,row) in h.iter_mut().enumerate(){
            for (q,v) in row.iter_mut().enumerate(){
                *v=v.checked_add(a.inner[i][p].checked_mul(b.inner[j][q])?)?;
            }
        }
    }
    Some(h)
}
fn compressed(a:&Side<'_>,b:&Side<'_>,h:&[Vec<i128>])->Option<AlgebraicTensor>{
    let rank=a.rank.min(b.rank);
    let (u,v)=if a.rank<=b.rank{
        let ht=(0..b.rank).map(|q|(0..a.rank).map(|p|h[p][q]).collect::<Vec<_>>()).collect::<Vec<_>>();
        (a.outer.to_vec(),fold(b.outer,&ht,a.rank)?)
    }else{
        (fold(a.outer,h,b.rank)?,b.outer.to_vec())
    };
    safe(&u,&v,rank)?;
    // The exact natural-valued operand identities imply every
    // resulting coordinate is nonnegative, regardless of signed
    // intermediate coefficients. No arbitrary signed input is accepted.
    Some(if a.outer_var<b.outer_var{
        AlgebraicTensor{scope:[a.outer_var,b.outer_var],keys:[a.outer_keys.to_vec(),b.outer_keys.to_vec()],left:u,right:v,rank}
    }else{
        AlgebraicTensor{scope:[b.outer_var,a.outer_var],keys:[b.outer_keys.to_vec(),a.outer_keys.to_vec()],left:v,right:u,rank}
    })
}
fn scope(a:&Side<'_>,b:&Side<'_>)->Vec<Var>{
    if a.outer_var<b.outer_var{vec![a.outer_var,b.outer_var]}else{vec![b.outer_var,a.outer_var]}
}
/// Exact fallback evaluates only one output cell at a time. It does
/// not build the operand matrices or a JOIN intermediate. All terms
/// are nonnegative, so a checked natural overflow is definitive.
fn sparse(a:&Side<'_>,b:&Side<'_>,shared:&[(usize,usize)],left:&mut usize)->Result<(Value,usize)>{
    if shared.is_empty(){return Ok((Value::new(scope(a,b),std::iter::empty::<(Vec<u64>,u128)>())?,0));}
    let mut rows=Vec::new();let mut evaluated=0usize;
    let per_cell=shared.len().checked_mul(a.rank+b.rank+2).and_then(|n|n.checked_add(1)).ok_or(DependencyError::WorkLimit)?;
    for (i,&x) in a.outer_keys.iter().enumerate(){
        for (j,&y) in b.outer_keys.iter().enumerate(){
            charge(left,per_cell)?;
            evaluated+=1;
            let mut sum=0u128;
            for &(k,l) in shared{
                let p=a.weight(i,k)?.checked_mul(b.weight(j,l)?).ok_or(DependencyError::Arithmetic(Error::Overflow))?;
                sum=sum.checked_add(p).ok_or(DependencyError::Arithmetic(Error::Overflow))?;
            }
            if sum!=0{
                if rows.len()>=MAX_ROWS{return Err(DependencyError::SizeLimit);}
                rows.push((if a.outer_var<b.outer_var{vec![x,y]}else{vec![y,x]},sum));
            }
        }
    }
    Ok((Value::new(scope(a,b),rows)?,evaluated))
}
impl AlgebraicTensor{
    /// Compose two previously certified tensors along exactly one common
    /// variable. The caller chooses the operands (including their
    /// checkpoint provenance); this API does not merge MVCC versions.
    /// No implicit input expansion. A noncompact or arithmetically
    /// unsafe basis product uses a work-bounded exact sparse fallback.
    pub fn compose(&self,rhs:&Self,var:Var,max_work:usize)->Result<AlgebraicTensorComposition>{
        self.compose_impl(rhs,var,max_work,true)
    }
    pub(super) fn compose_only(&self,rhs:&Self,var:Var,max_work:usize)->Result<AlgebraicTensorComposition>{
        self.compose_impl(rhs,var,max_work,false)
    }
    fn compose_impl(&self,rhs:&Self,var:Var,max_work:usize,allow_sparse:bool)->Result<AlgebraicTensorComposition>{
        let a=Side::new(self,var)?;let b=Side::new(rhs,var)?;
        if a.outer_var==b.outer_var{return Err(DependencyError::InvalidScope);}
        let mut left=max_work;
        let shared=matches(a.inner_keys,b.inner_keys,&mut left)?;
        let mut report=AlgebraicTensorComposition{
            result:AlgebraicTensorResult::Sparse(Value::scalar(0)),shared_keys:shared.len(),
            input_widths:(a.rank,b.rank),core_cells:0,core_products:0,output_cells_evaluated:0,work_units:0,
        };
        let logical=a.outer_keys.len().checked_mul(b.outer_keys.len()).ok_or(DependencyError::SizeLimit)?;
        let rank=a.rank.min(b.rank);
        let outer=a.outer_keys.len().checked_add(b.outer_keys.len()).ok_or(DependencyError::SizeLimit)?;
        let stored=outer.checked_mul(rank).ok_or(DependencyError::SizeLimit)?;
        if !shared.is_empty()&&stored<logical{
            let cells=a.rank.checked_mul(b.rank).ok_or(DependencyError::WorkLimit)?;
            let products=shared.len().checked_mul(cells).ok_or(DependencyError::WorkLimit)?;
            // Charge the complete core and conservative fold / safety
            // scan allowance before trying signed arithmetic.
            let estimate=products.checked_mul(2)
                .and_then(|n|n.checked_add(outer.checked_mul(cells.checked_mul(4)?.checked_add(rank*4+4)?)?))
                .and_then(|n|n.checked_add(cells*4)).ok_or(DependencyError::WorkLimit)?;
            if !allow_sparse&&estimate>left{return Err(DependencyError::WorkLimit);}
            if estimate<=left{
                charge(&mut left,estimate)?;
                report.core_cells=cells;
                report.core_products=products;
                if let Some(t)=core(&a,&b,&shared).and_then(|h|compressed(&a,&b,&h)){
                    report.result=AlgebraicTensorResult::Compressed(t);
                    report.work_units=max_work-left;
                    return Ok(report);
                }
            }
        }
        if !allow_sparse{return Err(DependencyError::TensorCompressionUnavailable);}
        let (value,evaluated)=sparse(&a,&b,&shared,&mut left)?;
        report.result=AlgebraicTensorResult::Sparse(value);
        report.output_cells_evaluated=evaluated;
        report.work_units=max_work-left;
        Ok(report)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    // Positive natural values from signed coefficient vectors.
    fn tensor(scope:[Var;2],first:Vec<u64>,second:Vec<u64>,scale:i128)->AlgebraicTensor{
        let left=first.iter().map(|&x|vec![scale+x as i128,-1]).collect();
        let right=second.iter().map(|&y|vec![2+y as i128,1]).collect();
        AlgebraicTensor{scope,keys:[first,second],left,right,rank:2}
    }
    #[test]
    fn composition_retains_basis_on_shifted_sparse_domains(){
        let a=tensor([1,3],(0..20).collect(),(0..50).step_by(2).collect(),5);
        let b=tensor([2,3],(0..24).collect(),(7..60).step_by(3).collect(),4);
        let r=a.compose(&b,3,100_000).unwrap();
        let expected=a.materialize(500).unwrap().join_sum_out(&b.materialize(432).unwrap(),3).unwrap();
        let AlgebraicTensorResult::Compressed(t)=r.result else{panic!("expected compressed");};
        assert_eq!(r.shared_keys,7);
        assert_eq!(r.core_cells,4);assert_eq!(r.core_products,28);
        assert_eq!(r.output_cells_evaluated,0);
        assert_eq!(t.materialize(480).unwrap(),expected);
        assert_eq!(t.total_weight().unwrap(),expected.rows().values().sum());
        let next=tensor([2,4],(0..24).collect(),(0..18).collect(),3);
        let r=t.compose(&next,2,100_000).unwrap();
        let AlgebraicTensorResult::Compressed(t2)=r.result else{panic!("expected compressed chain");};
        assert_eq!(t2.materialize(360).unwrap(),expected.join_sum_out(&next.materialize(432).unwrap(),2).unwrap());
    }
    #[test]
    fn transpose_disjoint_small_and_overflow(){
        let a=tensor([3,5],vec![2,4,6],vec![1,2],5);
        let b=tensor([1,3],vec![0,1],vec![2,4,6],6);
        let r=a.compose(&b,3,1000).unwrap();
        let AlgebraicTensorResult::Sparse(v)=r.result else{panic!("expected sparse");};
        assert_eq!(v,a.materialize(6).unwrap().join_sum_out(&b.materialize(6).unwrap(),3).unwrap());
        let empty=tensor([1,3],vec![0,1],vec![7,9],6);
        let r=a.compose(&empty,3,1000).unwrap();
        assert_eq!(r.shared_keys,0);
        let AlgebraicTensorResult::Sparse(v)=r.result else{panic!("expected empty sparse");};
        assert_eq!(v.scope(),&[1,5]);assert!(v.rows().is_empty());
        assert!(matches!(a.compose(&b,3,0),Err(DependencyError::WorkLimit)));
        assert!(matches!(a.compose(&a,3,1000),Err(DependencyError::InvalidScope)));
        let big=AlgebraicTensor{scope:[1,3],keys:[vec![0],vec![2]],left:vec![vec![i128::MAX]],right:vec![vec![1]],rank:1};
        let rhs=AlgebraicTensor{scope:[3,4],keys:[vec![2],vec![0]],left:vec![vec![3]],right:vec![vec![1]],rank:1};
        assert!(matches!(big.compose(&rhs,3,1000),Err(DependencyError::Arithmetic(Error::Overflow))));
    }
    #[test]
    fn signed_core_failure_preserves_natural_fallback(){
        let huge=i128::MAX;
        let a=AlgebraicTensor{scope:[1,3],keys:[(0..8).collect(),vec![1]],
            left:vec![vec![0,1];8],right:vec![vec![huge,1]],rank:2};
        let b=AlgebraicTensor{scope:[3,4],keys:[vec![1],(0..8).collect()],
            left:vec![vec![huge,1]],right:vec![vec![0,1];8],rank:2};
        let r=a.compose(&b,3,100_000).unwrap();
        let AlgebraicTensorResult::Sparse(v)=r.result else{panic!("expected checked fallback");};
        assert_eq!(r.output_cells_evaluated,64);assert_eq!(v.rows().len(),64);
        assert!(v.rows().values().all(|&v|v==1));
    }
}
