//! Exact bounded integer matrix factorization by unimodular row operations.
//! No division of SQL values and no floating point. Failed arithmetic,
//! work limits or reconstruction leave the original plan untouched.
pub(super) const MAX_DIM:usize=32;
const MAX_WORK:usize=131_072;
type Matrix=Vec<Vec<i128>>;

pub(super) fn factor(matrix:&[Vec<i128>])->Option<(Matrix,Matrix)>{
    let m=matrix.len();let n=matrix.first()?.len();
    if m==0||n==0||m>MAX_DIM||n>MAX_DIM||matrix.iter().any(|r|r.len()!=n){return None;}
    let mut v=matrix.to_vec();
    let mut u=vec![vec![0i128;m];m];
    for i in 0..m{u[i][i]=1;}
    // Invariant: matrix = u*v. Elementary integer row operations on v
    // are compensated by inverse column operations on u.
    let mut rank=0usize;let mut work=0usize;
    for col in 0..n{
        if rank==m{break;}
        let Some(p)=(rank..m).find(|&i|v[i][col]!=0)else{continue;};
        v.swap(rank,p);for row in &mut u{row.swap(rank,p);}
        for i in rank+1..m{
            while v[i][col]!=0{
                work=work.checked_add(m+n)?;
                if work>MAX_WORK{return None;}
                let q=v[i][col].checked_div(v[rank][col])?;
                for k in 0..n{
                    let delta=q.checked_mul(v[rank][k])?;
                    v[i][k]=v[i][k].checked_sub(delta)?;
                }
                for row in &mut u{
                    let delta=q.checked_mul(row[i])?;
                    row[rank]=row[rank].checked_add(delta)?;
                }
                // Euclidean remainder decreases in magnitude.
                if v[i][col]!=0{
                    v.swap(rank,i);for row in &mut u{row.swap(rank,i);}
                }
            }
        }
        rank+=1;
    }
    if v[rank..].iter().any(|r|r.iter().any(|&x|x!=0)){return None;}
    v.truncate(rank);for row in &mut u{row.truncate(rank);}
    // Independent checked reconstruction certificate, entry by entry.
    for i in 0..m{for j in 0..n{
        let mut sum=0i128;
        for k in 0..rank{sum=sum.checked_add(u[i][k].checked_mul(v[k][j])?)?;}
        if sum!=matrix[i][j]{return None;}
    }}
    Some((u,v))
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn exact_rank_without_rational_coefficients(){
        for (m,r) in [
            (vec![vec![2,4],vec![3,6]],1),
            (vec![vec![2,1,3],vec![1,2,3],vec![3,3,6]],2),
            (vec![vec![0,-2],vec![0,3]],1),
            (vec![vec![0,0],vec![0,0]],0),
            (vec![vec![0,1],vec![1,0]],2),
            (vec![vec![1,-2,3,4]],1),
        ]{
            let (u,v)=factor(&m).unwrap();assert_eq!(v.len(),r);
            for i in 0..m.len(){for j in 0..m[0].len(){
                assert_eq!((0..r).map(|k|u[i][k]*v[k][j]).sum::<i128>(),m[i][j]);
            }}
        }
        assert!(factor(&[vec![-1],vec![i128::MIN]]).is_none());
        assert!(factor(&[vec![1;MAX_DIM+1]]).is_none());
    }
    #[test]
    fn generated_low_rank_matrices_reconstruct(){
        let mut seed=31u64;
        let mut value=||{seed=seed.wrapping_mul(6364136223846793005).wrapping_add(1);((seed>>32)%11) as i128-5};
        for r in 1..=4{
            for _ in 0..40{
                let a:Matrix=(0..6).map(|_|(0..r).map(|_|value()).collect()).collect();
                let b:Matrix=(0..r).map(|_|(0..5).map(|_|value()).collect()).collect();
                let m:Matrix=(0..6).map(|i|(0..5).map(|j|(0..r).map(|k|a[i][k]*b[k][j]).sum()).collect()).collect();
                let (u,v)=factor(&m).unwrap();
                assert!(v.len()<=r);
                for i in 0..6{for j in 0..5{
                    assert_eq!((0..v.len()).map(|k|u[i][k]*v[k][j]).sum::<i128>(),m[i][j]);
                }}
            }
        }
    }
}
