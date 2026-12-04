//! Runtime rank factorization of the Fourier frontier.
//! For every live frequency f, write its row state S[f,:] = C[f,:] B.
//! The next transfer uses B M_g instead of M_g. All future frequencies
//! keep their original keys, so suffix pruning and exact cancellation
//! are unchanged. Only the current incoming bond is compressed.
use super::{Spectrum,charge,checked_size};
use crate::tensor::{rank_certificate::factor_runtime,MAX_DIM};
use crate::gf2::{Gf2Error,dynamic::BitVector};

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct FrontierRankPolicy{
    pub max_rows:usize,
    /// Numeric coefficient scratch, excluding keys, input maps and
    /// allocator overhead. Full-rank temporary sizes are admitted.
    pub scratch_cells:usize,
    pub discovery_work:usize,
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct FrontierRankStats{
    pub attempted:usize,
    pub compressed:usize,
    pub removed_dimensions:usize,
    pub discovery_work:usize,
    pub transform_work:usize,
}

pub(super) struct ReducedFrontier{
    pub(super) rank:usize,
    pub(super) states:Spectrum,
    pub(super) matrices:Spectrum,
}

fn factor_cost(rows:usize,bond:usize,right:usize,spectra:usize)->Option<usize>{
    // Factor transposed state matrix and keep both output maps while
    // building them. Bound with the original bond width, not its rank.
    let cells=rows.checked_mul(bond)?;
    let matrix=bond.checked_mul(right)?.checked_mul(spectra)?;
    cells.checked_mul(4)?.checked_add(bond.checked_mul(bond)?)?
        .checked_add(matrix.checked_mul(2)?)
}

/// A failed or unprofitable discovery consumes only its bounded trial
/// allowance. The input state and transfer matrices are immutable.
pub(super) fn attempt(live:&Spectrum,spectrum:&Spectrum,left:usize,right:usize,
    admissible_pairs:usize,policy:FrontierRankPolicy,remaining:&mut usize,
    work:&mut usize,stats:&mut FrontierRankStats)->Option<ReducedFrontier>
{
    let rows=live.len();
    if left<=1||left>MAX_DIM||rows==0||rows>policy.max_rows.min(128)||right==0
        ||live.values().any(|v|v.len()!=left)
        ||spectrum.values().any(|v|v.len()!=left.checked_mul(right).unwrap_or(0)){
        return None;
    }
    let scratch=factor_cost(rows,left,right,spectrum.len())?;
    if scratch>policy.scratch_cells{return None;}
    // Count only matrix-vector arithmetic saved on candidates which
    // actually pass the certified suffix test, not all candidate pairs.
    let best_savings=admissible_pairs.checked_mul(left-1)?.checked_mul(right)?.checked_mul(2)?;
    let min_transform=spectrum.len().checked_mul(left)?.checked_mul(right)?.checked_mul(2)?;
    let cap=best_savings.checked_sub(min_transform)?.min(*remaining)
        .min(policy.discovery_work).min(*work/4);
    if cap==0{return None;}
    let mut trial=cap;
    let factor=(||{
        charge(&mut trial,checked_size(rows,left).ok()?).ok()?;
        // A = S^T = U V, hence S = V^T U^T.
        let mut matrix=vec![vec![0i128;rows];left];
        for (i,v) in live.values().enumerate(){for j in 0..left{matrix[j][i]=v[j];}}
        factor_runtime(&matrix,policy.scratch_cells,&mut trial)
    })();
    let spent=cap-trial;
    charge(work,spent).ok()?;
    *remaining=remaining.checked_sub(spent)?;
    stats.discovery_work=stats.discovery_work.checked_add(spent)?;
    if spent!=0{stats.attempted+=1;}
    let (u,v)=factor?;
    let rank=v.len();
    if rank==0||rank>=left{return None;}
    let transform=spectrum.len().checked_mul(left)?.checked_mul(rank)?.checked_mul(right)?
        .checked_mul(2)?.checked_add(rows.checked_mul(rank)?)?;
    let saved=admissible_pairs.checked_mul(left-rank)?.checked_mul(right)?.checked_mul(2)?;
    if spent.checked_add(transform)?>=saved||transform>*remaining{return None;}
    // Reserve the ordinary remaining transfer arithmetic for this
    // stage, so an overflow in the optional rewrite can fall back.
    let baseline=live.len().checked_mul(spectrum.len())?
        .checked_add(admissible_pairs.checked_mul(
            left.checked_mul(right)?.checked_mul(2)?.checked_add(right)?)?)?;
    if transform>work.checked_sub(baseline)?{return None;}
    charge(work,transform).ok()?;
    *remaining=remaining.checked_sub(transform)?;
    stats.transform_work=stats.transform_work.checked_add(transform)?;
    let mut states=Spectrum::new();
    for (i,key) in live.keys().enumerate(){
        let state:Vec<_>=(0..rank).map(|h|v[h][i]).collect();
        if state.iter().any(|&x|x!=0){states.insert(key.clone(),state);}
    }
    let mut matrices=Spectrum::new();
    for (key,m) in spectrum{
        let mut out=vec![0i128;rank.checked_mul(right)?];
        for h in 0..rank{for r in 0..right{
            let mut sum=0i128;
            for l in 0..left{
                sum=sum.checked_add(u[l][h].checked_mul(m[l*right+r])?)?;
            }
            out[h*right+r]=sum;
        }}
        if out.iter().any(|&x|x!=0){matrices.insert(key.clone(),out);}
    }
    stats.compressed+=1;
    stats.removed_dimensions=stats.removed_dimensions.checked_add(left-rank)?;
    Some(ReducedFrontier{rank,states,matrices})
}

#[cfg(test)]
mod tests{
    use super::*;
    fn policy()->FrontierRankPolicy{
        FrontierRankPolicy{max_rows:128,scratch_cells:16384,discovery_work:100000}
    }
    fn key(i:usize)->BitVector{BitVector::from_words(8,vec![i as u64]).unwrap()}

    #[test]
    fn exact_frequency_states_and_matrices_reconstruct_every_product(){
        let live:Spectrum=(0..64).map(|i|(key(i),(0..12).map(|j|
            (i as i128-30)*(j as i128+1)).collect())).filter(|(_,v):&(_,Vec<i128>)|
            v.iter().any(|&x|x!=0)).collect();
        let spectrum:Spectrum=(0..8).map(|i|(key(i),(0..12*6)
            .map(|j|(i as i128+j as i128)%7-3).collect())).collect();
        let mut work=1000000;let mut remaining=100000;let mut stats=FrontierRankStats::default();
        let reduced=attempt(&live,&spectrum,12,6,live.len()*spectrum.len(),
            policy(),&mut remaining,&mut work,&mut stats).unwrap();
        assert_eq!(reduced.rank,1);
        assert_eq!(stats.compressed,1);
        for (f,s) in &live{for (g,m) in &spectrum{for r in 0..6{
            let expected=(0..12).map(|l|s[l]*m[l*6+r]).sum::<i128>();
            let actual=match (reduced.states.get(f),reduced.matrices.get(g)){
                (Some(a),Some(b))=>(0..reduced.rank).map(|l|a[l]*b[l*6+r]).sum(),
                _=>0,
            };
            assert_eq!(actual,expected);
        }}}
    }

    #[test]
    fn frontier_rank_discovery_respects_scratch_and_work_limits(){
        let live:Spectrum=(0..8).map(|i|(key(i),vec![1,2,3])).collect();
        let spectrum:Spectrum=(0..8).map(|i|(key(i),vec![1;12])).collect();
        let mut stats=FrontierRankStats::default();let mut remaining=10000;
        let mut work=100000;
        assert!(attempt(&live,&spectrum,3,4,64,
            FrontierRankPolicy{scratch_cells:0,..policy()},&mut remaining,&mut work,&mut stats).is_none());
        assert_eq!(work,100000);
        assert_eq!(stats.attempted,0);
        assert!(attempt(&live,&spectrum,3,4,0,policy(),
            &mut remaining,&mut work,&mut stats).is_none());
        assert_eq!(work,100000);
    }
}
