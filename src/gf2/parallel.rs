//! Bounded scoped execution of independent exact algebraic jobs.
//! Work is admitted before spawning. Workers pull the largest eligible
//! job, subject to the common scratch allowance. No detached threads,
//! external runtime, approximate results or unsafe code are required.
use super::Gf2Error;
use std::sync::{Condvar,Mutex};

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct ParallelBudget{
    pub workers:usize,
    pub states:usize,
    /// Concurrent scratch payload in u64 words. This excludes thread
    /// stacks, allocator metadata, immutable plans and result storage.
    pub scratch_words:usize,
}

impl ParallelBudget{
    /// Explicit opt-in; use the host's available logical parallelism,
    /// capped to avoid uncontrolled thread creation.
    pub fn for_host(states:usize,scratch_words:usize)->Self{
        let workers=std::thread::available_parallelism().map(|n|n.get()).unwrap_or(1).min(64);
        Self{workers,states,scratch_words}
    }
}

#[derive(Clone,Copy,Debug,Default,Eq,PartialEq)]
pub struct ParallelStats{
    pub workers:usize,
    pub jobs:usize,
    pub states:usize,
    pub peak_scratch_words:usize,
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub(crate) struct Job{
    pub states:usize,
    pub scratch_words:usize,
    pub estimated_cost:u128,
}

struct Queue<T>{
    pending:Vec<usize>,
    results:Vec<Option<Result<T,Gf2Error>>>,
    scratch:usize,
    peak:usize,
}

/// All jobs are admitted as a batch. All admitted jobs run, even if a
/// sibling fails; errors are returned in original job order. Workers
/// are scoped and the calling thread also executes jobs. If creating
/// a worker fails, existing workers and the caller drain the queue.
pub(crate) fn execute<T:Send,F:Fn(usize)->Result<T,Gf2Error>+Sync>(
    jobs:&[Job],budget:ParallelBudget,run:F
)->Result<(Vec<T>,ParallelStats),Gf2Error>{
    if jobs.is_empty(){return Ok((Vec::new(),ParallelStats::default()));}
    if budget.workers==0{return Err(Gf2Error::StateBudget);}
    let mut total=0usize;
    for job in jobs{
        total=total.checked_add(job.states).ok_or(Gf2Error::StateBudget)?;
        if total>budget.states||job.scratch_words>budget.scratch_words{
            return Err(Gf2Error::StateBudget);
        }
    }
    let mut pending:Vec<_>=(0..jobs.len()).collect();
    pending.sort_by(|&a,&b|jobs[b].estimated_cost.cmp(&jobs[a].estimated_cost)
        .then_with(||a.cmp(&b)));
    let queue=Mutex::new(Queue{
        pending,results:(0..jobs.len()).map(|_|None).collect(),
        scratch:0,peak:0,
    });
    let wake=Condvar::new();
    let worker=||{
        loop{
            let i={
                let mut q=queue.lock().unwrap_or_else(|e|e.into_inner());
                loop{
                    if q.pending.is_empty(){return;}
                    let available=budget.scratch_words-q.scratch;
                    if let Some(position)=q.pending.iter().position(|&i|jobs[i].scratch_words<=available){
                        let i=q.pending.remove(position);
                        q.scratch+=jobs[i].scratch_words;
                        q.peak=q.peak.max(q.scratch);
                        break i;
                    }
                    // Every job fits the entire allowance. If none
                    // currently fits, another worker holds a reservation.
                    q=wake.wait(q).unwrap_or_else(|e|e.into_inner());
                }
            };
            // Release the reservation even if an internal worker panics.
            // A panic is an execution failure, never an exact zero.
            let value=std::panic::catch_unwind(std::panic::AssertUnwindSafe(||run(i)))
                .unwrap_or(Err(Gf2Error::NonIntegral));
            let mut q=queue.lock().unwrap_or_else(|e|e.into_inner());
            q.scratch-=jobs[i].scratch_words;
            q.results[i]=Some(value);
            wake.notify_all();
        }
    };
    let requested=budget.workers.min(64).min(jobs.len());
    let workers=std::thread::scope(|scope|{
        let mut started=1;
        for _ in 1..requested{
            match std::thread::Builder::new().spawn_scoped(scope,&worker){
                Ok(_)=>started+=1,
                Err(_)=>break,
            }
        }
        worker();
        started
    });
    let q=queue.into_inner().unwrap_or_else(|e|e.into_inner());
    if !q.pending.is_empty()||q.scratch!=0{return Err(Gf2Error::NonIntegral);}
    let values=q.results.into_iter().map(|r|r.ok_or(Gf2Error::NonIntegral)?)
        .collect::<Result<Vec<_>,_>>()?;
    Ok((values,ParallelStats{workers,jobs:jobs.len(),states:total,peak_scratch_words:q.peak}))
}

/// Explicit policy for independent-factor parallelization. The minimum
/// estimated work is a heuristic threshold, not a measured latency bound.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct ParallelPolicy{
    pub execution:ParallelBudget,
    pub preparation:super::incremental::PrepareBudget,
    pub profile:super::incremental::CostProfile,
    pub minimum_jobs:usize,
    pub minimum_estimated_work:u128,
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct ParallelContraction{
    pub value:u128,
    pub rank:usize,
    pub stats:ParallelStats,
}

/// Admit an independent prepared contraction only when enough distinct
/// components and estimated work justify threads. Declines may use the
/// caller's existing serial exact route. The preparation allowance does
/// not cap all temporary elimination memory.
pub fn try_contract(width:usize,blocks:&[super::dynamic::DynamicWeight<'_>],
    policy:ParallelPolicy)->Result<Option<ParallelContraction>,Gf2Error>
{
    let minimum=policy.minimum_jobs.max(2);
    if policy.execution.workers<2||blocks.len()<minimum{return Ok(None);}
    let preparation=super::incremental::PrepareBudget{
        states_per_block:policy.preparation.states_per_block.min(policy.execution.states),
        ..policy.preparation
    };
    let mut plan=super::incremental::PreparedNetwork::prepare(width,blocks,
        policy.profile,preparation)?;
    let count=plan.plans().count();
    let cost=plan.plans().fold(0u128,|a,p|a.saturating_add(p.estimated_cost));
    if count<minimum||cost<policy.minimum_estimated_work{return Ok(None);}
    let (value,_,stats)=plan.evaluate_parallel(policy.execution)?;
    Ok(Some(ParallelContraction{value,rank:plan.rank(),stats}))
}

#[cfg(test)]
mod tests{
    use super::*;
    use std::sync::atomic::{AtomicUsize,Ordering};

    #[test]
    fn bounded_parallel_queue_preserves_result_order_and_scratch_cap(){
        let jobs:Vec<_>=(0..24).map(|i|Job{states:1,scratch_words:1+i%4,
            estimated_cost:(24-i) as u128}).collect();
        let live=AtomicUsize::new(0);
        let budget=ParallelBudget{workers:4,states:24,scratch_words:5};
        let (values,stats)=execute(&jobs,budget,|i|{
            let n=jobs[i].scratch_words;
            assert!(live.fetch_add(n,Ordering::SeqCst)+n<=5);
            std::thread::yield_now();
            live.fetch_sub(n,Ordering::SeqCst);
            Ok(i*i)
        }).unwrap();
        assert_eq!(values,(0..24).map(|i|i*i).collect::<Vec<_>>());
        assert_eq!(stats.states,24);
        assert!(stats.peak_scratch_words<=5);
        assert!((1..=4).contains(&stats.workers));
    }

    #[test]
    fn preflight_declines_before_any_job_and_errors_are_ordered(){
        let jobs=[Job{states:2,scratch_words:3,estimated_cost:1};3];
        let calls=AtomicUsize::new(0);
        let run=|_|{calls.fetch_add(1,Ordering::SeqCst);Ok(0u128)};
        let mut b=ParallelBudget{workers:2,states:5,scratch_words:3};
        assert_eq!(execute(&jobs,b,run),Err(Gf2Error::StateBudget));
        b.states=6;b.scratch_words=2;
        assert_eq!(execute(&jobs,b,run),Err(Gf2Error::StateBudget));
        assert_eq!(calls.load(Ordering::SeqCst),0);
        b.scratch_words=3;
        assert_eq!(execute(&jobs,b,|i|if i==0{Err::<u128,_>(Gf2Error::Overflow)}
            else{Err(Gf2Error::StateBudget)}),Err(Gf2Error::Overflow));
    }

    #[test]
    fn panic_releases_reservation_and_never_becomes_a_value(){
        let jobs=[Job{states:1,scratch_words:1,estimated_cost:1};4];
        let b=ParallelBudget{workers:3,states:4,scratch_words:1};
        let calls=AtomicUsize::new(0);
        let result=execute(&jobs,b,|i|{
            calls.fetch_add(1,Ordering::SeqCst);
            if i==0{panic!("injected worker failure");}
            Ok(i)
        });
        assert_eq!(result,Err(Gf2Error::NonIntegral));
        assert_eq!(calls.load(Ordering::SeqCst),4);
    }

    #[test]
    fn policy_declines_small_or_coupled_jobs_and_admits_independent_work(){
        use crate::gf2::{dynamic::{BitVector,DynamicWeight},incremental::{CostProfile,PrepareBudget}};
        let forms:Vec<_>=(0..4).map(|i|[BitVector::from_indices(4,&[i]).unwrap()]).collect();
        let blocks:Vec<_>=forms.iter().map(|f|DynamicWeight{forms:f,weights:&[1,2]}).collect();
        let policy=ParallelPolicy{
            execution:ParallelBudget{workers:4,states:16,scratch_words:64},
            preparation:PrepareBudget{basis_words:128,states_per_block:16},
            profile:CostProfile::default(),minimum_jobs:2,minimum_estimated_work:0,
        };
        let r=try_contract(4,&blocks,policy).unwrap().unwrap();
        assert_eq!(r.value,81);
        assert_eq!(r.stats.jobs,4);
        assert_eq!(try_contract(4,&blocks[..1],policy),Ok(None));
        assert_eq!(try_contract(4,&blocks,ParallelPolicy{minimum_estimated_work:u128::MAX,..policy}),Ok(None));
        let coupled=[DynamicWeight{forms:&forms[0],weights:&[1,2]},
            DynamicWeight{forms:&forms[0],weights:&[2,1]}];
        assert_eq!(try_contract(4,&coupled,policy),Ok(None));
    }
}
