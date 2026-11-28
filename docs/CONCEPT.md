# RustedDuck — independent database architecture

## Objective
Build a native Rust database with DuckDB and MariaDB as equal public compatibility targets. pgRust is a source of architectural concepts, not implementation code. No upstream database is embedded to substitute for the native engine. The performance objective is less work, less memory movement and faster necessary work. No universal speedup is assumed.

## Design order
1. Exact algebraic reduction: exploit factorization, projection, variable elimination and safe composition before physical execution.
2. Exact reuse: snapshot-aware predicate and computation reuse; combine cached results only under explicit semantic conditions.
3. Native execution: a typed low-level IR, operator fusion, vectorized kernels, adaptive interpretation versus native compilation, and bounded code caching. x86-64 and AArch64 are targets.
4. Storage: a shared transactional/analytical store, adaptive row and column layout, immutable compressed segments, pruning and versioned changes. Avoid duplicate full stores by default.
5. Resource governance: one budget for query work, caches and compilation, with backpressure, bounded allocations and later spill support. Small requests must not be forced through expensive compilation.
6. Transactions: durability, recovery, visibility, concurrency, error behavior and isolation must be established before production use.
7. Interfaces: DuckDB embedded interfaces and MariaDB wire protocol and SQL. The dialect contract governs every earlier stage, not only the interface stage.

The stages are implementation priorities, not a claim that the stages are finished. Compatibility and resource constraints apply throughout. See [COMPATIBILITY.md](COMPATIBILITY.md).

## References and evidence
- PNP-001 [17584](https://github.com/tonnestate/FruitStack-Eval/blob/cc/pnp001-research-graph-export-20261127/results/PNP-001-research-graph-export/proofs/proofbook/seq-17584-c7e046579afcd374.md): universal weighted semiring representation, CLAIMED.
- PNP-001 [17585](https://github.com/tonnestate/FruitStack-Eval/blob/cc/pnp001-research-graph-export-20261127/results/PNP-001-research-graph-export/proofs/proofbook/seq-17585-3eb6c8310994bead.md): structural overlap constraints for particular representations, CLAIMED; not a universal execution cost bound.
- PNP-001 [T38](https://github.com/tonnestate/FruitStack-Eval/blob/cc/pnp001-research-graph-export-20261127/results/PNP-001-research-graph-export/proofs/documents/theory/T38-observable-spaces-exact-abstraction-2026-11-17.md): preservation of observations under exact abstraction; construction and evaluation costs are separate.
- pgRust commit [df8a9bb](https://github.com/malisper/pgrust/tree/df8a9bb44e98dc01f54e383affe3980aaaef0d49): [decomposition](https://github.com/malisper/pgrust/blob/df8a9bb44e98dc01f54e383affe3980aaaef0d49/crates/gravity/decompose/src/lib.rs), [adaptive compiler backend](https://github.com/malisper/pgrust/blob/df8a9bb44e98dc01f54e383affe3980aaaef0d49/crates/gravity/backend/src/lib.rs), [condition cache](https://github.com/malisper/pgrust/blob/df8a9bb44e98dc01f54e383affe3980aaaef0d49/crates/gravity/hosts/src/ops/scan/pgrc/cond_cache.rs), [memory budget](https://github.com/malisper/pgrust/blob/df8a9bb44e98dc01f54e383affe3980aaaef0d49/crates/gravity/hosts/src/memory_budget.rs). Architectural references only; no code imported.

The initial mathematical primitives below are justified by elementary finite distributivity, independent of the status of the research claims. We do not assume P != NP, a novel lower bound or efficient evaluation of every universal representation.

## First implementation: boundary marginalization and multiway contraction

Let factors F_i have finite scopes X_i. Keep output variables R and sum over all remaining variables. A private variable v belongs to exactly one scope X_j and is not in R. By distributivity,

    sum_v product_i F_i = (sum_v F_j) product_{i != j} F_i.

The other factors are independent of v. Repeating this argument permits all private dimensions in one factor to be marginalized in a single projection. No enumeration of unrelated combinations is required. Values with equal projected keys are combined by addition.

When a bucket contains only unary factors F_1(k), ..., F_m(k), their contraction is

    Z = sum_k product_i F_i(k).

Only the intersection of supports contributes. Iterate the smallest support and look up each key in the other factors. This avoids intermediate pairwise join tables. With BTreeMap indexes already present, the lookup work is at most O(n_min * sum_i log(1+n_i)) for m >= 2 (plus arithmetic); no claim about full SQL latency is made.

Example: A(k,a) and B(k,b), with only k shared and a,b unobserved, reduce to A'(k) and B'(k). An exact count is the sum of products of their multiplicities. One thousand rows on each side for one key need not produce one million pairs. Scanning the input rows and constructing summaries still has a cost. This is a known distributive transformation, not a novelty claim.

Implementation:
- Factor::project: simultaneous exact marginalization.
- evaluate_projected: automatic private-variable elimination, followed by deterministic support-product-based selection of shared variables.
- unary bucket contraction: smallest-support traversal with exact key matching.
- Factor::join_sum_out: push elimination of a private variable ahead of joining.

The first core operates on finite sparse factors, Boolean or checked u128 weights, and exact non-null domain identifiers. NULL and three-valued predicates, collations, volatile expressions, SQL-visible errors, integer overflow policy, outer joins and floating-point semantics are not implemented. Checked arithmetic can reject an unrepresentable intermediate even if a different plan would succeed. A binder must admit only semantically safe rewrites; the core is not a SQL compatibility implementation.

The heuristic is deliberately small; it is not a guarantee of optimal contraction cost. Sparse maps, join intermediates and allocations are not yet globally memory bounded. Native storage, SQL parsing, protocol, MVCC, JIT and result caching are not implemented by this change.

No copied pgRust source, new dependencies, CI, cloud jobs or benchmark runs.

## Second implementation: exact predicate reuse with three-valued logic

The condition cache in pgRust motivates reuse on immutable data. PNP-001 T38 motivates preserving the full set of observations needed by subsequent operations rather than keeping only a final acceptance bit. RustedDuck independently implements a concrete representation for SQL's three truth values.

For a fixed row universe let T(P) and F(P) be the disjoint sets where predicate P is true or false. Unknown is the complement of their union. The exact identities under SQL three-valued logic are:

    T(P AND Q) = T(P) intersect T(Q)
    F(P AND Q) = F(P) union F(Q)
    T(P OR Q)  = T(P) union T(Q)
    F(P OR Q)  = F(P) intersect F(Q)
    T(NOT P)   = F(P)
    F(NOT P)   = T(P)

These follow directly from the truth tables and preserve NULL semantics. In particular NOT cannot be implemented as complementing only the TRUE mask. On W = ceil(n/64) words, each binary composition performs 2W bitwise operations plus allocation and traversal; only atomic misses scan input values. This is a known logical representation, not a claim of novel mathematics.

Implemented in src/predicate.rs:
- Immutable owned block of nullable signed 64-bit columns; all columns share one row universe.
- Exact structural keys for integer comparisons and IS NULL, no fingerprint-only equality.
- Two disjoint bitmaps, unknown implicit, padding zero; WHERE selection and three counts.
- AND, OR and NOT compose the already computed masks without rereading column values on cache hits.
- FIFO admission/eviction limited by both resident entry count and bitmap payload bytes. Zero entry limit disables caching. Stats report atomic hits, misses and resident payload.

The owner of the cache also owns the immutable input. No caller can inject a mask or transfer entries between blocks; a changed input/visibility must create a new block. This is a snapshot-local primitive, not MVCC or a global snapshot identity system. External handles, map overhead, input data and composite allocations are not included in the bitmap budget. The expression tree evaluator is recursive; production depth limits and typed SQL admission remain outstanding. Only total integer comparisons, IS NULL and logical combinations are admitted. Volatile expressions, SQL errors, coercions, collations, other types and persistent data are not implemented. No copied upstream code, new dependencies, CI or cloud jobs.

## Third implementation: exact semantic quotient contraction

Research transfer: PNP-001 T38 (exact observable abstraction), 17924 (semantic block normalization), 17584 (finite semiring representation) and 18353 (distinguish equality classes from basis reduction). See the [fixed research snapshot](https://github.com/tonnestate/FruitStack-Eval/tree/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export). The identity below is independently justified by distributivity, not by an unproved complexity claim.

Let A(x,k) and B(k,y) be sparse factors in a commutative semiring, with disjoint remaining scopes x and y, and k the sole shared variable to eliminate. Missing rows are zero. On the common key support define k ~ j iff A(x,k) = A(x,j) for every x, including weights, not just support. Then

    sum_k A(x,k) B(k,y)
      = sum_C A(x,k_C) (sum_{k in C} B(k,y)).

Proof: partition the finite sum by equality classes C, replace A by its constant profile within each class, and distribute multiplication over the sum. Keys absent on either side contribute zero. This preserves bag multiplicities and Boolean existence in exact arithmetic.

Implementation in src/quotient.rs:
- The smaller factor supplies profiles, ordered lexicographically by projected coordinates (removing a fixed coordinate preserves row order within one key).
- Hashes are only candidate filters; full coordinates and weights are compared with Eq before merging. A bounded collision chain triggers fallback rather than unsafe equality or excessive comparison work.
- Only matched keys enter classes. The opposite factor is preaggregated per class; the class representative is contracted against its aggregate exactly once.
- Automatic admission in Factor::join_sum_out, also reached from the existing elimination engine. The initial optimization is limited to a binary contraction whose only shared variable is eliminated; other joins retain their existing path.
- Small inputs, insufficient estimated savings, no repeated profiles, excessive hash collisions, or an arithmetic error in the optional route fall back to ordinary contraction. The integer threshold is an initial heuristic, not benchmark-calibrated. Profile discovery scans and allocates indexes and may cost more than it saves; no claim of universal speedup.

For the existing direct path, the number of matching pair products is P = sum_k |A_k| |B_k|. For the quotient path it is Q = sum_C |A_{k_C}| |sum_{k in C} B_k| (support sizes after aggregation). For nonnegative multiplicities Q <= P; with repeated opposite-side boundary keys Q can be substantially smaller. Example: 1,000 matched keys, 10 distinct left profiles, 100 rows per left and right profile, and identical right support within each class: P=10,000,000 and Q=100,000. Input scans, exact grouping, opposite aggregation and final output accumulation are additional work. These are operation counts, not measured latency.

No quotienting of observable join keys, no SQL NULL/collation or floating-point rewrite, no cross-snapshot assumptions, and no global memory cap. Checked intermediate arithmetic can differ by plan; arithmetic failure of the optional route retries the original path. SQL-visible error preservation still requires typed admission. Linear basis reduction, functional substitution beyond private projection, and more general multiway quotients remain separate work. No copied upstream source or external dependency.
