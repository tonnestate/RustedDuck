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

## Fourth implementation: functional selector substitution

Source: PNP-001 [18289, selector elimination as substitution](https://github.com/tonnestate/FruitStack-Eval/blob/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export/proofs/proofbook/seq-18289-28a77139cb10bad0.md) and [17919, hybrid elimination](https://github.com/tonnestate/FruitStack-Eval/blob/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export/proofs/proofbook/seq-17919-88d7b1b9cc3a7eeb.md). The following finite semiring transfer has an elementary direct proof and does not rely on any open complexity result.

Let H(D,v) be a factor with at most one nonzero entry in v for each determinant assignment d, so H(d,v) = 0 except possibly at v=f(d), with weight h(d). Let each remaining bucket factor G_i contain both D and v. Then on their remaining scopes,

    sum_v H(d,v) product_i G_i(d,v,x_i)
      = h(d) product_i G_i(d,f(d),x_i).

If f is undefined, the left side is zero; the reduced factors omit that determinant. Proof: at most one summand is nonzero. No normalization, division, field characteristic or cancellation is required. H's weight must appear once, not once per dependent factor. The other factors may share additional variables; the identity is pointwise on the full remaining assignment. Every factor can be restricted and projected independently because its own remaining coordinates include D. Within each reduced factor distinct surviving source keys cannot become identical: their omitted value is determined by the retained D.

Implementation:
- src/substitution.rs selects the smallest structurally eligible defining factor, then verifies its actual sparse support is functional. If two distinct selected values exist for a determinant, fallback is mandatory. The selection heuristic is incomplete and does not search for every possible functional dependency.
- It builds a determinant-to-value map, keeps the original selector weight once as a separate factor, and filters each other factor using the same mapping. Missing determinants and incompatible selected values are removed. A zero selector remains zero.
- Each factor loses v and retains its other coordinates. No product or joined intermediate is created. The resulting factor vector replaces the entire v-bucket in eliminate(); factors outside the bucket are unchanged. Existing unary and ordinary contraction paths remain available.

With m bucket factors and N total sparse rows, at most N rows survive and no pairwise product is performed at the substitution stage. Map construction and lookups cost O(N log(1+|support(H)|)) key operations (plus coordinate comparisons, copying and output map insertions, whose cost is O(N log(1+N)) key operations). Subsequent contraction still has its own costs and may be large if the requested output is large. Example: two dependent factors each have r rows for a shared determinant and its unique selected value. A materialized product would have r^2 combinations for that determinant; the substitution keeps the original two r-row boundaries until the remaining query determines what to compute. This is a known finite distributive/functional-dependency principle; novelty and runtime improvements are not claimed.

Initial restriction: the determinant must be present in every other bucket factor. Introducing new determinant dimensions, symbolic affine functions, FD closure across relations, SQL catalog constraints and NULL-aware SQL admission are not yet implemented. The selector may be partial. Input weights are preserved without arithmetic in this step; later checked operations can still overflow. SQL-visible error behavior needs separate admission. No upstream code copied, new dependencies, global memory cap, CI or cloud resources.

## Fifth implementation: exact primitive-ray basis reduction

Research reference: [PNP-001 18353](https://github.com/tonnestate/FruitStack-Eval/blob/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export/proofs/proofbook/seq-18353-2b62fbed6e24823d.md) distinguishes partitioning original summands from linear basis reduction. The implementation here takes a first, restricted step beyond equality classes. It is not arbitrary rank factorization.

For a nonzero finite profile A_k in N^X, define g_k as the GCD of its positive weights and U_k=A_k/g_k coordinatewise. Two profiles on the same support are proportional by a positive rational scalar iff their primitive integer vectors coincide. Proof: if A_j=(p/q)A_k with p,q coprime positive integers, q divides every coordinate of A_k, hence q divides g_k, and g_j=(p/q)g_k. Dividing by the respective GCDs gives the same primitive vector. The converse follows by multiplying the shared primitive vector by the two integer scales. Zero coordinates are implicit and zero profiles do not contribute.

Partition the matching keys by U_k. Then by finite distributivity,

    sum_k A_k(x) B_k(y)
      = sum_C U_C(x) [sum_{k in C} g_k B_k(y)].

This is an exact nonnegative integer factorization A=UV, with V[C,k]=g_k when k belongs to C, zero otherwise. The columns U_C are primitive-ray representatives, not necessarily linearly independent; the number of rays is not in general the matrix rank. For example (2,4,6), (3,6,9), (5,10,15) become one vector (1,2,3) with coefficients 2,3,5. No floating-point arithmetic, negative counts, matrix inversion, rational materialization, or cancellation is used.

The existing quotient path now computes the GCD, fingerprints primitive profiles, checks normalized coordinates and weights exactly, then transfers integer scales to the opposite factors. Equality-only behavior remains for Boolean and other semirings without an explicit exact natural-weight interface. Fingerprint values are never interpreted as weights. The automatic path is restricted to the same binary sole-shared-variable contraction as before. Checked overflow or failed admission retries the existing contraction. The implementation counts both scale and contraction multiplications in its uncalibrated admission heuristic, but GCD, hashing, allocation and data movement costs also matter.

For K matching keys and profiles of d nonzero coordinates on each side, with a single primitive ray and identical opposite support, the pair-product path uses K*d*d multiplications. The primitive-ray path uses d*d final multiplications plus at most K*d scale multiplications and K*d GCD/normalization inputs, along with index and aggregation work. Example K=1000,d=100: 10,000,000 pair multiplications versus at most 110,000 scale and final multiplications. Not a benchmark; the speed advantage depends on the data. The implementation normalizes the smaller factor only; it may miss proportional profiles on the other side.

General linear combinations across different primitive rays, arbitrary exact rank factorization, SQL arithmetic/overflow semantics, and a global memory budget remain open. No upstream implementation code or external dependency is added.

## Sixth implementation: bounded exact sparse linear basis reduction

Source: [PNP-001 T1, corrected section 1 and Satz 1–2](https://github.com/tonnestate/FruitStack-Eval/blob/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export/proofs/documents/theory/T1-ie-compression-and-barrier.md), [18353](https://github.com/tonnestate/FruitStack-Eval/blob/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export/proofs/proofbook/seq-18353-2b62fbed6e24823d.md), and T38's distinction between dimension and construction cost. Use the mathematical mechanism directly, not the CNF/colouring representation or a new proof-search programme.

For the existing binary contraction with sole shared key k, write each natural-number profile A_k as a vector over Q. Process profiles sequentially. An ordered basis u_1,...,u_r has distinguished pivot coordinates p_i with u_i(p_i)=1 and u_j(p_i)=0 for j>i. Reduce a profile by c_i = residual(p_i), residual -= c_i*u_i. If a nonzero residual remains, choose its first nonzero coordinate p and value c, append residual/c as a new basis vector and record coefficient c. The new basis vector is zero at all earlier pivots. Inductively each profile equals sum_i c_ik*u_i; later-added vectors have coefficient zero for older profiles. Basis independence follows from the triangular pivot matrix. Without resource or arithmetic rejection this produces an exact rank factorization of the matched left profiles over Q, not just a partition into rays.

Accumulate W_i(y) = sum_k c_ik B_k(y) online, then output Z(x,y) = sum_i u_i(x) W_i(y). This is associativity/distributivity over Q. W_i and u_i may have negative or fractional coordinates; only the final result is a natural-number multiplicity. Example: profiles (1,0,1), (0,1,1), (1,1,2) have three primitive rays but rank two. The third is the sum of the first two, so Z = u_1(B_1+B_3)+u_2(B_2+B_3). No rounding, SVD, modular collision, or statistical assumption.

Implementation:
- src/basis.rs: sparse checked rational arithmetic with cross-cancellation, incremental echelon basis and online opposite-side accumulation; no dense matrix and no explicit coefficient matrix.
- The existing equality/primitive-ray quotient gets first opportunity. If it declines or encounters a checked arithmetic error, try exact linear reduction; otherwise use ordinary contraction.
- Admission requires explicit natural-weight semantics, disjoint remaining scopes and at least three matched profiles. The first implementation caps rank at eight, total input rows at 100,000, and a sparse-coordinate work allowance at min(baseline/2, 2,000,000), where baseline is the ordinary matched pair count. Smaller or low-pair-count queries skip it. The caps are design choices, not measured optimums. Index building, key widths, map allocations, rational bit costs and the already attempted quotient are not fully represented by this heuristic; it is not a global memory or time guarantee.
- Checked i128 numerator/denominator arithmetic declines on overflow, and only nonnegative integral results convertible through the exact natural-number interface are published. All intermediates are local; rejection leaves the original factors intact. The implementation does not support arbitrary precision or rational-valued SQL. Some representable u128 results may require the ordinary path because of the internal signed limit.

The algebraic operation count for the final contraction changes from sum_k |A_k||B_k| to sum_i |u_i||W_i|; construction, signed arithmetic, fill-in, aggregation and final conversion also cost work. A low rank alone does not guarantee acceleration. The existing bounded primitive-ray path is cheaper when applicable; rank reduction is attempted only as a secondary strategy. This is the first actual general linear-combination mechanism for a restricted contraction, not full tensor-train execution or a database-wide basis planner.

Research reuse policy: adopt a PNP-001 construction only when it preserves the requested SQL observables and has a credible cost advantage. Keep direct access and conventional execution paths where they are cheaper. Do not expand data into universal SAT/graph gadgets merely to apply a theorem. No external dependencies or upstream source copied.

## Seventh implementation: relational coordinate substitution, the useful affine special case

Source: [PNP-001 17919](https://github.com/tonnestate/FruitStack-Eval/blob/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export/proofs/proofbook/seq-17919-88d7b1b9cc3a7eeb.md), exact substitution of a determined coordinate in a linear system with nonlinear residual constraints. Also [17921](https://github.com/tonnestate/FruitStack-Eval/blob/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export/proofs/proofbook/seq-17921-0c475fd9fa0e6e97.md) and [17924](https://github.com/tonnestate/FruitStack-Eval/blob/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export/proofs/proofbook/seq-17924-dc77ccdc81ec5fd1.md), exact block-local recoding. These results concern specific finite-field systems, not arbitrary SQL or opaque encoded identifiers. We use only the directly applicable substitution principle, generalized to verified partial bijections on finite relational supports.

Let H(d,v) be nonzero only on the graph of a partial bijection f, with H(d,f(d))=h(d). For arbitrary bucket factors G_i containing v, possibly not containing d, the identity is

    sum_v H(d,v) product_i G_i(v,x_i)
      = h(d) product_i G_i(f(d),x_i).

If a G_i also contains d, its existing d coordinate must agree. Missing selector assignments are zero. Since f is injective on its domain, a sparse row of G_i with v in its image can be rekeyed by d=f^-1(v) uniquely, without enumerating any domain or duplicating a row. Rows outside the image are discarded. When G_i already contains d, keep only rows agreeing with the inverse and drop v. The inverse injectivity ensures surviving projected/rekeyed rows do not collide. Preserve H's weight as its own factor on d exactly once.

An invertible affine relation v=a*d+b on an explicitly defined domain is one example. A general partial bijection is equally valid; no numerical meaning is assumed for u64 identifiers. The full F3 affine-subspace/complement-union algorithm is deliberately not ported: ordinary SQL bags are not F3 counts, and building SAT/colouring encodings or enumerating affine regions may cost more than the query itself. No speed claim follows merely from the research representation theorem.

Implementation extends src/substitution.rs with try_rekey. It runs only if the existing functional selector path declines, there are at least three factors in the elimination bucket, and a binary selector has a determinant missing from at least one other factor. It inspects the smallest such selector, verifies both directions on actual support, builds the inverse map, and independently rekeys the residual factors. Ambiguous/non-injective mappings decline; all factors remain intact on rejection. No new dimension is added beyond replacing the removed coordinate by the existing determinant, and no new intermediate row combinations are generated. Factor scopes outside the bucket remain unchanged. Candidate selection and the three-factor threshold are intentionally conservative, not measured optimums.

For a selector H with s rows and total bucket input N, inverse construction/probing costs O(N log(1+s)) map operations, with additional output insertions O(N log(1+N)), key copying and memory allocation. At most N rows survive. With H having one matching pair and two dependent factors with r rows each, a direct materialized bucket product would have r^2 rows, whereas the new path retains the two r-row boundaries and one selector row until the subsequent operations actually require their product. A later full output may still require r^2 rows. The optimization is most useful when later projection or aggregation can consume the retained factors separately. No global memory limit or measured runtime improvement is claimed.

This implements a relational specialization of hybrid elimination, not a general affine constraint solver. SQL metadata, NULLs, type coercions, arithmetic relations on decoded values and foreign-key validation remain separate obligations. No external dependencies, new infrastructure or upstream source imported.

## Eighth implementation: one adaptive mathematical execution planner

The user-directed design principle is to use the research mechanism only when it preserves semantics and is likely to reduce actual work. The PNP-001 T38 and T66 cost distinctions (construction, representation and evaluation) motivate the separation between a cheap admission probe and an exact kernel. No universal SAT or graph encoding is built. This section supersedes earlier sequential-admission descriptions and threshold policies where they conflict.

src/planner.rs owns the following decisions:
- Global elimination order: use the existing Cartesian support-product upper bound and break ties with the number of distinct remaining boundary variables, rather than counting repeated scope widths. This is an inexpensive structural heuristic, not a globally optimal hypergraph optimizer.
- Private variables still project early. Single-factor and all-unary buckets go directly to their specialized execution. Other buckets select at most one structurally eligible functional selector (ordinary substitution or verified inverse rekeying); the chosen kernel checks the actual support. On rejection, contract conventionally, with independent admission at the final binary contraction.
- Binary contraction: the advanced kernels require disjoint remaining scopes and exactly one shared eliminated key. Cheap scope, input-size and Cartesian upper-bound checks precede any indexing. For eligible pairs, build the two key-slice indexes once; calculate exact matched pair count P=sum_k |A_k||B_k| and the number of matching keys. The selected kernel borrows these indexes, and fallback can use the same indexes without building them again.
- Sample at most 16 evenly spaced matching keys in key order, with at most 4096 sampled rows on the smaller side. If at least one quarter of sampled profiles duplicate an earlier exact or primitive-ray profile, choose the quotient. Otherwise, when natural-weight semantics are available and the input and P justify it, probe the rank of the sample projected to at most 16 coordinates modulo the prime 65521. Choose exact rational basis reduction only if 0 < sampled rank <= 8 and it is strictly below sample size. Otherwise use direct contraction. The prime-field probe is an inexpensive heuristic, NOT a proof of rational rank or equivalence. Every selected optimized kernel must establish its full exact transformation; failed admission, rank/work cap or checked arithmetic returns to direct contraction, never to the other expensive kernel.
- The direct route through prepared slices uses the original semiring arithmetic. A checked failure retries the existing ordinary contraction order. Error behavior of arbitrary SQL expressions remains a separate typed-admission obligation.

Current policy limits are deliberate engineering choices, not calibrated constants: indexed optional input at most 250,000 rows, basis at most 100,000 rows, minimum input 128 rows, pair count greater than 4 times input for quotient and 8 times input for basis, sample rank at most eight, and the previous exact basis work cap. Large inputs, wide samples, small contractions and samples with no promising structure bypass advanced reduction. The bound is on sample rows and coordinate count, not the full allocator/RSS or key comparison cost. Exact pair statistics and indexes are linear in row count apart from map operations; small queries bypass that expense. The full quotient path and rational kernel retain their own arithmetic and work admission. Samples can miss beneficial patterns or suggest a kernel that rejects: correctness does not depend on sampling, and no global speedup is promised.

This is a local mathematical planner for the existing factor engine, not yet SQL cost-based optimization, join enumeration, a native compiler or resource governance. No third-party dependencies, copied upstream code, CI or cloud resources. A global optimizer with statistics, typed semantics, cost calibration and native execution remains future work.

## Ninth implementation: native column blocks and fused query execution

Architecture references, concepts only: [DuckDB execution format](https://duckdb.org/docs/current/internals/vector), [DuckDB internals overview](https://duckdb.org/docs/preview/internals/overview), [pgRust Gravity](https://github.com/malisper/pgrust) and [Gravity compiler design](https://malisper.me/programming-at-light-speed/). DuckDB describes vector/chunk execution and pushing chunks through operators; Gravity describes compiled pipeline execution. RustedDuck independently implements its own safe Rust data and execution types. No source code, dependency or compatibility claim is imported from either project.

The direct path is deliberately not a universal algebra interpreter:
- Immutable i64 column vectors now contain contiguous values and an optional independent validity bitmap. The old nullable-column constructor remains available; all-valid columns omit the bitmap. PredicateBlock retains its own exact atomic-mask cache and three-valued predicates. Native blocks have up to 2048 rows (initial engineering choice, not a benchmark optimum).
- Table::scan pushes borrowed projected block views to a caller-provided sink. Predicates are checked against the schema, including empty tables; WHERE retains only TRUE. Selection uses all-row iteration or set-bit iteration, with no copy of projected columns and no joined row materialization. Views are borrowed, not persistent.
- Table::aggregate directly executes COUNT(*), COUNT(column), checked i128 SUM, MIN and MAX in typed block loops. COUNT uses bitmap population counts; SUM/MIN/MAX ignore NULL and return NULL for an empty/non-NULL-free input. This is a core integer semantic subset, not a claim about exact dialect return types or overflow errors. Multiple aggregates scan the selected rows separately within a block. No explicit SIMD or JIT yet.
- inner_join_counts provides a restricted physical join/aggregation bridge. Bind equal i64 coordinates to shared variables, validate sorted unique variable bindings and projection, push filters into each scan, and omit unobservable private coordinates before constructing sparse factors. Count duplicate rows as exact u128 weights. A shared NULL coordinate is excluded by ordinary inner-equality semantics. A private retained NULL is explicitly unsupported (no reserved sentinel in the full i64 domain). Full-domain signed values are encoded by an order-preserving sign-bit XOR bijection. The existing evaluate_projected planner chooses exact substitution, quotient, rank or conventional contraction as appropriate. Returned factors retain weighted group keys; caller must decode them and interpret the absent scalar row as zero for count. No SQL parser, outer joins, arbitrary expression evaluation or general nullable grouping is implied.
- Sources are in memory. There is no global memory limit, spill, parallel scheduler, MVCC, persistence or compiled IR. Push callbacks may have consumed prior blocks before an error; this is not a transactional output interface. The direct scan and aggregation path avoids factor-table conversion entirely. The join path still uses BTreeMap factor materialization per source, which can be costly; future typed physical planning must choose direct joins when more appropriate.

The transfer follows PNP-001 17584 (finite factor representation) and T38 (retain only observable dimensions), using their efficient applicable consequences rather than graph gadget construction. No new dependencies, CI or cloud resources. Performance remains unmeasured.

## Tenth implementation: retrospective DuckDB / pgRust execution review

See [the architecture review](EXECUTION_REVIEW.md) for all previous core components, exact support pruning, native hash lookup, zone-based predicate resolution and run collapse. No external source code or dependencies are imported. These physical improvements complement the existing mathematical planner; no measured runtime advantage is claimed.

## Eleventh implementation: bound pipeline IR and exact shared-expression execution

Research-first design: [DuckDB internals](https://duckdb.org/docs/1.4/internals/overview) separates column binding from push-based chunk execution. [Gravity](https://malisper.me/programming-at-light-speed/) progressively lowers a plan through multiple IRs; [Neumann, VLDB 2011](https://portal.fis.tum.de/en/publications/efficiently-compiling-efficient-query-plans-for-modern-hardware/) motivates data-centric code generation. The first independent RustedDuck step is an executable bound IR, not machine-code generation or a clone of either system. PNP-001 T38 motivates retaining exact observables and sharing equivalent representations only under established semantics.

FilterProgram compiles the supported total nullable-integer predicate tree into a topologically ordered instruction DAG. It interns exact subexpressions and applies only commutativity and idempotence of AND/OR in the admitted three-valued logic. For each row, a truth value is represented by (t,f), where UNKNOWN=(0,0). AND(a,b)=(t_a & t_b, f_a | f_b), OR(a,b)=(t_a | t_b, f_a & f_b), NOT(a)=(f_a,t_a). These identities prove the rewrites and wordwise execution directly; the excluded middle is not used. Atom masks are loaded once per distinct atom from the immutable block, reusing its exact cache/zone-map resolution. A one-atom program returns the original mask directly. Other programs compute each distinct composite once per bitmap word, using two reusable u64 registers per instruction, and materialize only the final composite mask. Atomic masks remain materialized; the current IR interpreter still dispatches instructions per word. It has no compiled machine code, register allocation or explicit SIMD. For W bitmap words, D unique instructions, A unique atoms, the composite scratch storage is O(D+W) words versus O(D*W) if all intermediate masks are retained; atom masks cost O(A*W). Compilation traverses the input tree once with structural interning, not arbitrary Boolean equivalence search. Compilation and execution costs depend on expression shape.

PreparedScan and PreparedAggregate bind the current nullable-i64 schema by width. Projection preserves order and duplicates; identical aggregate operations share one state, then scatter results back to all requested positions. The ordinary scan/aggregate methods lower once per call, and prepared plans can be reused by callers. The join-count path also uses the compiled filter during its input scan, then invokes the existing exact mathematical planner. All-true filter results use the contiguous selection path; empty masks skip blocks. No new dependency, no native backend selected, no upstream source copied. Schema width is sufficient only for the current homogeneous native integer schema; typed catalog bindings and version invalidation are future requirements. No compiler invocation or measured performance claim is implied.

## Twelfth implementation: native specialized kernels before JIT

Research decision: [Kersten et al., PVLDB 2018](https://portal.fis.tum.de/de/publications/everything-you-always-wanted-to-know-about-compiled-and-vectorize/) compares compiled and vectorized execution and finds workload-dependent advantages. [Umbra Flying Start](https://link.springer.com/article/10.1007/s00778-020-00643-4) addresses compilation latency; [TPDE](https://arxiv.org/abs/2505.22610) adapts a low-latency compiler backend to custom SSA IR; [Gravity](https://malisper.me/programming-at-light-speed/) combines native compilation with pipeline execution. [DuckDB internals](https://duckdb.org/docs/current/internals/overview) uses push-based vectors. [Cranelift](https://cranelift.dev/) is a Rust code generator; [TPDE's build documentation](https://docs.tpde.org/) requires C++20. Prefer Cranelift as the initial future native JIT candidate, not an installed or validated backend. Do not incur JIT cost for operations already well covered by precompiled kernels. The existing safe core forbids unsafe code; actual native code mapping/invocation will require a separately audited boundary and version/target validation. No dependency added in this step.

Implementation: predicate comparison chooses one monomorphized Rust closure/kernel per operation outside the row loop. Dense comparison produces packed truth bits, intersects with exact validity, and derives false bits as valid & !truth. This preserves three-valued semantics and live tail bits without per-row NULL/operation dispatch. Zone-map and cache fast paths remain first. No explicit SIMD or measured automatic vectorization claim.

PreparedAggregate groups distinct operations by column. COUNT uses validity/selection intersection and popcount. For SUM/MIN/MAX, one of seven const-generic fold kernels is selected per block, combining the requested value observations in one scan. This retains the existing checked i128 SUM and output order; nonconstant sums are updated in input order, while errors discard the local query result. For fully selected blocks MIN/MAX are exactly the stored non-NULL extrema, so no value scan is needed for them. If a column's exact extrema coincide at v, every valid value equals v; for any selected subset with n valid rows, SUM=v*n, MIN=MAX=v when n>0, otherwise NULL. This is a sufficient-statistic specialization of the exact observable abstraction principle in PNP-001 T38, not a new general theorem. A block has <=2048 i64 values, so its constant product fits i128; adding identical signed values is monotonic, making the final checked addition equivalent to repeated checked additions for overflow. COUNT does not read values. No additional persistent column metadata is needed. The ordinary filter and mathematical join paths remain available.

For a nonconstant filtered column with SUM, MIN and MAX, the old pipeline could make three value traversals; the new pipeline makes one, with separate bitmap count if requested. For a constant block, none of those three aggregates needs value-array access during query execution. Actual speed and compiler auto-vectorization are unmeasured. No native JIT, new infrastructure, CI, or copied upstream code. Current Rust toolchain is unavailable in the implementation environment.

## Thirteenth implementation: optional hardware-adaptive SIMD comparisons

DuckDB's [execution format](https://duckdb.org/docs/current/internals/vector) uses 2048-tuple vectors and contiguous flat storage, while its [FAQ](https://duckdb.org/faq) explicitly favors compiler auto-vectorization over hand-coded SIMD for portability. Retain the portable Rust kernels by default. Add an opt-in explicit-simd Cargo feature for nullable i64 comparisons only, with runtime AVX2 detection on x86-64 and NEON detection on little-endian AArch64. No hardware-specific build flags or external dependencies. References: Rust core::arch [AVX2 signed comparison](https://doc.rust-lang.org/stable/core/arch/x86_64/fn._mm256_cmpgt_epi64.html), [movemask](https://doc.rust-lang.org/stable/core/arch/x86_64/fn._mm256_movemask_pd.html), [AArch64 intrinsics](https://doc.rust-lang.org/stable/core/arch/aarch64/index.html).

The native path is reached only after cache and exact uniform/zone-map resolution. It packs four signed i64 comparison lanes per AVX2 group or two per NEON group; scalar tails and bounded live bits are preserved. EQ, LT and GT suffice; NE, GE and LE are their respective complements on valid rows. For raw comparison bits R and live validity V, TRUE=R & V and FALSE=~R & V; UNKNOWN is neither. This exact Boolean identity preserves the PNP-001 observable-reduction approach and three-valued predicates. Raw comparison masks are written into the existing output buffer, not a third bitmap. Small columns (<64 values) and unsupported hardware fall back to the existing portable kernel. The threshold is provisional; NEON bit extraction and runtime checks may outweigh gains.

The previous crate-wide forbid(unsafe_code) becomes deny(unsafe_code) with a single local exception in the feature-gated src/simd.rs, plus deny(unsafe_op_in_unsafe_fn). Unsafe loads are bounded by full lane groups, use valid slice pointers and run only after feature detection; no pointer escapes, and the mathematical and query cores remain safe Rust. This is a source-level safety rationale, not an independent audit. The opt-in feature is not enabled by default until compilation, correctness and comparative throughput are validated. No explicit SIMD aggregation, AVX-512, native JIT or performance claim. No new dependency or copied upstream code.

## Fourteenth implementation: compressed vector execution with Vortex as architectural donor

Donor inspection pinned to Vortex commit 9b1d41b5fdd8146720d3760f51ed34b566b32d30 (Apache-2.0):
- [Dictionary comparison](https://github.com/vortex-data/vortex/blob/9b1d41b5fdd8146720d3760f51ed34b566b32d30/vortex-array/src/arrays/dict/compute/compare.rs): evaluate constant predicates on dictionary values and reuse codes; decline when the dictionary is larger than the logical input.
- [Sequence comparison](https://github.com/vortex-data/vortex/blob/9b1d41b5fdd8146720d3760f51ed34b566b32d30/encodings/sequence/src/compute/compare.rs): use monotonicity and equality intersections instead of expansion.
- [Sequence extrema](https://github.com/vortex-data/vortex/blob/9b1d41b5fdd8146720d3760f51ed34b566b32d30/encodings/sequence/src/compute/min_max.rs): derive extrema from endpoints.
- [Vortex execution](https://docs.vortex.dev/developer-guide/internals/execution) and [DuckDB vector formats](https://duckdb.org/docs/1.5/internals/vector): logical/physical separation and encoding-specialized kernels.

These mechanisms are independently implemented for RustedDuck's restricted nullable-i64 core. No Vortex source file, runtime, dependency, or file-format compatibility is imported. The complete VPS specification was not available; the reported FruitStack RUSTEDDUCK-RESEARCH-001 findings and the supplied selection-moment identity are used only where the assumptions can be established here. No uncalibrated cache or bandwidth threshold is promoted to an optimum.

Column storage is a tagged Flat, Constant, Affine or Dictionary representation with separate logical length, exact non-NULL extrema and validity. Constants are recognized during existing flat construction and can be created without a value buffer. Affine vectors are admitted explicitly: checked signed endpoints imply all intermediate values fit; they are all-valid in this version. Dictionary vectors admit validated u16 codes and optional NULL codes; the dictionary need not be unique, and extrema are derived from referenced valid rows, not unused dictionary entries. All-NULL/constant dictionaries collapse. No automatic dictionary or affine discovery, bit packing or arbitrary polynomial encoding yet. The prior flat-only values() accessor is replaced by flat_values() (borrow only if flat) and explicit materialize(); get() remains logical and encoding-independent. SIMD remains on the flat path. Compressed column joins use get() without whole-column expansion.

For affine comparisons, two binary searches in ascending logical order identify the lower/upper boundary; map that interval back to physical row order and fill exact true/false words. Cost O(log n + n/64) word operations with no n-element value buffer. Dictionary comparisons compute the predicate on D dictionary slots once when D<n, then gather through codes for valid rows; if D>=n, compare values directly without the lookup. D counts dictionary entries (not necessarily distinct values). NULL positions remain UNKNOWN and tail padding is zero. This does not claim optimal lookup admission.

For affine aggregates on an all-valid column v_i=a+b*i, the selected count M0 and first moment M1 give SUM=a*M0+b*M1. Selected MIN/MAX are the extrema at the first and last selected index. One lazy SelectionMoments per block serves all affine columns. For a selected word w, sum of set-bit positions is sum_{k=0}^5 2^k popcount(w & P_k), where P_k has a 1 at each position whose binary index has bit k set. Add word offset times popcount(w) for the global index moment. The identity follows by summing binary index expansions; no value loads or rowwise index iteration are necessary. Full selections use the arithmetic-series formula. The bound n<=2048 makes these i128 computations safe. Preserve the existing checked sequential SUM error semantics by admitting reassociation only when prior_sum +/- n*max(abs(lo),abs(hi)) both fit i128; otherwise the ordinary ordered fold runs. This is a conservative sufficient condition, not a necessary one. Existing constant and full-extrema shortcuts run first.

This is a concrete transfer of T38 observable compression and T66 cost-accounting principles to physical execution; no mathematical novelty or empirical speedup claimed. Fixed maximum execution block size remains unchanged until actual hardware evidence supports adaptation. Native JIT, compressed dictionary aggregation beyond the ordinary logical fold, nullable affine vectors and storage persistence remain open. No Rust build or tests are implied by this commit.

## Fifteenth implementation: DuckDB-style selection and shared vector buffers

Direct upstream reference, pinned to DuckDB commit c3bea7d613bd28a9ef7408b12d55e2134ba2e83a:
- [Vector::Slice](https://github.com/duckdb/duckdb/blob/c3bea7d613bd28a9ef7408b12d55e2134ba2e83a/src/common/types/vector.cpp#L213-L248) delegates selection/range slicing to vector buffers and reuses references where possible.
- [DataChunk::Slice](https://github.com/duckdb/duckdb/blob/c3bea7d613bd28a9ef7408b12d55e2134ba2e83a/src/common/types/data_chunk.cpp#L380-L411) applies one selection across columns and merges dictionary selections.
- [SelectionVector](https://github.com/duckdb/duckdb/blob/c3bea7d613bd28a9ef7408b12d55e2134ba2e83a/src/include/duckdb/common/types/selection_vector.hpp) stores row indices.
- Existing Vortex encoding-specific execution and PNP-001 T38/17924 supply the exact representation-preservation motivation.

Independent Rust implementation: immutable flat backing values and dictionary values now use Arc<[i64]>. Flat vectors also track an offset and logical length. Column::take validates row indices before reading, preserves order and duplicates, re-derives exact extrema and validity in the selected row universe, and shares the original flat buffer for contiguous slices. Noncontiguous flat selections use u16 dictionary indices into the backing buffer when representable; otherwise copy only selected values. Selecting an existing dictionary gathers its original codes rather than nesting dictionaries. Constant and all-NULL selections collapse. A small selection can pin a large backing allocation: no global memory manager, retention ratio policy or claim of unconditional zero-copy. Selection maps/codes and metadata still allocate, and exact extrema may require reading the selected values. Column::slice has direct affine/constant paths; other slices build temporary row indices. No DuckDB code was copied.

The additional mathematical rule is closure of affine vectors under affine index maps: if v_i=a+b*i and the selected index sequence is r_j=c+d*j, then v_{r_j}=(a+b*c)+(b*d)*j. Both ascending and descending/repeated index sequences are admissible, subject to checked i64 parameter and endpoint bounds. A nonaffine selection or nonrepresentable new step falls back to selected values. This is an elementary identity, not a novel theorem or universal compression guarantee.

BatchView::to_block and Table::project_prepared provide a downstream pipeline handoff: one logical selection per batch and projected columns in the requested order, with fresh predicate caches for the new row universe. The output is a separately owned in-memory table; duplicate projection columns are allowed, empty outputs preserve schema width, and no global materialization or transaction guarantee is implied. These paths preserve prior NULL semantics and existing encoding-specific execution. Future work: shared code buffers across projected columns, lazy metadata, retention budgeting, adaptive sparse selection and SQL binding. No compilation or benchmark performed.

## Sixteenth implementation: typed arithmetic expression execution

Upstream reference inspected at DuckDB commit c3bea7d613bd28a9ef7408b12d55e2134ba2e83a:
- [BinaryExecutor](https://github.com/duckdb/duckdb/blob/c3bea7d613bd28a9ef7408b12d55e2134ba2e83a/src/include/duckdb/common/vector_operations/binary_executor.hpp): typed binary dispatch, equal cardinality and shared scalar execution.
- [ExecuteFunctionState](https://github.com/duckdb/duckdb/blob/c3bea7d613bd28a9ef7408b12d55e2134ba2e83a/src/execution/expression_executor/execute_function.cpp): constant execution, dictionary reuse for consistent nonvolatile nonthrowing functions, explicit selection and validity handling.

Independent Rust implementation, no upstream code copied. The new ExpressionProgram binds a topologically ordered expression DAG once; exact structural common subexpressions share results. Count uses and drop dead intermediates; preserve output order and duplicates. No commutation, reassociation, cancellation, evaluation of filtered-out rows, volatile functions, coercion or unimplemented arithmetic. Table::evaluate_expressions filters first and passes only the selected logical row universe to the expression program; result blocks are owned, with fresh predicate caches. Input flat/dictionary payloads share immutable Arc storage when cloned, but validity and dictionary code boxes may be copied. The table API supports empty projection and empty result schemas.

The algebraic rules derive from T38/T66's exact observable representation principle and the vector research transfer: (a+bi)+(c+di)=(a+c)+(b+d)i, subtraction analogously, and multiplying by an all-valid scalar preserves affine structure. For signed checked i64 operations, admit only if the resulting base/step can be represented and checked endpoint bounds certify every result; otherwise fall back to per-row checked evaluation. Constant operations need one evaluation; strict NULL propagation applies on the intersection of valid rows. Multiplication of two nonconstant affine inputs uses the existing flat fallback, not an unimplemented quadratic representation.

Dictionary/scalar operations evaluate each referenced valid code once when the dictionary is smaller than the logical input, preserve codes and exact output extrema, and never evaluate unused dictionary slots or NULL payloads. This permits checked arithmetic without inventing overflow errors on unobserved values; it does not claim optimal lookup admission or persistent dictionary expression caching. No general SQL error ordering guarantee; the admitted primitive operators have one arithmetic failure type, and checked intermediate failures are not removed by algebraic simplification. No JIT, new dependency or extra agent database layer. The same owned lightweight block API can later serve isolated embedded agent databases. Compilation and validation are outstanding.
