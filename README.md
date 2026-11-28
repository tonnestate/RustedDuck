# RustedDuck

A ground-up database in Rust, targeting both DuckDB and MariaDB compatibility at their public interfaces. One native execution and storage architecture serves both embedded analytical workloads and client/server transactional workloads. Internal execution is not required to reproduce either database's architecture. Performance and resource efficiency are objectives, not measured claims.

See [the development concept](docs/CONCEPT.md) and [the compatibility contract](docs/COMPATIBILITY.md).

## Mathematical foundation

PNP-001 source: [research export](https://github.com/tonnestate/FruitStack-Eval/tree/cc/pnp001-research-graph-export-20261127/results/PNP-001-research-graph-export).

- [17584 — universal semiring representation](https://github.com/tonnestate/FruitStack-Eval/blob/cc/pnp001-research-graph-export-20261127/results/PNP-001-research-graph-export/proofs/proofbook/seq-17584-c7e046579afcd374.md): finite-domain weighted factor sums can be represented by a universal pinned-colouring polynomial. The record is CLAIMED; novelty is not established.
- [17585 — nonlinear overlap embedding](https://github.com/tonnestate/FruitStack-Eval/blob/cc/pnp001-research-graph-export-20261127/results/PNP-001-research-graph-export/proofs/proofbook/seq-17585-3eb6c8310994bead.md): a structural constraint on a specified solution-kernel representation, not a general execution lower bound.
- [17879 — algebraic transfer](https://github.com/tonnestate/FruitStack-Eval/blob/cc/pnp001-research-graph-export-20261127/results/PNP-001-research-graph-export/proofs/proofbook/seq-17879-25e7d18f638c527c.md): projections of universal polynomials; the external complexity inputs and their consequences are not assumed by this implementation.
- [T38 — exact observable abstraction](https://github.com/tonnestate/FruitStack-Eval/blob/cc/pnp001-research-graph-export-20261127/results/PNP-001-research-graph-export/proofs/documents/theory/T38-observable-spaces-exact-abstraction-2026-11-17.md): exact merging requires preservation of future observations; constructing a quotient has a cost.

## First execution primitive

Represent finite sparse factors over a commutative semiring. Compute a sum of products by eliminating variables using distributivity:

sum_x (product of factors containing x) can replace those factors with a single factor on their remaining variables. Factors not containing x are unchanged. Shared variables are matched by exact keys, and equal projected rows are added. This elementary identity is independently justified by distributivity and does not depend on the claimed universality or any open complexity result.

The initial kernel uses sparse factor tables, checked natural-number multiplicities and Boolean existence semantics. The last join in an elimination bucket can directly aggregate its projection, avoiding a separate full join result. It does not construct pinned-colouring gadgets. Sparse factors use exact u64 domain identifiers; domain restrictions must be represented explicitly when needed. Automatic boundary projection and shared-variable elimination are exposed by `evaluate_projected`; unary buckets are contracted without intermediate pairwise join tables. It is not yet a SQL engine.

## Adaptive mathematical execution planner

The planner chooses private projection, unary contraction, one functional selector, or ordinary bucket contraction using structural information. For eligible binary contractions, it shares key-slice indexes, computes matched pair counts, samples exact/primitive profiles and optionally probes a small modular rank. At most one expensive reduction is attempted per binary contraction; every rewrite is checked by its exact kernel and can fall back to direct execution. Policy limits are not benchmark-calibrated. See [the planner design](docs/CONCEPT.md#eighth-implementation-one-adaptive-mathematical-execution-planner).

## Semantic quotient elimination

The factor kernel now optionally groups eliminated join keys with exactly identical weighted boundary profiles, preaggregates the opposite boundary per class, and contracts representatives. The adaptive route uses exact equality after hashing and falls back when its work guard rejects the quotient. It currently handles binary contractions with one shared eliminated variable and disjoint remaining scopes. See [the mathematical derivation](docs/CONCEPT.md#third-implementation-exact-semantic-quotient-contraction).

## Exact primitive-ray reduction

Natural-number weighted profiles are normalized by their greatest common divisor in the adaptive quotient path, so proportional profiles can share one primitive vector. Their individual integer scales are transferred to the opposite factor. Exact equality remains mandatory; other semirings retain equality-only grouping unless explicitly opting into the exact natural-number interface. This is a restricted exact factorization, not full linear rank reduction. See [the derivation](docs/CONCEPT.md#fifth-implementation-exact-primitive-ray-basis-reduction).

## Bounded exact linear basis reduction

When the adaptive planner selects linear reduction, the natural-number contraction can try a sparse rational echelon basis. It reduces general linearly dependent profiles and accumulates the opposite factor during basis construction, returning only exact nonnegative integral results. Rank, input and coordinate-work limits and checked arithmetic trigger fallback. See [the T1 transfer and limitations](docs/CONCEPT.md#sixth-implementation-bounded-exact-sparse-linear-basis-reduction).

## Functional selector substitution

The elimination engine can recognize a partial functional selector from exact nonzero support and remove its determined variable from the entire bucket without multiplying its factors. Selector weights are preserved once; missing or incompatible values are discarded. The original selector path requires the determinant in every other factor. For multiway buckets, verified partial bijections additionally allow inverse-coordinate replacement when some dependent factors lack the determinant; this is the useful relational specialization of the research's affine substitution, without constructing SAT encodings. See [the derivation](docs/CONCEPT.md#fourth-implementation-functional-selector-substitution).

## Exact predicate reuse

The independent `predicate` module evaluates nullable integer comparisons and IS NULL on immutable owned blocks. It retains true and false bitmaps (unknown implicit), derives AND/OR/NOT wordwise, and bounds resident atomic-cache entries and bitmap payload. Cache identity is local to the immutable block; MVCC and full SQL typing are not implemented. See [the development concept](docs/CONCEPT.md#second-implementation-exact-predicate-reuse-with-three-valued-logic).

## Native block query execution

The `query` module provides immutable nullable i64 blocks, borrowed push scans, exact filter selections, direct integer COUNT/SUM/MIN/MAX, and a restricted inner-equijoin count bridge to the adaptive factor planner. Simple operations bypass the mathematical factor engine. The bridge preserves multiplicity, drops shared NULL join keys and rejects unsupported private retained NULL keys. This is a physical execution API, not a SQL parser or persistent database. See [the execution design](docs/CONCEPT.md#ninth-implementation-native-column-blocks-and-fused-query-execution).

## Retrospective physical execution improvements

The existing mathematical core now uses native hash lookup for ordinary contraction, bounded exact shared-support pruning, immutable column extrema for uniform three-valued predicates, and run collapse before join-factor insertion. See [the DuckDB / pgRust / PNP-001 comparison](docs/EXECUTION_REVIEW.md). These are independent implementations, not copied upstream code.

## Bound execution pipelines

`FilterProgram` lowers exact three-valued predicates to a shared-expression instruction DAG and evaluates it wordwise with reusable registers. `PreparedScan` and `PreparedAggregate` bind once and execute repeatedly; repeated aggregate operations share state and preserve the original output order. Existing join-count input scans use the same filter IR. This is the first executable pipeline IR, not a native JIT. See [the design](docs/CONCEPT.md#eleventh-implementation-bound-pipeline-ir-and-exact-shared-expression-execution).

## Native specialized execution

Integer comparisons select a monomorphized kernel outside the row loop and apply exact validity masks by word. Prepared aggregates share one value traversal per column through const-generic fold kernels; full-block extrema and constant-column count identities bypass value scans when exact. Cranelift is the preferred future JIT candidate, not yet integrated. See [the research and implementation decision](docs/CONCEPT.md#twelfth-implementation-native-specialized-kernels-before-jit).

## Hardware-adaptive comparisons

The optional `explicit-simd` feature adds runtime-dispatched AVX2 and little-endian AArch64 NEON signed i64 comparison kernels, preserving exact validity masks and falling back to portable execution. DuckDB-style compiler vectorization remains the default. The feature is not yet build- or benchmark-validated; unsafe code is confined to the optional SIMD module.

## Compressed physical vectors

The native column core now supports flat, constant, checked affine and validated u16 dictionary storage. Vortex's encoding-specific comparison concepts are used as architectural donor; RustedDuck adds exact shared selection moments for affine aggregates. Flat access is optional and expansion is explicit via materialize(). No external dependency or Vortex file-format compatibility. See [the design and donor provenance](docs/CONCEPT.md#fourteenth-implementation-compressed-vector-execution-with-vortex-as-architectural-donor).

## Scope and compatibility

Both DuckDB and MariaDB compatibility are first-class development targets. See [the compatibility contract](docs/COMPATIBILITY.md) for scope, semantic boundaries and component reuse. DuckDB and MariaDB physical file formats are distinct compatibility obligations, not a requirement to use either format internally. No compatibility or speedup is claimed at this stage. SQL NULL, three-valued predicates, typed arithmetic and overflow behavior, outer joins, floating-point ordering, transaction semantics and persistent storage require explicit implementation. Semiring laws alone do not authorize arbitrary SQL rewrites.

Rust first, no external dependencies for the initial core, no CI or cloud resources. No benchmark or test runs are part of this initial change.
