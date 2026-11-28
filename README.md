# RustedDuck

**From P vs NP research to a new database engine.**

RustedDuck is a research-driven database engine written in Rust, born out of PNP-001 — our investigation into one of the deepest open problems in theoretical computer science.

What began as research into the structure and complexity of computation is becoming a practical execution architecture for databases.

**The fastest operation is the one we can prove we do not need to perform.**

[PNP-001 research](https://github.com/tonnestate/FruitStack-Eval/tree/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export) · [Architecture](docs/CONCEPT.md) · [Compatibility contract](docs/COMPATIBILITY.md)

> **Development status:** experimental execution kernel, pre-alpha. The current implementation has not yet been build-validated or benchmarked. A restricted in-memory SQL front end and shell are implemented in source. Versioned native columnar snapshots and single-owner Unix autocommit journal recovery are implemented in source. Full SQL compatibility, concurrent access and native JIT remain development targets.

## From fundamental research to real-world computation

P vs NP remains open. But the mathematics developed while investigating it does not have to wait for a final proof to become useful.

Our PNP-001 programme explores universal representations of computation, graph structures, algebraic functions, structural invariants, exact state compression, satisfiability, variable elimination and the limits of computational reduction.

Along the way, a different opportunity emerged: many of the same mathematical structures occur in practical data processing.

A database join is a composition of relations. An aggregate is a reduction over a structured domain. A filter defines a selection of admissible states. A query plan is a computational graph. A compressed representation can preserve exactly the observations a computation requires.

These connections give us a concrete way to turn fundamental research into executable technology.

RustedDuck is that technology transfer.

Rather than asking only how to execute a query faster, we ask:

- Which parts of the computation can be eliminated before execution?
- Which representations preserve the result with less information and less work?
- Which algebraic dependencies allow us to replace enumeration with direct computation?
- Which structural properties let us choose a fundamentally cheaper algorithm?

The objective is not an approximation, a hypothetical complexity breakthrough or a universal shortcut for hard problems. It is an exact database engine that exploits the structure present in real workloads, using independently justified mathematics under explicit assumptions.

## The research behind the engine

| Research direction | Engineering application |
| --- | --- |
| Universal representations and algebraic functions | A common mathematical framework for structured computations |
| Graph theory and structural invariants | Analyze query dependencies and representation complexity |
| Algebraic variable elimination | Avoid unnecessary join intermediates |
| Semantic equivalence and exact quotients | Share computations across equivalent states |
| Linear basis reduction | Reduce eligible contractions beyond duplicate elimination |
| Observable spaces and information reduction | Retain only information required by the result |
| Composition algebras | Investigate exact compressed and composable execution |

The research programme and the engineering programme are deliberately connected in both directions. Existing mathematical results inform the database; new implementation constraints, useful identities and counterexamples can in turn inform PNP-001.

The product ambition is a single native Rust engine targeting DuckDB's analytical interfaces and MariaDB's transactional interfaces. We use modern database engineering as a foundation, not as the limit of our design.

## The mathematical motor

Conventional execution optimizes the operations in a query plan. RustedDuck additionally asks whether the plan's operations need to exist at all.

For finite weighted factors, an appropriate join-aggregation can be expressed as a sum of products:

$$
Q(x)=\sum_y \prod_j f_j(x,y).
$$

Distributivity lets us eliminate private variables before a join. Exact functional dependencies let us substitute coordinates rather than enumerate them. Identical weighted profiles can share a representative; proportional profiles can transfer their scale; genuine linear dependencies can sometimes reduce the number of contractions further.

For example, if join keys fall into classes with exactly identical left-hand weighted profiles, the contraction

$$
\sum_k A(x,k)B(k,y)
$$

can be rewritten as

$$
\sum_C A(x,k_C)\left(\sum_{k\in C}B(k,y)\right).
$$

The result is unchanged. The number of expensive pairwise operations can be smaller. Building and validating the classes also costs work, so the execution planner admits this route only when its structural and cost checks justify it.

### The same idea applies to physical data

A vector does not always need to be an array of individual numbers. An exact affine column can be represented by its base, step and length:

$$
v_i=a+bi.
$$

For a selection of rows $S$, its sum is

$$
\sum_{i\in S}v_i=a|S|+b\sum_{i\in S}i.
$$

Compute the selection moments once; reuse them across eligible columns. On an all-valid affine vector of 2,048 signed 64-bit values, the raw value payload is 16,384 bytes. The base, step and length need only 24 bytes if each occupies eight bytes. That is a theoretical representation comparison, not a measured memory or performance result; real object and selection metadata also count.

This is already reflected in the current kernel: exact constant and affine representations, dictionary-domain comparisons, wordwise selection moments, shared aggregation and explicit materialization boundaries.

**The fastest operation is the one we can prove we do not need to perform.**

## Architecture

```mermaid
flowchart TD
    D["DuckDB interfaces (target)"] --> S["Dialect-aware semantic IR (target)"]
    M["MariaDB interfaces (target)"] --> S
    S --> R["Exact mathematical transformations"]
    R --> P["Adaptive physical planner"]
    P --> V["Encoding-aware vector execution"]
    P --> F["Algebraic factor execution"]
    V --> N["Specialized native Rust kernels"]
    F --> N
    N --> J["Optional native JIT (target)"]
    N --> T["Shared storage and transaction core (target)"]
    J --> T
    K["PNP-001 research and scientific literature"] -.-> R
    K -.-> P
    K -.-> V
```

The diagram is the target architecture, not a claim that every layer exists today. The current core exposes a physical Rust API, exact sparse factor operations and a restricted native SQL front end.

The governing rule is to minimize **total** execution cost:

$$
T=T_{\mathrm{planning}}+T_{\mathrm{representation}}+
T_{\mathrm{reduction}}+T_{\mathrm{compilation}}+
T_{\mathrm{execution}}+T_{\mathrm{materialization}}.
$$

A mathematically smaller representation is not automatically cheaper. A faster kernel is not automatically a faster query. Every transformation must respect observable semantics, and its own construction cost must be accounted for.

Simple queries should run directly on efficient native blocks. More complex queries should use the mathematical motor only where it can improve the computation. Where a reduction is not admissible or its cost is excessive, conventional execution remains available.

## A research-to-engineering feedback loop

For each major component:

1. Start with the mathematical and computational problem to be solved.
2. Retrieve relevant existing PNP-001 results and examine their assumptions.
3. Compare them with primary research and the strongest available engineering approaches.
4. Synthesize exact, useful transformations with explicit admission and cost rules.
5. Translate the result into efficient native Rust execution.
6. Validate correctness and total workload cost before claiming superiority.
7. Return useful new identities, algorithms, counterexamples and limitations to PNP-001 with provenance and verification status.

The objective is not an endless research project. It is an executable database engine whose architecture benefits from research, and a research programme that benefits from real implementation constraints.

### Selected research transfers

| Research | Relevance to RustedDuck |
| --- | --- |
| [Universal semiring representation, PB 17584](https://github.com/tonnestate/FruitStack-Eval/blob/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export/proofs/proofbook/seq-17584-c7e046579afcd374.md) | A common mathematical language for finite weighted computations. The record is claimed; the practical factor kernel uses independently justified distributivity, not graph-gadget expansion. |
| [Structural overlap invariant, PB 17585](https://github.com/tonnestate/FruitStack-Eval/blob/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export/proofs/proofbook/seq-17585-3eb6c8310994bead.md) | Understand representation structure and dependencies without confusing representation width with runtime lower bounds. |
| [Affine substitution, PB 17919](https://github.com/tonnestate/FruitStack-Eval/blob/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export/proofs/proofbook/seq-17919-88d7b1b9cc3a7eeb.md) | Exact substitution of determined coordinates. |
| [Semantic block normalization, PB 17924](https://github.com/tonnestate/FruitStack-Eval/blob/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export/proofs/proofbook/seq-17924-dc77ccdc81ec5fd1.md) | Distinguish representational expansion from local information; use only the established scope of the invariant. |
| [T1 refinement, PB 18353](https://github.com/tonnestate/FruitStack-Eval/blob/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export/proofs/proofbook/seq-18353-2b62fbed6e24823d.md) | Exact linear basis reduction goes beyond duplicate grouping; construction cost matters. |
| [T38 — observable spaces](https://github.com/tonnestate/FruitStack-Eval/blob/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export/proofs/documents/theory/T38-observable-spaces-exact-abstraction-2026-11-17.md) | Preserve necessary observations and eliminate irrelevant state, while accounting for the cost of constructing the abstraction. |
| [T66 — composition algebras](https://github.com/tonnestate/FruitStack-Eval/blob/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export/proofs/documents/theory/T66-compression-by-composition-algebras-2026-11-28.md) | Investigate compositional representations and exact low-dimensional recurrences; no universal speedup is assumed. |

These records have different verification statuses. RustedDuck does not present them as a proof of P ≠ NP or assume unresolved complexity-theoretic claims. Exact execution identities must stand on their own. A mathematical transfer may be useful even when its original research problem remains open.

## What exists today

The repository contains an initial implementation, not just a proposal.

| Component | Current source-level implementation |
| --- | --- |
| Sparse semiring kernel | Exact weighted factors, checked natural-number multiplicities, Boolean existence, projection and contraction |
| Algebraic reduction | Private-variable elimination, unary contraction, functional substitution and partial bijective coordinate rekeying |
| Adaptive factor planner | Shared indexes, cost guards, semantic quotient, primitive-ray normalization, bounded rational basis reduction, conventional fallback |
| Physical contraction | Hash-indexed ordinary joins, bounded exact shared-support pruning, run collapse |
| Native vectors | Flat, constant, checked all-valid affine and validated u16 dictionary encodings |
| Filter execution | Exact three-valued predicates, immutable-block cache, zone metadata, shared-expression DAG, three-valued absorption/double-negation, dead-node elimination and wordwise evaluation |
| SQL entry point | Embedded catalog, BIGINT CREATE/INSERT/UPDATE/DELETE/DROP, SELECT with three-valued Boolean filters, single-table aggregates/GROUP BY and multi-table inner-equality COUNT(*) |
| Query execution | Borrowed block push scans, prepared scan/aggregate plans, checked integer COUNT/SUM/MIN/MAX |
| Expression execution | Bound shared arithmetic DAG, strict checked i64 operations, constant/affine/dictionary preservation, selected-row evaluation |
| Compressed computation | Dictionary comparisons, affine filter boundaries, shared selection moments, affine aggregates and representation-preserving selections |
| Hardware specialization | Monomorphized Rust kernels, const-generic aggregation, optional runtime AVX2 and little-endian AArch64 NEON comparison paths |
| Grouped aggregation | Exact nullable composite keys, compressed dictionary and uniform-key paths, bounded direct addressing, adaptive selection-based or rowwise aggregation |
| Physical joins | Bound inner, left, semi and anti equijoins; dense/hash build index, compressed probe reuse, bounded projected output and count-only contraction |
| Logical count optimizer | Bound inner-equality graphs, transitive key classes, conjunctive filter propagation, exact range contradiction checks, automatic acyclic incidence-graph counting, weighted multi-key join-tree/ear reduction of alpha-acyclic scopes and cyclic cores, bounded-width direct boundary dynamic programming, exact rational affine inference and elimination, certified prism-inspired functional block substitution, composable compound-state normalization, bounded separator conditioning, local contraction, dynamic component splitting, semantic boundary-state cost planning, exact query-local scalar computation reuse, repeated weighted transition composition and certified Krylov observable reduction |
| Relational bridge | Restricted exact inner-equijoin bag counts and grouped counts via the factor planner |

These features are implemented at source level, but compilation and independent correctness validation remain outstanding. There are no measured RustedDuck performance results yet. The initial core is intentionally dependency-free. The optional explicit SIMD module is the only current local unsafe-code exception; it remains disabled by default.

### Where to look

| File | Purpose |
| --- | --- |
| [src/lib.rs](src/lib.rs) | Exact semiring and factor execution |
| [src/reduce.rs](src/reduce.rs) | Boundary reduction and support propagation |
| [src/substitution.rs](src/substitution.rs) | Functional and bijective substitutions |
| [src/prism.rs](src/prism.rs) | Certified multi-coordinate functional block reduction |
| [src/affine.rs](src/affine.rs) | Exact affine-hull inference, global equation reduction and residual factor projection |
| [src/semantic.rs](src/semantic.rs) | Exact common-key histograms and projected-support bounds for contraction planning |
| [src/memo.rs](src/memo.rs) | Bounded exact scalar reuse under consistent variable and domain relabelling |
| [src/composition.rs](src/composition.rs) | Exact repeated weighted transition operators, scalar observable powering and automatic path/cycle admission |
| [src/observable.rs](src/observable.rs) | Exact invariant Krylov closure and reduced polynomial powering |
| [src/quotient.rs](src/quotient.rs) | Semantic equivalence and proportional profile contraction |
| [src/basis.rs](src/basis.rs) | Bounded exact rational basis reduction |
| [src/planner.rs](src/planner.rs) | Adaptive mathematical strategy selection |
| [src/predicate.rs](src/predicate.rs) | Encoded physical columns and filter programs |
| [src/query.rs](src/query.rs) | Native execution and shared selection moments |
| [src/simd.rs](src/simd.rs) | Optional hardware-specific comparison kernels |

See [CONCEPT.md](docs/CONCEPT.md) for the detailed implementation history, derivations, admission rules, donor references and limitations.

## What we intend to build

- **Adaptive algebraic vectors:** representation-preserving computation, dictionary, bit-packed, periodic and polynomial encodings where justified; hardware-aware batch sizing and explicit cost-based materialization.
- **A native query compiler:** typed semantic and physical IR, precompiled specialized kernels, adaptive native compilation and parallel execution. Cranelift is a candidate, not an integrated dependency.
- **A unified storage engine:** extend native incremental compressed page storage into bounded memory, spill, indexing, recovery and concurrency.
- **DuckDB compatibility:** embedded API, CLI, SQL semantics, language bindings and analytical file interoperability.
- **MariaDB compatibility:** client/server protocol, SQL dialect, sessions, prepared statements, transactions and existing client ecosystems.

Compatibility is a semantic contract, not an obligation to reproduce either engine's internals. SQL dialect behavior, file formats, extension ABIs and transaction guarantees are distinct obligations. See the [compatibility contract](docs/COMPATIBILITY.md).

## Technical references and licensing

The engineering research draws on [DuckDB](https://github.com/duckdb/duckdb), [pgRust / Gravity](https://github.com/malisper/pgrust), [Vortex](https://github.com/vortex-data/vortex), HyPer, Umbra, FastLanes, Cranelift and primary scientific literature. Detailed references, implementation provenance and reuse conditions are maintained in the [architecture documentation](docs/CONCEPT.md), [engineering review](docs/EXECUTION_REVIEW.md) and [compatibility contract](docs/COMPATIBILITY.md).

RustedDuck's project license has not yet been selected. Third-party reuse must comply with applicable licenses and notices. No upstream database runtime is embedded, and no upstream source has been imported into the existing kernel.

## The standard we set for ourselves

Correctness before performance claims. Exactness before reduction. Total cost before microbenchmarks. Research before implementation.

Our ambition is to demonstrate that fundamental research in computational complexity can generate practical engineering value even while its central open problems remain unresolved.

RustedDuck is where that mathematics becomes executable.

**Research deeply. Compute less.**

## Native SQL shell (source-level pre-alpha)

Run `cargo run --release` in a Rust toolchain. One complete statement per line; `.quit` exits. Example:

```sql
CREATE TABLE orders (id BIGINT, amount BIGINT);
INSERT INTO orders VALUES (1, 100), (2, NULL), (3, 300);
SELECT COUNT(*), SUM(amount) FROM orders WHERE id > 0 AND (amount >= 100 OR amount IS NULL);
CREATE TABLE keys (id BIGINT);
INSERT INTO keys VALUES (1), (3);
SELECT COUNT(*) FROM orders AS o JOIN keys AS k ON o.id = k.id;
```

These are intended usage examples, not observed execution output. SQL support is restricted to nullable BIGINT, unquoted ASCII identifiers, explicit AS table aliases, literal comparisons, IS [NOT] NULL, AND/OR/NOT with parentheses, projections, COUNT/SUM/MIN/MAX, single-table GROUP BY and qualified inner equality JOIN ... ON with scalar COUNT(*). Multi-table WHERE supports local Boolean subtrees combined by AND. Unsupported syntax fails explicitly. No transactions, WAL, protocol, general SQL conformance or SQL compatibility claim.

## Native persistent snapshots

```sh
cargo run --release -- example.rduck
```

The optional file path opens a single-owner durable Unix database with a companion `.wal` file. Supported CREATE, INSERT, UPDATE, DELETE and DROP statements are journaled and synced before success. On reopen, validated complete journal records newer than the snapshot watermark are replayed; an incomplete append tail is removed. Use `.checkpoint` to publish a compressed snapshot and rotate the journal; clean shell exit also checkpoints successful mutations. The embedded durable API is `DurableDatabase::open(path, limits)`, `execute(sql)` and `checkpoint()`. Standalone `Database::open` / `checkpoint` operate on snapshots only and must not be used to replace a live durable database. Keep the manifest, .pages store (after the first checkpoint) and WAL together and ensure exclusive ownership externally. Never delete the journal to recover disk space; checkpoint instead. The snapshot stores nullable BIGINT blocks (all-NULL, constant, affine, dictionary, flat), and its V2 metadata binds the journal to a database identity and sequence. A legacy V1 standalone snapshot is upgraded when opened in durable mode. This is native single-statement autocommit, not a compatible DuckDB or MariaDB format, page-level WAL, concurrency. A failed journal sync can leave an uncertain commit; close and reopen before retrying. Source-level implementation; not build-validated.

Snapshot-backed tables retain a shared block directory rather than the full decoded base. Opening validates the whole existing snapshot in a streaming pass; subsequent scans and checkpoints decode one compressed block at a time from the pinned file handle. Range preflight uses validated catalog metadata, new inserts remain resident until checkpoint, and a successful durable checkpoint replaces the in-memory delta with the new directory. V1/V2 opening still validates the full snapshot. V3 uses a persisted page directory, verified manifest and lazy per-page integrity checks. Projection-level disk I/O and a hard RSS bound remain open.

### Incremental native checkpoints
The first durable checkpoint migrates the legacy snapshot to a V3 manifest at the database path plus an append-only `.pages` file. Later checkpoints append only new compressed row-group pages, reuse existing offsets and atomically replace the catalog manifest before rotating `.wal`. Opening V3 reads metadata, not all data payloads; page checksums are checked on load. The manifest, active page store and WAL are one database and must be kept together. Dropped pages remain allocated until explicit compaction; the 256 MiB page-store cap includes unreachable data. Concurrent access, per-column disk projection and hard memory limits remain open. The standalone snapshot API is not a durable writer. Source-level implementation; not build-validated.

### Native space reclamation
Use `.compact` in the durable shell or `DurableDatabase::compact()` to checkpoint and reclaim unreachable pages (including those of dropped tables). V4 manifests select one of `.pages` and `.pages.alt`; old V3 manifests select `.pages`. A compact operation writes only live pages to the inactive file, copying existing compressed payloads with checksum verification, then syncs and publishes the manifest before deleting the previous active store. Keep all existing companion files together, including an inactive store left by an interrupted operation. The next compaction can replace that inactive store after identity validation. Compaction is explicit, requires temporary free space for a second live page store, and does not increase the existing 256 MiB cap. No background vacuum or concurrent-writer support. Source-level implementation; not build-validated.

### Masked SQL mutations
`UPDATE t SET x = 42, y = NULL WHERE ...` and `DELETE FROM t WHERE ...` use the existing exact three-valued predicate program. WHERE may be omitted. Assignments are literals only; duplicate assignments and unsupported expressions fail explicitly. Only TRUE rows match, and DELETE retains UNKNOWN as well as FALSE. Unchanged disk pages retain their references, unchanged columns share immutable buffers, and changed pages are staged in memory before replacing the catalog. Matched-row counts include no-op UPDATEs. SQL row ordering is unspecified; replaced pages move behind retained disk pages. All mutations use the existing single-statement journal and checkpoint/compaction path. No indexes or global memory cap. Source-level implementation; not build-validated.

### Native single-session transactions
`BEGIN [TRANSACTION]`, `START TRANSACTION`, `COMMIT` and `ROLLBACK` are supported by the memory and durable SQL APIs. BEGIN shares immutable column buffers and disk directories with a rollback catalog. Reads see staged changes; ROLLBACK restores the catalog, including DDL. COMMIT writes one checksummed journal frame for the whole successful mutation sequence and syncs once before success. Failed statements are not included; previous successful statements remain pending. A transaction including its framing is limited to 1 MiB of journal payload and available WAL space. Checkpoint and compaction reject active transactions. Closing without COMMIT discards staged changes; the shell rolls back before its exit checkpoint. Existing single-statement WAL records remain readable; older binaries cannot recover new uncheckpointed transaction records. Single exclusive session only, no MVCC, concurrent transactions, savepoints or full SQL/ACID conformance. Source-level implementation; not build-validated.

### Mathematical block index
V5 manifests persist optional exact per-page column intervals, NULL possibility and certified affine stride. The compiled three-valued filter DAG proves when no row can be TRUE before reading a page, including safe NOT/OR and affine equality gaps. SELECT, joins, aggregates, UPDATE and DELETE reuse this pruning; unsupported or missing statistics fall back to reading the block. New pages of at least 16 rows receive statistics automatically; explicit compaction upgrades eligible legacy pages. Metadata is checksummed, and loaded pages are checked against the summary. Existing V1–V4 reads remain supported. No CREATE INDEX syntax, B-tree, global ordered index or hard I/O improvement guarantee. Source-level implementation; not build-validated.

### Composable correlated block synopses
V6 extends affine summaries with the direction of their common row-coordinate map (one new tag choice, no additional payload bytes per affine summary). Predicates become half-open row intervals or complements; the compiled three-valued DAG is evaluated over a bounded partition formed by their endpoints. This can exclude pages where individually possible predicates have no common matching row, without reading payloads or materializing row bitmaps. Missing orientation and arbitrary non-affine columns retain conservative possibilities. Older formats remain readable; compaction can upgrade eligible legacy summaries. This is intra-block affine correlation pruning, not arbitrary multicolumn correlation statistics or cross-table synopsis propagation. No measured comparison against DuckDB yet.

### Adaptive Mathematical Representation Engine (AMRE)
INSERT, partial UPDATE and newly serialized durable pages share a bounded exact codec selector: NULL/constant, affine, quadratic finite-difference, dictionary and flat fallback. Every polynomial candidate is verified against all input rows. Dictionary admission requires at least eight encoded bytes saved. Quadratic columns store three i64 coefficients and a tag (25 payload bytes); full-block SUM uses a binomial-sum identity, and multiplying two affine columns can directly produce quadratic storage. V7 manifests identify the extended durable codec; V1–V6 remain readable. Standalone legacy snapshots store quadratic data as flat values. Old binaries cannot open V7. Immutable existing pages are reused, not recompressed. This is a local verified representation selector, not arbitrary residual discovery or a globally optimal time/space optimizer. Compilation and execution not yet validated.

### Algebraic residual composition across columns
V8 durable pages may replace eligible flat/dictionary payloads with exact offset or binary ADD/SUB/MUL/bitwise XOR descriptors referencing earlier columns in the same row group. Every admitted relation is verified over all rows, with strict NULL propagation and checked signed arithmetic. Recursive reconstruction is acyclic and limited to depth three; discovery considers up to 12 sources and a bounded row-check budget per page. The writer compares descriptor bytes with the prepared native codec and requires an eight-byte saving. Old pages are preserved; V1–V7 remain readable. The reader reconstructs each dependent column once per loaded page and reuses the ordinary query kernels. This is physical compression, not a logical generated-column constraint: SQL UPDATE does not implicitly change other columns, and the next checkpoint must recertify or abandon a relation. No arbitrary polynomial search, lazy per-column evaluation or measured runtime gain. Source-level implementation; not build-validated.

### Residual execution without target materialization
Offset descriptors (V8 tag 6) now load as immutable source references, sharing the underlying flat/dictionary buffers and validity masks. Exact source extrema certify checked addition. Comparisons transport the threshold to the source; SUM/MIN/MAX transport selected base aggregates and the valid count. Nested offsets compose in i128. This avoids allocating a target vector; arbitrary flat base sums still scan selected source values, and separate aggregates are not yet coalesced. Binary residual descriptors still reconstruct at load. Existing V8 format is unchanged. Changed pages are recertified using the existing writer; logical UPDATE independence is preserved. Source-level implementation; not build-validated.

### DuckDB SQL result modifiers
Single-table SELECT supports explicit AS aliases, ORDER BY output names, positions (one-based), ALL, and hidden input columns (grouping keys in aggregate queries), ASC/DESC and NULLS FIRST/LAST. Defaults follow DuckDB: ASC NULLS LAST. Integer LIMIT/OFFSET and LIMIT ALL are applied after ordering/grouping; unordered scans buffer only the requested output. Multi-table COUNT(*) supports aliases and ordering by the output, LIMIT/OFFSET. Unsupported sort expressions, implicit aliases, configurable default ordering, percentages and full SQL typing remain outside this subset. Full sorting uses bounded in-memory rows (no external spill yet); ties have unspecified order. See https://duckdb.org/docs/current/sql/query_syntax/orderby and https://duckdb.org/docs/current/sql/query_syntax/limit. No new dependencies or storage format. Source-level implementation; not build-validated.

### Mathematical Top-K execution
For non-aggregate ordered LIMIT queries with a smaller finite LIMIT+OFFSET than the table, retain only the best K rows in a max heap. Before reading a persisted page, compare its certified best possible first sort key (including NULL placement) against the current worst retained key. Strictly worse pages are skipped; ties and missing statistics fall back to the exact scan. Existing correlated WHERE synopses remain active. Full sorts and grouped results retain the existing fallback. No new storage format or dependencies; no benchmark or build validation yet.

### Native SQL expressions
Single-table SELECT projections and COUNT/SUM/MIN/MAX arguments support BIGINT/NULL literals, columns, +, -, *, unary signs and parentheses. Standard multiplication precedence and left association apply. The existing expression DAG shares identical subexpressions within each selected block, preserving native compressed arithmetic. Aggregates over computed columns stream one block into the existing group states; no full intermediate expression table. GROUP BY named columns and ORDER BY output aliases/positions or hidden named columns are supported. Computed grouping projections, expressions in WHERE/UPDATE/ORDER BY itself, aggregate arithmetic outside the function, SELECT without FROM, full DuckDB type coercion and other operators remain outside this subset. Computed ordered queries use the bounded full sort; plain projections retain their mathematical Top-K path. Literals are bound to BIGINT rather than DuckDB's complete numeric type system. See https://duckdb.org/docs/current/sql/functions/numeric and https://duckdb.org/docs/current/sql/query_syntax/select. No new dependencies or format changes. Build/runtime validation outstanding.

### Logical SQL types
Native logical TINYINT, SMALLINT, INTEGER, BIGINT, UTINYINT, USMALLINT, UINTEGER and BOOLEAN are persisted separately from the nullable i64 physical codecs. INSERT/UPDATE check integer domains and cast numeric/Boolean literals; BOOLEAN uses zero/nonzero conversion and returns true/false/NULL. CAST and TRY_CAST within scalar projections and aggregate arguments reuse the existing DAG, preserving a compressed column if its exact range fits. Same-family integer arithmetic uses the wider domain, with checked narrowing of intermediate results; fitting integer literals adopt the other type. Unsupported mixed signed/unsigned arithmetic requires explicit CAST. Standalone typed snapshots and durable manifests have separate version tags; V1–V8 default to BIGINT. No UBIGINT/HUGEINT, strings, decimal, floating-point, general DuckDB overload resolution or full result type metadata yet. Numeric literals retain the prior BIGINT default; not complete DuckDB expression typing. References: https://duckdb.org/docs/current/sql/data_types/numeric and https://duckdb.org/docs/current/sql/expressions/cast. No new dependencies. Build/runtime validation outstanding.

### Boolean expression masks
SELECT and aggregate arguments admit typed BOOLEAN AND/OR/NOT (including NULL) with NOT > AND > OR precedence. The shared expression DAG carries intermediate truth masks and converts them to columns only when required by an output, cast or numerical consumer. Each source mask and computed column is derived at most once per DAG slot. Existing WHERE and mutation mask algebra is reused; FALSE/UNKNOWN remain distinct. No persistent format change. Integer operands require explicit BOOLEAN casts in this scalar subset; general scalar comparisons are not yet supported. Source-level regression covers all nine Boolean/NULL input pairs, aggregation and a rejected numeric operand; build/runtime validation outstanding.

### Full-width UBIGINT
UBIGINT (UINT64) accepts the complete unsigned 64-bit domain. A monotone signed coordinate x-2^63 uses the existing compressed vectors, ordered page synopses, masks, Top-K and same-domain equality joins without widening physical columns. SQL literals in INSERT/UPDATE and WHERE are parsed in i128; out-of-domain comparisons preserve NULL. SUM corrects the encoded sum by 2^63 times the non-NULL count; MIN/MAX and projections decode the coordinate after sorting. Explicit CAST/TRY_CAST and unsigned +,-,* use checked logical conversions/arithmetic; narrower unsigned operands may be promoted, and mixed signed/unsigned overloads and join coordinates require explicit support (mixed join keys are rejected). Large scalar integer literals require an explicit supported CAST. The existing typed schema format uses a new stable type tag; older readers reject it. No HUGEINT/UHUGEINT, DECIMAL or floating point yet. No new dependency. Build/runtime validation outstanding.

### Native 128-bit integer domains
HUGEINT/INT128 and UHUGEINT/UINT128 persist full signed/unsigned 128-bit values as paired, independently compressed native i64 coordinates. SQL supports CREATE, literal INSERT/UPDATE, DELETE, named projections, lexicographic WHERE comparisons, grouping, COUNT/MIN/MAX and checked signed SUM, ORDER BY/LIMIT/OFFSET and same-domain equality COUNT joins on wide schemas. NULL masks must agree across the two lanes. The public WideColumn kernel supports checked +,-,* with exact nullable arithmetic and AMRE output. Scalar SQL expressions and casts involving wide schemas, UHUGEINT SUM, mixed-coordinate joins and wide Top-K page pruning remain unsupported (explicit errors or bounded full sort). New logical type tags extend existing typed snapshots/manifests; older readers reject these tags. The physical lane limit is 256. References: https://duckdb.org/docs/current/sql/data_types/numeric and https://duckdb.org/docs/current/sql/functions/regular_expressions (future VARCHAR/regex compatibility; DuckDB uses RE2). No new dependencies or separate storage engine. Build/runtime validation outstanding.

### VARCHAR and SQL regular expressions
VARCHAR/TEXT/STRING persist UTF-8 text via stable table-local dictionary IDs in the existing compressed column engine. SQL single-quoted strings (doubled apostrophes), literal INSERT/UPDATE, WHERE string comparisons, named projection, grouping, COUNT/MIN/MAX, ordering and same-table text equality joins are supported. regexp_matches(column, 'pattern'[, 'options']) and regexp_full_match accept literal patterns in WHERE (including AND/OR/NOT and NULL) and standalone SELECT projections; UPDATE/DELETE can use the same predicates. Regex compilation and matching use the Rust regex crate with explicit resource limits, not RE2 itself; Unicode/syntax semantics are not fully DuckDB-compatible. Options c/i/l/s are admitted. Each distinct dictionary string is evaluated once per bound regex occurrence; exact matching IDs feed a native set-membership instruction with safe zone-map exclusion and existing three-valued masks. Text dictionary cap: 65536 entries and 16 MiB per table, including unused strings until a future dictionary-remapping compaction. Cross-table text joins, scalar regex composition, capture extraction/replacement, arbitrary string expressions and full implicit casts remain unsupported. Typed schema tag 11 includes dictionary contents; older readers reject it. One new dependency (regex); build/runtime validation outstanding.

### Dictionary-native regex transforms
Scalar SELECT projections on VARCHAR columns support regexp_extract (constant numeric group 0–9), regexp_extract_all, regexp_replace (first match or g flag; DuckDB-style backslash capture references) and regexp_split_to_array/string_split_regex. Missing single extraction returns an empty string, NULL inputs propagate, and list results are shared immutable output-only values. Identical transformation specifications share one per-dictionary result array within a query. An explicit 32 MiB logical allocation budget limits transformed payload and list elements, not total process RSS. Patterns/replacements are bounded; zero-width split delimiters are explicitly rejected until compatibility is established. No persistent LIST type, table-valued split, named struct captures, nested scalar functions or computed UPDATE assignments yet. The regex crate is not RE2; full syntax/Unicode/empty-match equivalence is not claimed. No new dependencies or storage changes. Source tests are unexecuted.

### Native string pattern plans
Named VARCHAR columns support LIKE, ILIKE, SIMILAR TO and their NOT forms, LIKE/ILIKE ESCAPE, and starts_with/ends_with/contains with constant text arguments in SELECT, WHERE and mutation filters. Exact and case-sensitive prefix patterns use the existing ordered text dictionary directly; suffix/substring patterns scan only distinct strings using literal matching. Complex LIKE patterns compile to an anchored escaped regex with newline-inclusive wildcards; SIMILAR TO uses an anchored regular expression. Sorted matching IDs enter the existing three-valued membership and page-pruning kernels. ILIKE uses Unicode simple folding, not locale-sensitive DuckDB collation; SIMILAR TO inherits Rust regex versus RE2 differences. Literal patterns are limited to 4096 bytes; general scalar operands, ESCAPE on SIMILAR TO, operator aliases and GLOB remain outside the subset. No new dependencies or storage changes. Build/runtime validation outstanding.

### Relational dictionary equality
Cross-table VARCHAR inner equality COUNT(*) joins use an exact query-local canonical dictionary, including transitive text equality classes. Local predicates and persisted synopses retain native IDs; factor collection translates only participating keys. Local numeric ID propagation and range intersections are disabled for recoded classes. An optional bounded dictionary intersection adds local membership semijoins and detects disjoint dictionaries before page loads. Pure same-table joins keep the original fast path. Mixed text/numeric join keys remain rejected; projected joined rows and outer joins are not yet exposed by SQL. No persistent dictionary remapping, new dependencies or storage changes. Mapping admits up to 1048576 source dictionary entries per query; optional intersection work is separately bounded. Source-level regression added; build/runtime validation outstanding.

### Native projected inner joins
Two-input INNER JOIN queries now return named columns and SELECT * with aliases, local WHERE predicates, composite equality keys, ORDER BY (including hidden keys), LIMIT and OFFSET. The existing physical join builds keys and row references, gathers only projected lanes in bounded blocks, and decodes each field in its original logical domain. Cross-table VARCHAR uses query-local exact key maps without changing payload IDs; numeric and wide coordinate keys reuse the existing engine. Unordered finite result prefixes stop generating pairs after LIMIT+OFFSET; ordered finite queries use a bounded Top-K heap while scanning matches. Ordered join enumeration is capped by max_factor_rows; no disk spill. COUNT(*) continues to use the graph/factor optimizer. Multi-input projected joins, projected aggregate expressions, outer joins and same-input ON equalities in projected queries remain unsupported. No new dependencies or storage changes. Source-level tests added; build/runtime validation outstanding.

### Outer and existence joins
Two-input equijoins now accept LEFT/RIGHT/FULL [OUTER], SEMI and ANTI JOIN ... ON with named projections, SELECT *, scalar COUNT(*), ORDER BY/LIMIT/OFFSET and relation-local WHERE conjuncts. SEMI/ANTI expose only the left schema and store build support rather than multiplicities or row references; the build limit counts distinct support keys. FULL tracks one matched flag per distinct non-NULL build key and emits unmatched build rows in a second scan, including NULL keys. RIGHT uses swapped LEFT execution with original SQL projection order. Outer WHERE is evaluated on NULL-extended output (all native lanes are gathered when needed); unfiltered counts use the weighted physical count kernel, not pair enumeration. Inner multiway COUNT remains unchanged. General cross-relation OR/NOT, non-equality ON, USING, mixed join chains, GROUP BY and other joined aggregates remain unsupported. Filtered outer counts and results are bounded by the pair enumeration budget; no spill. No new dependencies or format changes. Build/runtime validation outstanding.

### Factorized join aggregation
Two-input equality joins support grouped or scalar COUNT(*), COUNT(column), SUM(column), MIN(column), MAX(column), including INNER, LEFT, RIGHT, FULL, SEMI and ANTI. The aggregate operator collects local profiles (canonical join key, local group coordinates, multiplicity, sufficient statistics), then contracts matching profiles instead of generating joined row pairs. Uniform observed blocks are processed with one weighted update. For outer WHERE, retain original key support separately when needed and evaluate predicates on NULL-extension to distinguish a filtered match from a nonexistent match. Group keys may come from both inputs. Profile construction and profile-pair contraction have independent max_factor_rows bounds; result groups obey max_groups. SUM supports non-wide integers and BOOLEAN, with checked i128 state; wide integer SUM, scalar aggregate expressions, multiway grouped joins, and cross-relation Boolean predicates are not admitted. No persistent changes or dependencies. Regression source includes 10,000 logical pairs with a 16-profile work limit; build/runtime validation outstanding.

### Compressed block statistics inside join factors
Factorized aggregate profiles now require only uniform join/group coordinates for the whole-block path, not uniform measure values. The native PreparedAggregate kernels compute selected-block COUNT/SUM/MIN/MAX directly on encoded columns, sharing duplicate operations and selection moments. UBIGINT sums correct the signed coordinate by the selected non-NULL count; extrema decode logical numeric/Boolean values. Wide/text COUNT uses the validity lane; wide and lexical text extrema retain exact logical fallback. Varying join/group keys retain the existing per-row profile path. No new storage or dependency. Source regressions cover mixed domains, masks and NULL; compilation/runtime outstanding.

### Algebraic join expression compression
Two-input equality aggregate joins now accept COUNT/SUM/MIN/MAX of a single binary +, -, or * expression between named signed integral columns on opposite inputs. Local sufficient statistics (non-NULL count, min, max and SUM when needed) reuse compressed block profiles. For each matching profile pair, exact extrema of the scalar operation are checked against the existing common SQL type before contraction; an overflowing pair is rejected even if cancellation would hide it in SUM. NULL operands and missing outer sides contribute no valid expression values. Reverse operand order is preserved. No joined row pair enumeration, new dependencies or storage change. Arbitrary nested expressions, local-only expressions, unsigned/mixed/wide arithmetic and general cross-relation predicates remain outside this subset. Checked intermediate i128 aggregate arithmetic can reject extreme cancellations. Source regressions added; build/runtime validation outstanding.

### Bounded symbolic join expressions
Nested signed integer +,-,* expressions referencing both inputs now have a separated polynomial SUM/COUNT path. Each local moment is calculated under the intersection of all original operand validity masks, including canceled terms; same-row products are never substituted by products of independent sums. Original typed expression trees are retained for conservative per-subexpression interval certification. If the certificate or checked representation arithmetic is inconclusive, UncertifiedExpression is returned rather than claiming SQL overflow. This subset has no general fallback yet. The SUM normalization caps intermediate terms at 128 and degree at 8, with bounded local moment/profile storage. COUNT needs only joint validity and certification, without polynomial expansion. Identical moment specifications share storage. Constant observed lanes use weighted block updates; otherwise local moments scan selected input rows, not joined pairs. Nested extrema, casts, unsigned/wide domains, and arbitrary high-degree circuits are not supported. No new dependency or storage format. Regression source added, not compiled or executed.

### Recursive separated join DAGs
Nested signed-integer SUM expressions first try structural separation into local expression DAGs on each input. A local subtree remains a subtree; products of rank-one factors and sums with a shared opposite factor are kept local, without monomial expansion or a polynomial degree cap on this path. Interned nodes are evaluated once per valid local row within each observation program, with reusable scratch space and the existing uniform-block shortcut. A bounded list of separated terms is contracted via local joint-mask sums. Mixed products of separated terms use bounded pairwise factor composition, symmetric square contraction and exact coefficient-row/column regrouping; structurally unsupported cases still fall back to the bounded polynomial representation. Original typed range guards and all operand validity requirements remain in force. Structural compiler caps nodes at 1024 and terms at 128; existing observation/profile limits still apply. Checked intermediate i128 overflow or inconclusive range proof may reject an expression; no general recursive contraction or arbitrary SAT claim. No new dependency or storage changes. Rust tests added but not executed.

Mixed composition is bounded by 4096 candidate factor products per structural compilation, 1024 temporary pair terms, 128 final terms and 1024 DAG nodes. Regrouping creates local weighted-sum DAGs when it reduces separated term count, without numerical rank approximation. Original guards and joint validity masks are unchanged; regrouped i128 intermediates can still be uncertifiable. No new dependency or storage changes. Added unexecuted Rust regressions for high-degree mixed products and signed coefficient regrouping.

### Adaptive exact coefficient rank compression
The final separated join representation can recover bounded linear combinations of local DAG roots, leaving nonlinear products opaque. It constructs an integer coefficient matrix and uses bounded unimodular elimination to factor it as U*V, verifying every reconstructed coefficient with checked i128 arithmetic. Only reductions with fewer separated contractions and no increase in total observation roots are selected. Rank zero preserves the original operand validity and typed overflow guard. Optional compilation-time failures retain the prior representation. Dimensions <=32 per axis, <=8192 coefficient products and <=131072 elimination updates; existing DAG/factor limits remain. This is exact rank on the chosen formal basis, not general tensor-train or functional rank minimization. Transformed runtime intermediate overflow can still yield UncertifiedExpression; no general runtime fallback. No new dependency or storage changes. Rust regressions added; not compiled or executed.


### DuckDB-style literal range and tuple predicates
Named-column WHERE predicates now accept inclusive BETWEEN / NOT BETWEEN and parenthesized literal IN / NOT IN tuples. They lower to the existing comparison and three-valued Boolean DAG before binding, preserving NULL (including NULL tuple elements), duplicate-insensitive membership and NOT semantics. The IN tree is balanced and all generated Boolean nodes count against the existing parser budget. Existing integer coordinate comparisons, VARCHAR dictionary comparisons, page pruning and mutation filters are reused; no new dependencies or storage format. Scope is the existing supported comparison domains and literal operands, not DuckDB's general combination casting, arbitrary scalar operands, list/map/subquery IN or projection expressions. Source-level regression tests cover reversed bounds, NULL, duplicate literals, precedence, text and DELETE; build/runtime validation outstanding.


### Exact multi-axis tensor-train kernel
The native Rust API `rustedduck::tensor::TensorTrain::try_compress(shape, coefficients)` generalizes the existing certified integer matrix factorization to bounded dense coefficient tensors with 2–8 local observation axes. Sequential row-major unfoldings use the same checked unimodular rank kernel as the existing two-input symbolic SQL planner. For nonzero tensors every reconstructed coefficient is independently verified before admission; the all-zero representation is exact by construction. Only candidates storing strictly fewer coefficient cells than the dense tensor are retained. The `contract` method contracts one vector of integer local observations per axis by successive bond-state updates, without expanding the coefficient tensor. No floating-point approximation or division of SQL values. Bounds: at most 32768 input cells, axis size and each matrix unfolding dimension <=32, existing matrix work budget per unfolding, at most 2000000 coefficient-reconstruction multiply/add pairs. Arithmetic failure or nonprofitable storage returns None; runtime arithmetic failure also returns None. This is a reusable checked kernel, not yet a multiway SQL aggregate plan, global runtime cost guarantee, sparse tensor compiler or general SQL fallback. Existing two-input SQL behavior remains unchanged. No new dependencies or storage changes. Three new Rust regression functions and the existing matrix tests are present in source. Independent Python reference checks reconstructed and contracted all 489 nonzero/decomposable cases among 500 generated low-rank cases (11 not decomposed by that reference); Rust compilation/runtime validation remains outstanding.


### Native multiway algebraic SQL execution
Scalar SUM and COUNT now support 3–8 INNER equijoin inputs when every physical equality component contains exactly one lane from each input, forming a shared (possibly composite) key. The existing native profile collector, dictionary recodes, local WHERE predicates and compressed block statistics are reused. The compiler retains original typed range guards and all operand validity requirements, including canceled terms. Local joint-mask moments are contracted by a certified integer tensor train when a bounded dense coefficient representation passes certification and a structural cost check against the sparse term path; otherwise use exact sparse contraction. Tensor runtime arithmetic failure retries the sparse representation. COUNT(*) in mixed aggregates uses profile multiplicities, COUNT(expression) uses joint valid counts. No joined row tuples are generated. Empty SUM remains NULL, empty COUNT zero. The existing pure COUNT(*) graph optimizer is unchanged. Current multiway polynomial compiler: <=128 terms, degree <=8, <=4096 candidate products, existing tensor dimension/size limits; total profiles bounded by max_factor_rows. No recursive high-degree multiway DAG compiler, arbitrary non-shared-key joins, grouped multiway aggregates, outer joins, unsigned/wide expression operands or universal runtime fallback. Unsupported shapes fail explicitly. Four Rust regression functions added, including a logical 8000-row join under a three-profile budget. Independent SQLite reference comparisons of the algebraic identities passed for 600 randomized admitted-shape nonempty cases across 3–8 inputs; Rust compilation and runtime validation still outstanding. No new dependency or storage format.


### Recursive multiway structural execution (PNP-001 T60/T74/T75/T76)
The 3–8 input shared-key SQL SUM compiler now tries an interned local-DAG separation before polynomial expansion. Each separated term contains one local root per input and an exact checked integer coefficient. A whole single-input subtree is preserved regardless of formal polynomial degree; products compose local roots, symmetric products share pairs, and terms differing on only one axis can be merged into a balanced weighted local DAG. Only final observation roots and their reachable nodes enter the existing MomentSpec evaluator. Original typed range guards and all original operand NULL masks are bound before representation selection, including canceled terms. The existing tensor cost check and exact sparse contraction apply to the resulting observation interface; structural compilation failure falls back to the prior bounded polynomial compiler. Tensor arithmetic failure retries sparse contraction over the chosen observations, not a general row-wise or alternate-representation runtime fallback. Limits: 1024 interned nodes, 4096 candidate products, 1024 temporary terms, 128 retained terms, existing observation/profile limits; no fixed degree cap on successful structural separation. Mixed terms can still grow, and low formal degree/rank is not a universal cost guarantee. Current scope remains shared-key inner joins with scalar signed-integer SUM/COUNT. This transfer uses elementary exact finite-sum identities over checked integers rather than assuming a finite-field quotient theorem applies to SQL. Research references: [T60 gate structure](https://github.com/tonnestate/FruitStack-Eval/blob/cc/pnp001-research-graph-export-20261127/results/PNP-001-research-graph-export/proofs/documents/theory/T60-gate-ideal-saturation-and-canonical-selector-algebra-2026-11-28.md), [T74 OFA](https://github.com/tonnestate/FruitStack-Eval/blob/cc/pnp001-research-graph-export-20261127/results/PNP-001-research-graph-export/proofs/documents/theory/T74-observational-factor-algebra-2026-11-28.md), [T75 reachable-relative compatibility](https://github.com/tonnestate/FruitStack-Eval/blob/cc/pnp001-research-graph-export-20261127/results/PNP-001-research-graph-export/proofs/documents/theory/T75-ofa-literature-composition-2026-11-28.md), [T76 recursive compression](https://github.com/tonnestate/FruitStack-Eval/blob/cc/pnp001-research-graph-export-20261127/results/PNP-001-research-graph-export/proofs/documents/theory/T76-ofa-rsc-recursive-compression-2026-11-28.md). Four added Rust source regressions: degree-12 SQL, mixed factors and canceled NULLs, a 1024-formal-monomial product of five local sums, and a synthetic three-axis repeated-squaring DAG (degree 2^20 per axis, 21 local nodes per axis). Independent Python/SQLite reference comparison of the degree-4-local-factor identity with NULL, duplicates, empty results and shared-key filtering: 600 random cases across 3–5 inputs, zero discrepancies. This validates the identity, not Rust execution; compilation and runtime validation remain outstanding. No new dependency or storage format.


### Adaptive reachable observable interface compression (T76 §4)
The shared-key 3–8 input scalar SUM path now optionally reduces actual local observation matrices in batches of at most 32 matching key profiles. For each eligible input, checked integer elimination certifies M=A B entry by entry, where rows of M are reachable joint-mask observation vectors. Each axis of the sparse coefficient tensor is transformed by B; contraction for that batch then uses the coordinates A. This is a reachable-relative exact restriction of the existing observation interface, not a general minimal quotient or a global certificate. All original typed range guards and joint validity counts remain in the SQL merge path, including canceled terms and zero-rank cases. Admission requires at least four terms and four profiles, observation width <=32 per axis, <=8192 coefficient-substitution products, <=128 retained intermediate terms, and a strictly lower estimated arithmetic cost including basis discovery/substitution versus the cheaper existing sparse/tensor path. The estimate is not a measured runtime bound; unsuccessful speculative discovery still costs work. Failed discovery, overflow or an unprofitable candidate retains the original representation; reduced runtime contraction failure retries the existing tensor/sparse path. Certificates are batch-local and never reused across queries or observation changes. This does not yet reduce the cost of collecting the original moments or provide arbitrary JOIN-graph/SQL fallback. Three Rust source regressions added. Independent Python reproduction of checked elimination and coefficient substitution: 400 generated cases, 196 admitted, 204 declined, 3706 admitted contractions compared with the unreduced exact expression, zero discrepancies. A separate SQLite reference checked both SQL fixture queries (35 keys including a batch boundary, NULL and local filtering). These checks validate the reference arithmetic, not compilation or execution of the Rust implementation. No new dependencies or storage changes. Rust build/runtime unverified.


### Structural observation elimination before scan (T74/T75/T76)
For the structural 3–8 input shared-key scalar SUM compiler, each local axis now optionally constructs a bounded coefficient matrix of required downstream contexts against a formal basis of local DAG roots. Linear sums/differences and literal scales are normalized; nonlinear products remain opaque. Certified integer factorization M=UV replaces the original local observation roots with the weighted basis functions specified by V and rewrites the global sparse terms using U. This is a query-local, symbolic restriction of the required observation interface, not a universal minimal quotient. A candidate is retained only if it reduces the number of local observation roots, does not grow the reachable local DAG or the number of global sparse terms, and passes exact coefficient reconstruction. Zero-rank interfaces require no value observations; the independent original NULL mask, valid-row counts and typed range guards remain mandatory. Matrix dimensions <=32, <=8192 linear-form coefficient contributions per axis, existing rank/term/DAG limits. Compilation failures retain the previous representation. If a selected elimination later returns UncertifiedExpression, Overflow or InputFactorLimit, the read-only SQL query retries once with pre-scan elimination disabled, against the same snapshot. This is not a universal row-wise fallback. The prior reachable-profile and tensor optimizers remain available. No new dependency or storage format. Three Rust regression functions added, including reduction from two roots/five live nodes to one root/one live node, zero interfaces, strict NULL and empty-result semantics. Independent Python reference reproduction: 500 generated integer matrices, 427 with rank below original column count (including 104 zero-rank), 6000 exact contractions, zero differences. SQLite independently confirmed three SQL fixture expectations. These are mathematical/reference checks, not Rust compilation or runtime tests. No benchmark or universal speedup claimed.


### Recursive global interface reduction (T74/T75/T76)
The structural multiway SUM compiler now applies certified context-matrix elimination at mixed intermediate DAG nodes before their parents generate factor products. It revisits axes until no admissible reduction is found or the shared attempt budget expires: a later axis reduction can unlock an earlier one. Accepted transformations strictly reduce the selected axis's observation-root count, never grow its live local DAG or sparse term count, and introduce no roots on other axes. This is a bounded closure under the implemented rewrites, not a proof of globally minimal interfaces. At most 64 candidate attempts per expression, with 16 reserved for the final interface; the existing matrix, coefficient, DAG and term limits remain. Rejected trials leave the retained DAG unchanged. If optimized structural compilation fails, try the previous structural compiler before the polynomial fallback. The existing read-only retry without optional elimination handles the admitted arithmetic/profile errors; original typed range guards and all original NULL dependencies remain. No new dependencies or storage changes. Four Rust source regressions cover cross-axis cascading, intermediate reduction before a parent square (expected pair-work 5 to 3), shared attempt exhaustion, and SQL strictness. Independently executed reference checks: 2401 exhaustive integer evaluations of the cascading identity, 500 randomized SQLite queries (260 NULL SUM results), zero discrepancies, and the published SQL fixture returned (3380,8,12). These are reference checks, not Rust execution or a benchmark. Rust compilation remains unverified. The current SQL scope remains 3–8 inner equijoin inputs with common equality coordinates and scalar signed-integer aggregates; arbitrary join graph interfaces are not yet implemented.


### General algebraic multiway equality graphs (PNP-001 structural transfer)
Scalar signed-integer SUM and COUNT over 3–8 INNER equijoin inputs can now also use distinct equality-class scopes, rather than requiring every relation to share one composite key. Transitive equality classes become factor variables; multiple physical columns of one input in the same class must all be non-NULL and agree after the existing query-local key recoding. Existing local filters, structural DAG compilation, joint validity masks, observation elimination and profile collection are reused. The graph path contracts each separated signed observation term over the actual local factor scopes. A separate natural-number contraction determines valid multiplicity, so an algebraic zero is not confused with an empty SQL SUM. The incidence-forest evaluator is generalized to checked semiring weights: acyclic graphs use sparse boundary messages, with no row-pair materialization. Cyclic graphs use the existing generic projected factor planner only when the conservative product of input factor support sizes is within max_factor_rows. A shared 8,388,608-unit structural work estimate bounds admission across the graph contractions; it is not a hard memory or CPU budget. Before scalar evaluation, the original typed guard is certified against conservative local profile extrema; unmatched profiles can cause safe rejection, even if the actual joined expression would fit. Checked intermediate overflow can also reject. The common-key fast path remains unchanged; its runtime tensor and reachable-batch optimization is not yet generalized to arbitrary graph boundaries. General graph execution uses the existing symbolic pre-scan reductions and sparse separated terms, not a new independent database engine. No grouped multiway, outer joins, arbitrary SQL predicates, or universal row-wise fallback. Five Rust regression functions added, including a 400-row logical join under a 41-profile budget, cyclic cancellation, multiple local equality coordinates and text-key recoding. Executed independent Python variable-elimination reference compared against 600 SQLite queries (300 chains, 300 triangles): zero discrepancies, 424 NULL sums and 63 valid zero sums. Six additional SQL fixture queries independently checked in SQLite. These checks do not execute the Rust source. Rust compilation remains unverified. No new dependency or storage format.


### Adaptive rank-coordinate separators for algebraic JOIN graphs (T76)
Cyclic 3–8 input scalar SUM/COUNT equality graphs now attempt exact rank-coordinate feedback conditioning before the Cartesian-support fallback. An eligible binary factor is unfolded on its two observed key domains (each <=32), including absent/zero entries. The existing checked integer rank kernel certifies M=UV entry by entry. If the rank is below both boundary dimensions and the two resulting factors contain strictly fewer stored nonzero entries than the original, replace M(x,y) by sum_h U(x,h)V(h,y), with a fresh query-local latent coordinate h. Only a certified residual incidence forest after conditioning on h is admitted. Every branch is contracted by the existing weighted forest kernel, so no joined SQL rows are constructed by this path. This is a bounded exact matrix-interface transfer from PNP-001 [T76 §4](https://github.com/tonnestate/FruitStack-Eval/blob/cc/pnp001-research-graph-export-20261127/results/PNP-001-research-graph-export/proofs/documents/theory/T76-ofa-rsc-recursive-compression-2026-11-28.md), not general multi-axis tensor minimization or a guarantee of minimal separators. The natural validity/count channel rejects negative basis weights; signed SUM permits them. Failed rank discovery, unprofitable representation or checked transformed overflow declines. The existing separator module now also supports ordinary exact semiring-weighted feedback conditioning, allowing full-rank cyclic factors when a single coordinate breaks the cycles and its common support fits the existing <=32 branch and execution limits. Original COUNT memoization is preserved. At most four rank trials and 262144 setup units per contraction, with a conservative reservation for the existing matrix kernel; speculative work is charged to the graph allowance. The ordinary Cartesian path's estimated work is reserved when it was already admissible. Acyclic graphs and common-key execution remain unchanged; original NULL counts and typed guards are not compressed away. Four new Rust source regressions cover signed rank decomposition, rejection, a dense 512-row cyclic SQL result and a full-rank cyclic fallback, both SQL fixtures under a 192-profile limit. Independently executed Python reference: 600 generated signed matrices, 431 admitted exact rank splits and contractions, 169 declined; 250 randomized SQLite cycle queries, 643 admitted channel splits, 24 NULL sums, 80 valid zero sums, no discrepancies. Both dense SQL fixtures independently verified in SQLite. No new dependency or storage format. Rust compilation/runtime verification and performance benchmarks are outstanding. Higher-order factor splits, multi-coordinate feedback separators and general reachable-boundary tensor trains remain open.


### Recursive multi-separator tensor networks (PNP-001 T76)
The cyclic scalar SUM/COUNT path now also composes up to two independently certified tensor unfoldings and tries feedback sets of up to three coordinates. Each cut of a 2–4 axis factor uses the exact integer rank kernel on the observed tuple projections (each dimension <=32, missing entries zero). Both stored nonzero entries and key-plus-weight cell count must strictly decrease. Fresh latent coordinates are private to the contraction; every changed network is recertified against the actual weighted support and residual incidence forest. The natural channel declines negative/unrepresentable weights. Candidate feedback sets are bounded (16 eligible coordinates, 128 sets, at most 64 candidate assignments); complete projected tuple support is checked per factor before branch execution, not assumed from unary intersections. Branches borrow unchanged factors and contract the residual forest using the existing semiring executor. Up to four rank trials and 262144 setup units per network discovery, plus the shared SQL graph work allowance and existing separator execution caps. The selected candidate's work is reserved during further discovery. Checked overflow or failed admission declines the optional network; ordinary separators and the original bounded factor path remain available. No persistent rank-certificate reuse, no assumption of rank-safe Hadamard composition or general polynomial complexity. The mechanism transfers T76's exact reduced-interface and revalidation discipline, not its finite-field-specific identities. Three additional Rust regression functions cover signed higher-order reconstruction, joint feedback and a connected five-relation SQL graph with two cycles and a 32-profile budget. Independent executed Python reference checks: 400 generated four-axis matrices, 345 admitted by rank and cell-count tests, 345 exact contractions, zero differences; 300 SQLite comparisons on two-cycle graphs, 150 NULL sums and 62 valid zero sums, zero differences; SQL fixture (2048,64,64) confirmed. The Python rank calculation uses unbounded integers and does not model all Rust work/overflow guards. Rust compilation and runtime tests remain unverified. General tensor minimization, arbitrary axis partitions, larger feedback sets and full observational-closure basis discovery remain open. No new dependencies or storage changes.

### DuckDB INSERT target-column compatibility
Native `INSERT INTO t (b,a) VALUES (...)` and the optional `BY POSITION` modifier now bind a statement-local target list, preserving supplied order rather than storage order. Omitted columns and explicit `DEFAULT` cells use the declared default (NULL if absent; see persistent defaults below). Native physical lanes, including both coordinates of wide integers, are filled without a new storage format. Unknown/duplicate targets, inconsistent row widths and invalid typed values fail before rows or dictionary changes are published. Positional INSERT is retained; the existing SQL journal replays the expanded grammar. See [DuckDB INSERT](https://duckdb.org/docs/current/sql/statements/insert). The initial target-list implementation has since been extended with query INSERT, BY NAME and constant defaults (see below); arbitrary DEFAULT expressions, RETURNING, conflict clauses and general implicit casts remain unsupported. Three source regressions cover typed/reordered/omitted columns, rejected multi-row mutations, WAL replay, checkpoint and rollback. Rust compilation and runtime validation remain outstanding; no new dependencies.

### DuckDB query INSERT compatibility
Native `INSERT INTO t SELECT ... FROM s`, explicit target lists, `BY POSITION`, `BY NAME` and parenthesized SELECT sources are supported within the existing SELECT subset. Source output headings bind BY NAME; unknown or duplicate names and column-count mismatches reject even empty results. Missing target columns receive their declared default, or NULL if absent. The source is fully materialized within existing SELECT result limits before target mutation, so self-import reads the pre-insert rows. Signed/unsigned integers including 128-bit values, BOOLEAN, VARCHAR and NULL are transferred through the same checked native INSERT binder and compressed storage; general implicit DuckDB casts and LIST targets remain unsupported. Durable query INSERT lowers to escaped literal VALUES before WAL admission, checks the existing SQL parser/token limits and existing 1 MiB record/transaction limit, and replays the selected values rather than re-running the query. Empty imports do not add a WAL record. No new storage or WAL format, no new dependencies. Three Rust source regressions cover mapping, self-import, rejected targets/conversions, wide integers, rollback and materialized recovery; compilation and runtime validation remain outstanding. This path is bounded materialization, not yet streaming INSERT SELECT. Reference: [DuckDB INSERT](https://duckdb.org/docs/current/sql/statements/insert).

### DuckDB CREATE TABLE AS SELECT
Native CTAS creates a new table from an existing supported SELECT, including parenthesized sources and schema-only copies with LIMIT 0. Output types are determined from source schemas and the existing scalar binder, not inferred from returned values; COUNT maps to BIGINT, integer SUM to HUGEINT. Existing SQL operator/type restrictions still apply. The current unquoted identifier grammar requires unique simple output names (use AS aliases for generated or duplicate names); LIST columns and unsupported expression types are rejected. The complete result is bounded by the existing SELECT/table limits and staged in a private native catalog before publishing the entry. Durable CTAS journals literal CREATE and VALUES as one existing transaction frame or ordinary members of the enclosing transaction, with admission before publication and no replayed SELECT. No new dependency or storage format. Three Rust source regressions cover typed and empty tables, aggregates, failure atomicity, WAL recovery and rollback. Rust compilation and runtime validation remain outstanding. No streaming CTAS, OR REPLACE, WITH NO DATA, FROM-first syntax, or general type inference compatibility is claimed. Reference: [DuckDB CREATE TABLE](https://duckdb.org/docs/current/sql/statements/create_table).

### DuckDB ALTER TABLE compatibility
Native `ADD [COLUMN]` with the implicit or explicit NULL default, `DROP [COLUMN]`, `RENAME [COLUMN] old TO new` and `RENAME TO` are supported for existing scalar types. Renames are catalog-only and retain existing disk page references. Width changes stage new block wrappers before publication, clone retained immutable compressed columns (including both lanes of wide types), and create constant NULL lanes for additions. Existing disk pages are decoded and rewritten on the next checkpoint rather than reused with an incompatible width. Dropping the final VARCHAR resets the dictionary; dropping the final logical column is rejected. Physical width remains capped at 256 lanes and width-changing rewrites at 16,777,216 logical cells per table (a conservative admission limit, not a byte memory cap). Existing transaction snapshots and WAL replay include ALTER mutations. Three Rust source regressions cover native data, wide lanes, rejected schema edits, rollback, disk-page reuse on renames and recovery/checkpoint. Rust compilation/runtime verification remains outstanding. No new dependencies or storage format; constraints, IF EXISTS and nested STRUCT fields remain unsupported (ALTER TYPE and constant defaults are documented below). Reference: [DuckDB ALTER TABLE](https://duckdb.org/docs/current/sql/statements/alter_table).

### DuckDB ALTER COLUMN TYPE: certified logical-domain transport
Native `ALTER [COLUMN] x TYPE t`, `SET TYPE` and `SET DATA TYPE` support the existing signed/unsigned integer and BOOLEAN domains, including the two-coordinate 128-bit types, and conversion of these values to VARCHAR. Equal source/target types are no-ops. The existing narrow cast kernel retains compressed columns when exact range admission proves the physical representation is valid; UBIGINT to wide integer can reuse the existing biased low lane for an all-valid block. All-NULL columns use constant NULL lanes. Other conversions decode logical values and check target admission, including joint wide coordinates. VARCHAR output uses exact per-block source-coordinate classes to compute one dictionary ID per distinct value; NULL validity is independent. A failed late conversion publishes neither catalog nor dictionary changes. Changed type tags require new block wrappers and checkpoint pages; the existing ALTER cell/width limits, WAL and transaction rollback apply. Research consulted: [T77 HAC §8](https://github.com/tonnestate/FruitStack-Eval/blob/cc/pnp001-research-graph-export-20261127/results/PNP-001-research-graph-export/proofs/documents/theory/T77-hac-heterogeneous-algebraic-composition-2026-11-28.md) and [T78 GIC §1](https://github.com/tonnestate/FruitStack-Eval/blob/cc/pnp001-research-graph-export-20261127/results/PNP-001-research-graph-export/proofs/documents/theory/T78-gic-graph-interface-compression-2026-11-28.md). This uses exact value equality and checked recoding, not an assumption that SQL casts are semiring homomorphisms or a new general quotient theorem. Three Rust source regressions cover wide boundaries, NULL, late overflow, rollback, formatting and persistence. Independent Python reference checks of the physical integer coordinates: 3,420 valid 128-bit round trips, 6,620 out-of-domain rejections, and 10,010 u64-to-wide coordinate-reuse comparisons, zero discrepancies. This validates the reference identities, not the compiled Rust implementation. No VARCHAR-to-numeric, USING expressions or constraints yet; constant defaults are documented below. No new dependency or storage format. Rust compilation/runtime verification remains outstanding. Reference: [DuckDB ALTER TABLE](https://duckdb.org/docs/current/sql/statements/alter_table).

### Persistent constant column defaults
DuckDB-style literal `DEFAULT` in CREATE TABLE and ADD COLUMN, ALTER COLUMN SET/DROP DEFAULT, INSERT DEFAULT cells, omitted target columns and INSERT DEFAULT VALUES are supported. Explicit NULL overrides a default. ADD COLUMN fills existing blocks with native constant lanes; SET/DROP DEFAULT changes future inserts only. CTAS copies types and names, not defaults. Defaults are stored once per physical lane with checked type, dictionary and joint 128-bit NULL invariants. Type changes recode the default along with data, and transaction snapshots preserve it. Native manifest RDUCK012 and standalone/journaled snapshots RDUCK013/014 extend catalog metadata only; previous formats remain readable and catalogs without non-NULL defaults continue to use existing formats. Existing page codecs and SQL WAL frames are unchanged. Three source regressions cover omission/NULL, type changes, CTAS, rollback, replay, checkpoint and compaction. Independently executed 120 SQLite reference cases for constant defaults, omission, explicit NULL, ADD COLUMN backfill and rollback, with zero mismatches; these are not Rust or DuckDB runtime tests. Only constant literals supported by the existing type binder are admitted; arbitrary default expressions, sequences and UPDATE SET DEFAULT are not yet supported. Rust compilation/runtime verification remains outstanding. References: [DuckDB ALTER TABLE](https://duckdb.org/docs/current/sql/statements/alter_table), [DuckDB INSERT](https://duckdb.org/docs/current/sql/statements/insert).
