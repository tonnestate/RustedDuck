# RustedDuck

**Don't reinvent the database. Reinvent the work it has to do.**

A research-driven database engine in Rust, combining the best of open-source database engineering with exact mathematical reduction from our P vs NP research programme, PNP-001.

**DuckDB is our reference, not our ceiling.**

[Architecture](docs/CONCEPT.md) · [Compatibility contract](docs/COMPATIBILITY.md) · [Engineering review](docs/EXECUTION_REVIEW.md) · [PNP-001 research](https://github.com/tonnestate/FruitStack-Eval/tree/056bc96a17aa9d2812c20b51eebec0ce6c74f343/results/PNP-001-research-graph-export)

> **Development status:** experimental execution kernel, pre-alpha. The current implementation has not yet been build-validated or benchmarked. SQL compatibility, persistence, transactions and native JIT are development targets, not available product features.

## The opportunity

Database engines have spent decades learning how to perform enormous amounts of work efficiently. The open-source ecosystem makes much of that engineering knowledge accessible: columnar execution, vectorized processing, compression, native compilation, join optimization, memory management and concurrency.

At the same time, our PNP-001 programme investigates the mathematical structure of computation itself: universal representations, graph invariants, algebraic elimination, exact compression, composition and the relationship between structural complexity and information.

RustedDuck brings these two worlds together.

Instead of starting another database from an empty design document, we start from established database engineering and ask a harder question:

**Can we compute the same exact result while doing fundamentally less work?**

Not by approximating answers. Not by assuming P ≠ NP. Not by replacing practical algorithms with exponentially larger mathematical encodings. By recognizing structure, removing redundant computations and choosing a representation that is appropriate for the actual query.

The ambition is a single native Rust engine targeting both DuckDB's analytical interfaces and MariaDB's transactional interfaces, with an independent mathematical execution architecture underneath.

## Three engineering foundations. One research engine.

| Foundation | What RustedDuck takes from it |
| --- | --- |
| [DuckDB](https://github.com/duckdb/duckdb) | The analytical database reference: columnar storage, vectorized push execution, adaptive factorization, query optimization, compact physical representations and interoperability. MIT-licensed source is a potential component donor. |
| [pgRust / Gravity](https://github.com/malisper/pgrust) | A modern rethinking of PostgreSQL: Rust-oriented engineering, native pipeline compilation, late materialization, scheduling and unified resource management. Architectural reference, not an embedded PostgreSQL engine. |
| [Vortex](https://github.com/vortex-data/vortex) | Encoding-aware execution: calculate on dictionary values and compressed representations, preserve encodings, expand only when necessary. Apache-2.0 component candidate; architectural principles already integrated. |
| [PNP-001 / FruitStack](https://github.com/tonnestate/FruitStack-Eval) | Exact algebraic reduction, universal representations, semantic equivalence, structural reasoning, observable spaces and a research graph that connects results across theoretical computer science. |

We also draw on HyPer, Umbra, FastLanes, Cranelift and relevant peer-reviewed research. No existing engine defines the upper limit of what we can build.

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

The diagram is the target architecture, not a claim that every layer exists today. The current core exposes a physical Rust API and exact sparse factor operations.

The governing rule is to minimize **total** execution cost:

$$
T=T_{\mathrm{planning}}+T_{\mathrm{representation}}+
T_{\mathrm{reduction}}+T_{\mathrm{compilation}}+
T_{\mathrm{execution}}+T_{\mathrm{materialization}}.
$$

A mathematically smaller representation is not automatically cheaper. A faster kernel is not automatically a faster query. Every transformation must respect observable semantics, and its own construction cost must be accounted for.

Simple queries should run directly on efficient native blocks. More complex queries should use the mathematical motor only where it can improve the computation. Where a reduction is not admissible or its cost is excessive, conventional execution remains available.

## Research first. Engineering second.

For each major component:

1. Examine the best available implementations, including their source code and architectural limitations.
2. Study primary research rather than rely on benchmark headlines.
3. Search the existing PNP-001 research corpus before commissioning additional work.
4. Identify exact mathematical improvements and establish their assumptions.
5. Reuse compatible, useful components where appropriate; independently implement where a smaller or better-fitting solution is justified.
6. Validate correctness and total workload cost before claiming superiority.
7. Return genuinely useful new identities, algorithms, counterexamples and limitations to the research programme with provenance and verification status.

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
| Filter execution | Exact three-valued predicates, immutable-block cache, zone metadata, shared-expression DAG and wordwise evaluation |
| Query execution | Borrowed block push scans, prepared scan/aggregate plans, checked integer COUNT/SUM/MIN/MAX |
| Compressed computation | Dictionary comparisons, affine filter boundaries, shared selection moments and affine aggregates |
| Hardware specialization | Monomorphized Rust kernels, const-generic aggregation, optional runtime AVX2 and little-endian AArch64 NEON comparison paths |
| Relational bridge | Restricted exact inner-equijoin bag counts and grouped counts via the factor planner |

These features are implemented at source level, but compilation and independent correctness validation remain outstanding. There are no measured RustedDuck performance results yet. The initial core is intentionally dependency-free. The optional explicit SIMD module is the only current local unsafe-code exception; it remains disabled by default.

### Where to look

| File | Purpose |
| --- | --- |
| [src/lib.rs](src/lib.rs) | Exact semiring and factor execution |
| [src/reduce.rs](src/reduce.rs) | Boundary reduction and support propagation |
| [src/substitution.rs](src/substitution.rs) | Functional and bijective substitutions |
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
- **A unified storage engine:** compact columnar storage for analytics, efficient transactional access, bounded memory, spill, indexing, recovery and concurrency.
- **DuckDB compatibility:** embedded API, CLI, SQL semantics, language bindings and analytical file interoperability.
- **MariaDB compatibility:** client/server protocol, SQL dialect, sessions, prepared statements, transactions and existing client ecosystems.

Compatibility is a semantic contract, not an obligation to reproduce either engine's internals. SQL dialect behavior, file formats, extension ABIs and transaction guarantees are distinct obligations. See the [compatibility contract](docs/COMPATIBILITY.md).

## Donor policy and licensing

Open source is an engineering advantage. We intend to reuse what is already excellent instead of rebuilding it for its own sake.

- DuckDB's [MIT license](https://github.com/duckdb/duckdb/blob/main/LICENSE) permits reuse under its stated notice requirements.
- Vortex is an architectural donor today and a candidate for Apache-2.0 component reuse. The inspected implementations are pinned in the concept documentation.
- pgRust is an architectural reference. Its AGPL-3.0-covered code is not copied into RustedDuck. Separately licensed components require individual review.
- Code reuse requires file-level provenance, applicable license notices, dependency review and compatibility with the project's eventual license. Reimplementing public mathematical identities and architectural concepts is distinct from copying source code.

The RustedDuck project license has not yet been selected. This README does not grant a license to its own code or imply any endorsement by the referenced projects. No DuckDB or Vortex runtime is currently embedded, and no upstream source has been imported in the existing kernel.

## The standard we set for ourselves

Correctness before performance claims. Exactness before reduction. Total cost before microbenchmarks. Research before implementation. Useful reuse before reinvention.

Our ambition is to combine the strongest ideas from modern database systems with the mathematical knowledge accumulated across theoretical computer science — and to make that knowledge useful in a real engine.

**Build on the best. Question its limits. Compute less.**
