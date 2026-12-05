# Apache Arrow interoperability

RustedDuck retains its native compressed store, SQL executor and MVCC coordinator.
The optional Arrow adapter targets the Apache Arrow Rust crates 60.1.0; it is
not an alternate execution engine.

## Features

- `arrow`: typed RecordBatch and RecordBatchReader import/export, Arrow IPC file and stream.
- `arrow-ffi`: owned Arrow C Stream descriptors and upstream release callbacks.
- `arrow-ipc-lz4` and `arrow-ipc-zstd`: optional IPC compression with caller-supplied IpcWriteOptions.
- Default features remain empty.

## Rust access

```rust
use rustedduck::database::{Database, arrow::{ImportMode, write_arrow_stream}};

let mut db = Database::default();
db.execute("CREATE TABLE t(x BIGINT)")?;
db.execute("INSERT INTO t VALUES (1), (NULL)")?;
let mut bytes = Vec::new();
write_arrow_stream(&mut bytes, db.arrow_table("main", "t")?)
    .map_err(|e| rustedduck::database::DatabaseError::Sql(e.to_string()))?;
db.import_arrow_stream("main", "copy", bytes.as_slice(), ImportMode::Create)?;
let batch = db.query_arrow("SELECT x FROM copy")?;
# Ok::<(), rustedduck::database::DatabaseError>(())
```

- Base-table readers emit one native block per record batch and preserve the
  declared schema even for an empty table. Owned readers retain immutable
  storage views after the connection closes.
- Typed query export uses the native binder and existing result limits.
- Create/append imports validate every batch and stage the entire operation.
  No SQL text generation or external database is used.
- DurableDatabase publishes imports through the physical WAL in autocommit;
  use SqlConnection for explicit MVCC transactions, concurrent appends and rollback.
- C Stream import/export transfers an owned descriptor. The native
  `arrow-ffi` ABI exposes `rd_arrow_query`, `rd_arrow_table`,
  `rd_arrow_import`, `rd_arrow_register`, `rd_arrow_register_lazy` and
  `rd_arrow_unregister`, `rd_arrow_register_ipc` and `rd_arrow_query_stream`.
  See `bindings/c/arrow.h`. These are RustedDuck symbols, not a DuckDB binary ABI.
- `SqlConnection::register_arrow(name, reader)` consumes the reader into
  a session-local read-only native relation. SELECT and typed/Arrow reads
  resolve the registered name; unregister removes it. Registrations are
  independent of transaction rollback and never enter the WAL. Persistent
  name collisions fail. CTAS and INSERT SELECT resolve registered inputs
  before publishing ordinary tracked SQL writes; registered targets are
  read-only.
- `register_arrow_lazy(name, reader)` and `rd_arrow_register_lazy` transfer
  an owned, Send-capable reader and validate its declared schema without
  consuming rows. Native SQL resolves referenced registrations before
  reading them; unused sources are normally untouched (dependency
  analysis conservatively admits a source when it cannot decide).
  On the first read the entire source is validated and cached as a
  session-local native snapshot. Failed or changed-schema streams
  remain failed until unregister; unregistering an unused source drops
  it without consuming batches. This is deferred materialization, not
  streaming SQL execution or pushdown. Foreign Python C Stream registration
  remains eager to avoid executing Python producer callbacks under a native
  connection lock. Repeatable sources below use a separate contract.
- On little-endian hosts, flat BIGINT, microsecond TIME and compatible
  timestamp lanes share existing signed values and validity allocations
  with Arrow, even in mixed base-table blocks. Other columns are converted
  independently. The exported batch retains the immutable owner.
- CREATE and APPEND imports retain matching signed physical value
  allocations independently in mixed batches. Other lanes use the
  same native logical encoder as SQL INSERT. On little-endian hosts
  whole-word aligned validity buffers can also be retained; other
  bitmaps are rebased. Constant lanes may be compressed.
  Native range, row, NOT NULL, CHECK, unique/expression-key and foreign
  key checks apply before publication. Late reader failures discard the
  whole staged import. Concurrent MVCC appends retain immutable lanes
  where possible, translating dictionary coordinates as needed.
  Noncontiguous row gathers or durable serialization may require copying.
- Python exposes register/unregister, arrow, fetch_record_batch and
  fetch_arrow_table via the CPU C Stream capsule protocol; the cursor
  exports its already-executed unread rows. PyArrow is required only for
  Python Arrow interoperation.

## Repeatable sources and streaming execution

`SqlConnection::register_arrow_source(name, Arc<dyn ArrowScanSource>)`
registers a stable repeatable relation. `ArrowScanRequest` lists the
required projected source columns, including predicate-only columns, and
an optional SQL three-valued integer/NULL/Boolean-combination predicate.
Providers may ignore the predicate but must never omit a TRUE row or
change row order/multiplicity. Native SQL evaluates the complete residual.

`IpcScanSource` is the built-in provider for bounded immutable Arrow IPC
files and streams. It reopens projected IPC readers and filters exact
integer/NULL predicates before conversion into native SQL blocks.
Contiguous filters share slices; sparse filters use Arrow selection
kernels, with native residual fallback for unsupported codecs.

`query_arrow_stream` returns an owned RecordBatchReader for eligible
single-relation column projections, including aliases, WHERE, and global
LIMIT/OFFSET. No full result or native source table is accumulated.
The scanner binds against an empty projected schema before opening the
reader, validates every returned batch and executes bounded native blocks.
Eligible ordinary SQL SELECTs use this path too, retaining the existing
materialized result limit. Streamed readers can outlive the connection;
iteration failures are stream errors. Explicit streaming also supports the stateful and row-local operators
listed below. Other SQL shapes use ordinary native materialization;
the streaming API rejects unsupported shapes rather than pretending
they have streamed execution.

Scalar contiguous output shares exact compatible Arrow allocations,
including UTF-8 and binary, when all rows of the block survive the
residual. Native base tables also retain producer arrays for signed
8/16/32-bit, unsigned 8/16/32/64-bit, BOOLEAN, DATE32, FLOAT32/FLOAT64
and narrow Decimal32/64. Ordered native coordinates are interpreted
on demand. Noncanonical IEEE signed zero and NaN representations
normalize on export, Decimal32/64 export widens to canonical Decimal128,
and constant columns may be compressed. Durable serialization may
materialize physical lanes. Native word-oriented predicate bitmaps still
rebase nonaligned NULL masks.

Python accepts IPC bytes and returns a real PyArrow reader for eligible
streaming SELECTs. Node accepts IPC Buffers and exposes asynchronous
independent per-batch IPC output. C exposes both through the native ABI.
JDBC and ODBC remain standard row-based adapters with their existing
materialized execution path. None of these changes establishes complete
DuckDB client or binary ABI parity.

## Native snapshot streaming and wide zero-copy

Explicit streaming SELECT now accepts native stored tables (including
schema-qualified names) and session registrations in addition to
repeatable external providers. Stored tables retain an immutable MVCC
snapshot and project requested columns before Arrow conversion. Eager
registrations reuse their native blocks; one-shot deferred registrations
still materialize at first use. Native-source filters are evaluated by
the residual SQL path. The current native snapshot adapter exports
projected blocks to Arrow and imports each bounded block for residual
evaluation; it is not a general native streaming query planner.

The streaming result retains compatible column buffers independently
of conversions required for other columns. Canonical IEEE representations
can also be retained. Original Arrow NULL buffers, including unaligned
slices, remain attached to native columns; native word-oriented
operators may initialize a separate lazy rebased bitmap. Contiguous
slices preserve the original NULL descriptor.

Arrow-native input also retains Float16, Date64, Time32 and exact
nanosecond TIME, timezone timestamp units, Decimal128/256 and the
validated two-lane DECIMAL, HUGEINT, UHUGEINT, UUID, INTERVAL and
duration domains. Wide lanes share one producer array. Canonical
Decimal128, Decimal256(39,0), UUID and month/day/nanosecond interval
arrays can be reused on export if both lanes still refer to the same
source. Exact temporal conversion and precision validation occur before
publication. Converted units, noncanonical floats, noncontiguous gathers,
durable serialization and incompatible output encodings may copy.

Prepared streaming is exposed as
`SqlConnection::query_prepared_arrow_stream(&template, &values)`,
`rd_execute_prepared_arrow_stream(statement, out)`,
Python `query_arrow_stream(sql, parameters=None)` and
Node `queryArrowStream(sql, parameters)` or
`PreparedStatement.queryArrowStream(parameters)`. The ordinary native
binder resolves parameters against the active MVCC snapshot. Only
admitted SELECT shapes stream; statement mutations are rejected.
Tests cover independent lifetime after closing a connection,
NULL bitmap offsets, wide buffer identity, precision loss rejection,
mixed streaming output and bound values.

## Stateful streaming operators

The explicit streaming reader now supports deterministic row-local
arithmetic, CAST, Boolean expressions, regular-expression and pattern
projections, global DISTINCT, bounded ORDER BY on projected outputs,
and global or grouped COUNT, SUM, AVG, MIN and MAX, including supported
DISTINCT aggregate arguments. Named grouping columns and deterministic
aggregate arguments are lowered to a projected input scan. Group states
use the native typed aggregate accumulator and canonical interval
equality; they are charged against group count and byte limits.
COUNT(*) counts the selected row even if its carrier column is NULL.

DISTINCT and GROUP BY use bounded hash-partitioned sorted runs. Global
aggregates without grouping retain their incremental accumulator path.
ORDER BY uses a bounded heap or external sorted runs. Stateful operators
may consume all input before emitting output; this is not a fully
pipelined planner. All LIMIT/OFFSET processing is global.

Pushdown includes exact integer, text and Boolean predicates, with
SQL three-valued logic. Safe top-level conjunctions may push only their
supported parts. OR and NOT require exact supported children; native
residual evaluation always checks the complete filter.

These stateful operators are opt-in through the existing explicit
streaming interfaces (Rust, C, Python, Node). Ordinary SQL retains its
native execution path for these plans pending runtime differential
validation. The additional operator coverage and limits are listed below.

Source regression fixtures cover cross-batch grouping, aggregate
DISTINCT, AVG, empty groups, decimal values, global ordering and safe
partial predicates, plus comparison with native typed query results.

## Compound plans, joins, windows and external sorting

The explicit streaming planner composes UNION [ALL], INTERSECT [ALL]
and EXCEPT [ALL] with native lossless schema alignment, including
UNION [ALL] BY NAME, missing-column NULLs and deterministic scalar
SELECT/VALUES operands. UNION ALL concatenates branches without a
growing set state; other forms partition both bags into temporary sorted
runs and resolve exact membership and multiplicities per hash bucket.
Global ORDER BY, LIMIT and OFFSET apply
after the compound operator. A compound stream is bounded to 64 set
nodes and 64 levels; CTE-scoped and other unsupported branch shapes
remain on the general executor.

Two-relation INNER, LEFT, RIGHT, FULL OUTER, SEMI and ANTI JOINs with
admitted equality and comparison conditions stream probe blocks
against an immutable build-side snapshot. RIGHT is lowered to LEFT
while preserving projection order. FULL retains a matched bit per
build occurrence and emits unmatched build rows only after all probe
blocks are consumed; WHERE does not determine ON match membership.
Self-joins use distinct internal relation keys. Join fanout controls
the probe block size and remains subject to native resource limits.
The native probe path supports INNER/LEFT chains of up to sixteen
relations. The composed external planner additionally supports
left-associated chains of INNER, LEFT, RIGHT, FULL, SEMI and ANTI
JOIN stages with admitted equality, range, computed and Boolean ON
conditions. Each stage retains the original relation coordinates in
a private projected prefix stream; WHERE and final projection are
applied after all stages. USING/NATURAL, ASOF, positional joins,
subqueries and unsupported expressions still require other execution paths.

Two-input external JOINs select safe necessary equality keys and
partition both inputs using a shared randomized hash. Identical
supported logical domains and losslessly widened narrow integers
are eligible. Remaining ON conditions are evaluated by the native
kernel; with no safe equality key all occurrences enter one replay
bucket. NULL keys are spread only when a necessary ordinary equality
makes them incapable of matching. Large buckets use private IPC
replay tiles instead of materializing their full Cartesian fanout.
Native ON match queries, without WHERE, preserve outer and existence
membership across every tile pair. Each tile has a native row/byte
limit; total replay storage, match metadata and output batches are
also bounded. A complex non-equality join may still require
quadratic work. Safe INNER WHERE conjuncts and required columns
are pushed to external input sources.

Unordered prefix windows support ROW_NUMBER, RANK, DENSE_RANK,
PERCENT_RANK, CUME_DIST and admitted LAG. Ordered/framed windows
can additionally use external repartitioning followed by the native
complete-partition kernel. Calls with distinct PARTITION BY domains
are evaluated in successive spill-backed stages. A private source
ordinal carries prior window results across stages, and QUALIFY
is evaluated only after all window calls have completed.
Projection pushdown retains required dependencies. An individual
complete partition remains bounded by native row/work/byte limits.

Global ORDER BY over admitted projected outputs uses bounded top-K
for small limits, and switches to external sorted runs under memory
pressure. Unbounded sorts can spill instead of accumulating their
entire result in RAM. The temporary IPC sorter uses private random
directories, exclusive file creation, a nominal 8 MiB run memory
target, at most 128 runs and 1 GiB of encoded spill data. The k-way
merge retains bounded input batches and restores native integer
value variants. The reader owns its temporary files and removes
them on drop, completion or a reported iterator error. Unix private
directory/file permissions are applied; abnormal process termination
can leave temporary files for system cleanup.

These additions cover the explicit Rust reader and the existing
C, Python and Node streaming adapters without new dependencies.
DISTINCT, grouped aggregation and non-UNION-ALL bag operators use
the same temporary sorter to partition exact logical keys. A hash
only chooses a bucket; native equality distinguishes collisions.
Source ordinals preserve first occurrences and per-group accumulator
order, and the final output is sorted/sliced globally. Resource
limits apply per sorter and per resident collision bucket. DISTINCT
aggregate arguments are themselves externally deduplicated and marked
in input order, before native accumulation. Multiple argument domains
use successive spill stages, including global empty aggregates.
Temporary input and output sorters can coexist, each with its own
128-run and 1 GiB limit. JOIN buckets and complete window partitions
have additional native row/work limits.

Grouping sets, HAVING, DISTINCT ON, hidden sort keys, USING/NATURAL,
ASOF, positional joins, CTEs and subqueries remain outside the admitted
external streaming subset. Very large complete window partitions and
operator-specific work/storage limits remain. Complete DuckDB ABI
and language API compatibility is not established.

Native differential regression fixtures cover duplicate and NULL bag
multiplicities, BY NAME alignment, all six two-way join kinds,
unmatched FULL JOIN occurrences, partitioned windows and scalar
operands. New forced-spill and differential fixtures cover multiway
joins, external equijoin projection/filter requests, ordered/framed
windows, QUALIFY, grouped and set hash states, collision buckets,
exact COUNT value variants and temporary-file cleanup. Build and
execution are not yet verified.

## DuckDB C Arrow compatibility

The DuckDB v2.0.1 C symbol inventory now includes the legacy prepared
and pending streaming entry points, the streaming result flag and
chunk fetch. With the arrow feature, admitted prepared SELECTs
return independent native logical cursors and at most 2048 rows per
DuckDB chunk. Non-SELECT statements retain materialized execution;
unsupported SELECT stream shapes return an explicit error. Without
arrow, the prepared streaming calls use ordinary materialized results.

With arrow-ffi, the adapter exports the legacy query/prepared Arrow
result, parameter and result schema, Arrow array, count/error and
destroy functions; the modern options, schema conversion and data
chunk conversion entry points; and the legacy scan/array-scan and
stream destroy functions. These signatures follow the upstream
v2.0.1 header and arrow-rs 60.1.0 C descriptors.

The adapter uses RustedDuck's canonical Arrow physical mappings and
metadata, not all DuckDB client-specific Arrow options. Native
data-chunk conversion copies values and is limited to 2048 rows.
Legacy materialized Arrow result descriptors must be fresh or
previously released before reuse. Converted schemas own their
logical metadata; modern chunk import takes ownership of an array
after preliminary validation and copies its contents. Legacy scans
eagerly copy their foreign data into session-local registrations,
up to 1 million rows, 256 MiB and 65536 source batches. The foreign
stream remains caller-owned; the array-scan input descriptors
remain live and caller-owned. Destroy releases callbacks and frees
only descriptor allocations made by this adapter.

At this revision the feature-enabled source inventory covers 379
of 548 upstream ABI slots, with all Arrow/streaming-named slots
represented. This is a source inventory, not a validated binary
compatibility result. The remaining 169 slots, feature behavior,
DuckDB-specific encodings/options, native compilation, execution,
foreign-client conformance and a complete negotiated extension
table remain unverified or incomplete.

## Type scope

Native signed/unsigned integers, BOOLEAN, FLOAT/DOUBLE, DECIMAL(1–38),
UTF-8 and binary, DATE, microsecond TIME, four timestamp units, UTC
TIMESTAMPTZ, month/day/nanosecond intervals when exactly representable in
microseconds, canonical arrow.uuid, supported one-dimensional list and
fixed-size list types. Full HUGEINT/UHUGEINT domains use Decimal256(39,0)
with RustedDuck logical-type metadata. Dictionary arrays are decoded
by their keys; dictionaries are not automatically SQL ENUM declarations.
Large UTF-8/binary/list and UTF-8/binary view imports normalize to native
logical types. Unsupported types and nonrepresentable values fail explicitly.

Recursive STRUCT, MAP, LIST, fixed-size ARRAY and nonempty TUPLE use
native Arrow child arrays. Dense UNION exports reserve a separate outer
NULL arm; sparse and dense external UNION imports retain selected members
with supported schemas. Native UNIONs with 128–255 members use a
two-level dense UNION with groups of at most 127 members and
`rustedduck.wide_union.v1` metadata. This preserves the complete native
tag and outer NULL, but external consumers see nested union groups
unless they understand that metadata; it is not a flat Arrow UNION.
ENUM exports include a string dictionary and bounded metadata for the full
ordered native domain (including unused labels); unannotated dictionaries
remain ordinary scalar imports. JSON uses the canonical arrow.json UTF-8
extension. Nested scalar support follows the existing native nested codec.
Arrow child nullability constraints normalize to native nullable children;
map keys remain non-null and unique.

Import accepts exact Date64, all Arrow time units, timezone-bearing timestamps
(normalized to UTC microseconds), duration and interval units, Float16,
Decimal32/64/128/256 up to native precision 38, fixed-size binary and list
views. Run-end encoded arrays with signed 16-, 32- and 64-bit run ends
are decoded by physical index, including slices and null run values.
Overflow, non-midnight Date64 and sub-microsecond precision loss
are rejected. TIMETZ uses rustedduck.timetz UTF-8 extension storage;
BITSTRING uses rustedduck.bitstring.v1 binary storage with validated native
bit length/padding. These two extensions are RustedDuck-specific, not
standardized Arrow logical types. Original timestamp timezone labels are
not retained by the native UTC domain.

## Remaining obligations

Untyped Arrow Null imports as nullable INTEGER; its original Null
schema is not retained. Remaining gaps include other physical encodings
and logical domains, streaming for remaining complex join forms and
compound scopes, additional large-partition execution and resource
limits, and repeatable one-shot sources,
full provider pushdown coverage and complete DuckDB registration semantics,
DuckDB-specific Arrow behavior and remaining C/language-binding parity,
zero-copy support for additional physical types and native word-mask normalization,
further physical export lanes and cross-implementation conformance tests.
IPC parsing uses arrow-rs; the adapter applies native resource bounds
after decoding record batches, not as a pre-allocation sandbox.
The code is source-level implementation only until local build and tests
are executed; no CI is triggered by these changes.

Suggested local validation:
`cargo test --features arrow,arrow-ffi,arrow-ipc-lz4,arrow-ipc-zstd arrow`.
