# Extension ABI status

RustedDuck has a native extension host interface, independent of the DuckDB binary ABI.

## Native v1 contract

- The exported rd_extension_get_api function negotiates the exact ABI family and minimum table size.
- Local extensions export rd_extension_init_v1 and are passed a borrowed connection handle and a process-lifetime function table. The table exposes SQL execution, typed results, prepared statements, transactions and driver catalog metadata.
- rd_native_extension_load_v1 accepts an explicit local native shared library path. It resolves that symbol using the OS loader and retains mapped code for the process lifetime. Initialization runs without holding the host handle or loader-cache mutex. A failed initialization is not automatically rolled back; the extension must manage its own transactions.
- Loading executes trusted native code with the host's privileges, including OS-level library constructors. This is not a sandbox, and no unsigned or third-party artifact is automatically loaded or downloaded.
- This native v1 function table does not expose function registration, optimizer hooks, filesystem hooks or storage providers. The separate upstream C v1 adapter now implements scalar callback registration.

The C header is include/rustedduck_extension.h. The fixture at tests/fixtures/native_extension_v1.c can be compiled as a shared library, e.g.:

    cc -shared -fPIC -Iinclude tests/fixtures/native_extension_v1.c -o /tmp/native_extension_v1.so

A host can open a database and connection with rd_open and rd_connect, invoke rd_native_extension_load_v1, then verify the extension_fixture table with rd_execute. On macOS use -dynamiclib and a .dylib suffix; on Windows compile as a DLL.

## DuckDB extension compatibility

DuckDB's 512-byte footer is inspected without executing its binary. The parser distinguishes C API v1, C API v2, version-coupled unstable C API and C++ ABI artifacts. It checks metadata layout and reports whether the signature field is nonzero. Signature presence is not signature verification.

Original DuckDB extensions are **not loadable** by this implementation. The native loader rejects DuckDB footer-bearing artifacts instead of passing an incompatible function table.

## Upstream C v1 adapter

The reference is DuckDB v2.0.1, including the 548 ordered slots in its full C v1 extension header (with deprecated API declarations). The source inventory in `src/bindings/duckdb_v1_layout.rs` tracks 354 implemented entrypoint names and 194 remaining slots. This is source-level coverage, not an ABI conformance certificate. The current native adapters cover database and connection lifecycle, queries, prepared statements, scalar results, owned values and nested logical types, physical C vectors and materialized chunks, validity masks, selection vectors, and native appenders. Individual semantics and memory ownership still require upstream conformance testing.

The floating-point C conversion helpers now truncate toward zero for HUGEINT and UHUGEINT, round half away from zero at the declared DECIMAL scale, and check finite values and representable bounds before casting. Invalid conversions return the upstream zero/default representation. BIT input and output buffers also have an independent ownership regression fixture.

The deprecated `duckdb_value_string_internal` and `duckdb_value_varchar_internal` accessors now use a bounded, result-owned cache for VARCHAR-like cells. Repeated reads return the same address until the result is destroyed; callers must not free these pointers. The deprecated length accessor follows upstream's NUL-terminated convention, while the allocating string accessor continues to expose the full byte length. The legacy column-buffer and null-mask APIs remain outstanding.

The native prepared parameter bridge now backs the upstream DATE, TIME, TIMESTAMP, TIMESTAMPTZ, INTERVAL and BLOB bind calls. Scalar result accessors expose temporal values and the original DECIMAL coefficient, precision and scale. The C boundary explicitly translates the upstream negative-infinity sentinel (-MAX) to the native sentinel (MIN); an unrepresentable finite coordinate is not reported as infinity. The same sentinel translation now applies to owned DATE/TIMESTAMP values, precision-specific timestamp values, materialized vectors in both directions, and scalar appender inputs. Civil DATE, TIME and TIMESTAMP decomposition/recomposition uses the native calendar with checked ranges and floor division before the epoch. Precision-specific timestamp finiteness entrypoints recognize the upstream sentinels. Result streaming status remains false for materialized C query results. Cross-domain conversion coverage, upstream runtime validation and complete extension function-table negotiation remain outstanding.

The vector adapter materializes data rather than providing DuckDB's internal dictionary-vector representation. The TIMETZ physical vector layout now converts between the upstream 40-bit local microsecond/24-bit reverse-biased offset representation and the native ordered coordinate, with validation on import and export. BIT physical vector layout remains unsupported. Nested vectors and appender batches use native schema validation; appender flushes enter the existing MVCC write path and distinguish DEFAULT from explicit NULL. Selection slicing copies values; it does not promise DuckDB's internal zero-copy representation. These contracts are covered by source-level regression tests, which still require a Rust build and execution.

Pending query execution owns a copied prepared template and parameter snapshot. One cooperative execution task currently materializes the entire query; streaming, incremental task scheduling and interruptible execution are not claimed. Table-description handles own snapshot-consistent column names, logical types and stored non-null default presence. Explicit `DEFAULT NULL` is not distinguished from absence by the current native catalog. Named parameter lookup and UTF-8 validation are exposed. The C parameter type and logical-type accessors infer domains before binding for direct CAST/TRY_CAST operands, positional and named-target INSERT VALUES cells, UPDATE assignments and simple single-table comparison/range/membership predicates (including DELETE). The existing native grammar and current MVCC catalog snapshot supply the evidence, without query execution. Repeated occurrences must all have a consistent domain; otherwise the parameter remains unresolved and metadata falls back to the currently bound input domain, preserving integer width and FLOAT versus DOUBLE. Failed rebinds retain prior bound metadata; clearing bindings does not erase independently inferred domains. Logical-type handles are independently owned. During connection-lock contention the nonblocking accessor uses bound metadata only. General expression, function overload, multi-relation, CTE, compound-query and implicit-cast inference remain incomplete; unresolved unbound or untyped NULL parameters report INVALID. These changes do not enable loading original DuckDB extensions.

The native prepared path admits parameter-free CREATE/ALTER/DROP and transaction control in addition to queries and data mutations. Six C entrypoints cover extracted statement lifecycle and statement-kind metadata. Extraction uses the native batch lexer and prepared template admission rules, retaining no dependency on the caller's SQL buffer. Prepared handles cloned from extraction remain valid after the extracted handle is destroyed. Full syntax and catalog binding are still deferred to execution, so extraction does not claim upstream parser diagnostic parity; parameterized DDL and CHECKPOINT preparation are not admitted. Direct, prepared and pending results report the native statement category; zero-row DML remains a changed-rows result, not a no-result command.

## Foreign scalar functions

The upstream C v1 adapter supports scalar function builders, overload sets, fixed and variadic signatures, callback registration, default/special NULL handling, extra information ownership, bind callbacks, init callbacks, worker state, expression argument descriptors and client-context identities. The native SQL binder resolves registered names and executes callbacks over materialized C chunks and output vectors; the callback is not a metadata-only stub. Registrations are process-local to the owning MVCC database and visible to all its connections. Registration is currently autocommit-only.

Current restrictions: foreign calls are admitted in SELECT only, not persistent constraints, index expressions or write statements. Overload resolution uses exact logical types, supported untyped-literal conversion, and explicitly registered implicit casts. Exact matches take precedence; remaining candidates are ranked by conversion count, registered cost and fixed arity. General DuckDB implicit-cast ranking is not implemented. Expression folding is conservative (literals and their casts), and the native scalar path has one lazily initialized worker per bound expression. A bind-data copy callback is retained in the descriptor but not invoked because native bound plans do not clone opaque data. Callback output is not memoized. Client-context handles expose identities, not the complete upstream context/catalog API. This is a trusted native-code interface; callbacks must obey the C pointer and ownership contract and must not recursively query the same locked connection.

Regression tests exercise database-local registration, lifetime after builder destruction, default NULL handling, literal folding, bind and worker state, and callback error propagation. Build and runtime conformance still require verification. Aggregate, table, replacement scan, copy and filesystem registration remain outstanding.

## Foreign cast functions and type aliases

The C adapter implements the complete twelve-entrypoint cast descriptor and execution API: source and target logical types, implicit cost, callback registration, extra-info ownership, normal/try mode, global and per-row failures, and descriptor destruction. The native typed expression binder uses registered conversions in SELECT projections and ranks registered implicit conversions during foreign scalar overload resolution. TRY_CAST retains successful rows and converts reported failures to NULL. An error without an identified row invalidates the affected callback batch. Foreign cast registration requires autocommit. The function catalog now uses an immutable Arc snapshot rather than cloning the entire registry at every statement.

Owned logical-type handles support alias assignment and retrieval. Registration admits the alias through the same MVCC CREATE TYPE machinery used by SQL, including persistence and transactional catalog validation. Aliases retain the native structural type, not DuckDB's nominal custom-type identity; logical types reconstructed from result columns do not retain alias metadata. Non-null create-type metadata is not accepted. Registered cast callbacks are process-local and currently restricted to SELECT expression binding. General implicit coercion, DML, and persistent index or constraint callbacks are not claimed. Source-level tests cover normal CAST, TRY_CAST with mixed valid and invalid rows, duplicate registration, implicit scalar conversion, and registered alias use in SQL.

The shell provides `.extension_info FILE` for metadata inspection and `.extension_abi --missing` for the outstanding C v1 slot inventory. No incomplete upstream function table is exposed to extensions.

Still required for upstream binary compatibility:

1. Exact upstream C ABI function-table layouts, calling conventions, handle types, result/chunk/vector layouts and ownership for the supported DuckDB API versions.
2. Native implementation of every advertised extension registration and execution operation. An incomplete table must not be exposed as supported.
3. Upstream metadata, platform and cryptographic signature verification; explicit installation and loading policy.
4. Integration tests with genuine upstream-built C extensions. The C++ ABI additionally requires its own compatible runtime and symbols; it is not equivalent to the stable C API.

Reference: DuckDB 2.0 C API v2 overview and extension distribution documentation.
