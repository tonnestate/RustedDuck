# Native language binding contract — ABI v1

The Rust library builds as an rlib and a platform cdylib. The public native
surface is RustedDuck's own ABI, not the duckdb.h ABI. All connections use
the same Rust SQL/MVCC implementation. No additional database engine is
loaded. This is the common layer for Python, Node.js, JDBC and ODBC.

## ABI signatures

All functions have C calling convention. The handle type is uint64_t;
zero is never valid. Byte lengths and indices are size_t, statuses int32_t,
runtime tags uint32_t. Buffers are length-delimited (no terminating NUL).

| Symbol | Arguments | Return |
|---|---|---|
| rd_abi_version | none | uint32_t |
| rd_last_error | writable bytes, capacity | size_t required bytes |
| rd_open | path bytes, length, uint64_t* out | status |
| rd_database_close | database handle | status |
| rd_connect | database handle, uint64_t* out | status |
| rd_connection_close | connection handle | status |
| rd_begin / rd_commit / rd_rollback | connection handle | status |
| rd_transaction_state | connection, uint32_t* state | status |
| rd_execute | connection, SQL bytes, length, uint64_t* result | status |
| rd_result_close | result handle | status |
| rd_result_info | result, uint32_t* kind, uint64_t* rows, uint64_t* columns, uint64_t* affected | status |
| rd_column_name | result, column, writable bytes, capacity, size_t* needed | status |
| rd_cell | result, row, column, uint32_t* kind, writable bytes, capacity, size_t* needed | status |

Status 0 succeeds; 1 engine error; 2 buffer too small; 3 invalid/closed or
wrong-kind handle; 4 index out of range; 5 invalid argument.
Retrieve the error on the same thread before the next API call.
All required output pointers must be valid, aligned, and nonoverlapping;
all supplied memory must be valid for its declared extent. Rust never
frees a caller's buffer and no Rust object pointer is returned.
For variable data, call with null buffer and zero capacity to obtain the
required length, then repeat with sufficient capacity. No partial data
is written on insufficient capacity.

An empty path or :memory: opens an independent in-memory database.
Persistent paths inherit the current Unix single-owner storage contract.
Multiple connections from a database handle share one coordinator.
Closing a connection rolls back its active transaction when the final
in-flight operation releases it. Closing the database handle does not
invalidate existing connections; the file remains owned until they close.
Result handles are immutable and can outlive connections. There is a
4096-handle process budget. A connection serializes calls; separate
connections can execute concurrently. A force checkpoint must not be
issued on a connection that would wait for its own transaction.

Transaction state: 0 idle, 1 active, 2 aborted. Explicit transactions
must be rolled back after an error. rd_execute returns the final result
of a SQL batch, using the existing SQL session's transaction semantics.
Result kind: 0 affected-row count, 1 tabular rows. Indices are zero-based.

## Cell payloads

All numeric payloads use little endian, except UUID (16 network-order
bytes). NULL is a separate tag from empty UTF-8 or binary. Floating
values use the engine's canonical binary64 representation.

| Tag | Payload |
|---|---|
| 0 | NULL, no bytes |
| 1 | signed i128 |
| 2 | unsigned u128 |
| 3 | count u128 |
| 4 | boolean byte 0 or 1 |
| 5 | IEEE binary64 |
| 6 | precision u8, scale u8, signed i128 scaled coefficient |
| 7 | date i32, days since Unix epoch |
| 8 | time i64, microseconds |
| 9 | timestamp i64, microseconds |
| 10 | timestamp i64, seconds |
| 11 | timestamp i64, milliseconds |
| 12 | timestamp i64, nanoseconds |
| 13 | timestamp with time zone i64, epoch microseconds |
| 14 | time with time zone, UTF-8 logical spelling |
| 15 | UUID, 16 big-endian bytes |
| 16 | BLOB, raw bytes |
| 17 | BITSTRING, UTF-8 logical spelling |
| 18 | MAP, UTF-8 logical spelling |
| 19 | nested value, UTF-8 logical spelling |
| 20 | BIGINT list |
| 21 | UBIGINT list |
| 22 | BOOLEAN list |
| 23 | DOUBLE list |
| 24 | DECIMAL list |
| 25 | interval: i32 months, i32 days, i64 microseconds |
| 26 | VARCHAR, raw UTF-8 |
| 27 | VARCHAR list |

List encoding: u64 count, followed by one validity byte per element
interleaved with that element's payload when valid. BIGINT and UBIGINT
elements use eight bytes, BOOLEAN one byte, DOUBLE eight bytes, DECIMAL
18 bytes as above. VARCHAR elements use u64 byte length then UTF-8 bytes.
MAP and nested values are textual, not yet structured client vectors.

## Adapter boundaries and remaining requirements

- Python: DB-API 2.0 connection/cursor, parameter binding, exception
  mapping, Python temporal/decimal/nested conversions, Arrow/Pandas.
- Node.js: N-API exports and Promise execution, BigInt/Buffer mapping,
  prepared statements and chunk iteration, npm packaging.
- JDBC: JNI bridge plus Java Driver/Connection/Statement/ResultSet
  implementation, type metadata, prepared statements and driver JAR.
- ODBC: SQLAllocHandle, connection attributes, execution, fetch,
  diagnostics, parameter/column binding, metadata and driver registration.
- DuckDB C ABI: separately version and implement the official layouts,
  signatures, result vectors and allocation/lifetime semantics. Do not
  present this native ABI as binary-compatible.

The current core ResultSet exposes runtime cells, not declared column
types. Empty and all-NULL result columns need authoritative typed metadata
from the binder, not inspection of sample rows. SQL parameter binding and
streaming vectors are also separate unfinished obligations.

No language package, JNI library, ODBC driver or DuckDB C ABI compatibility
is claimed by this commit. Rust source tests are included, but build and
execution verification are still required.


## Prepared statements (ABI v1 additive extension)

| Symbol | Arguments | Return |
|---|---|---|
| rd_prepare | connection, SQL bytes, length, uint64_t* statement | status |
| rd_statement_close | statement | status |
| rd_parameter_count | statement, size_t* count | status |
| rd_parameter_name | statement, one-based index, writable bytes, capacity, size_t* needed | status |
| rd_bind | statement, one-based index, uint32_t kind, payload bytes, length | status |
| rd_clear_bindings | statement | status |
| rd_execute_prepared | statement, uint64_t* result | status |

Supports positional ?, contiguous numbered $1..$N and case-folded named
$name (repeated names share one slot). Mixing styles is rejected.
Preparation checks lexical structure and statement kind; full parsing
and semantic binding run against each execution's snapshot.
Only query and supported INSERT/UPDATE/DELETE forms are admitted.
This is a reusable token template, not a cached physical plan.

Bind tags 0,1,2,4,5,6,26 use the scalar cell wire formats above.
Nonfinite DOUBLE and other parameter kinds are not admitted yet.
Numeric values follow native SQL literal inference and contextual
coercion; declared precision and parameter type metadata are not
guaranteed for untyped projections. NULL is distinct from an unbound
slot. Bindings persist until replaced, cleared or closed. The statement
does not keep its connection alive. Maximum 1024 parameters and a
conservative 1 MiB expanded byte budget. The native Rust entry points
are PreparedSql, ParameterValue, and SqlConnection::execute_prepared.
