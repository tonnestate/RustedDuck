# RustedDuck Python adapter

Native CPython extension written in Rust using PyO3 0.27.2. The adapter
is a separate Cargo crate and does not add Python dependencies to the
database kernel. It directly calls the Rust SQL/MVCC session API.

Build in an activated Python virtual environment with a Rust toolchain:

    cd bindings/python
    python -m pip install "maturin>=1.9.4,<2"
    maturin develop --release

Or use `maturin build --release` to produce a wheel. No prebuilt wheel
or build verification is claimed.

Public module: rustedduck. Connect with `rustedduck.connect(":memory:")`.
For multiple sessions sharing a database, instantiate
`rustedduck.Database(":memory:")` and call its connect method repeatedly.
Persistent paths inherit the kernel's Unix single-owner storage contract.

Connection supports cursor, execute, begin, commit, rollback, close,
transaction-state properties and context-manager commit/rollback.
Cursor supports execute, executemany, fetchone, fetchmany, fetchall,
iteration, description, rowcount, arraysize, close, and size hints.
Parameters are bound via native token templates: positional sequence or
named mapping, not interpolated SQL. SQL errors propagate through the
DB-API exception hierarchy. Query execution releases the interpreter
lock while waiting on or executing the native connection.

The default mode is DuckDB-style statement autocommit. Use begin
explicitly for a multi-statement transaction. Context manager exit
commits or rolls back an existing transaction; it does not implicitly
begin or close. executemany uses the same transaction semantics and
retains the last result; affected counts are summed for mutation-only
batches. Closing a connection rolls back pending work and invalidates
its cursors.

Result conversion covers Python int (including native 128-bit values),
bool, float, str, bytes, Decimal, UUID, date, time, datetime and lists
with NULL elements. TIMESTAMP_NS is an integer nanosecond coordinate,
TIMETZ is a string, INTERVAL is a (months, days, microseconds) tuple.
MAP and other nested values are textual until structured conversion
is added. Values outside Python datetime limits raise errors instead of
being rounded. Result metadata is derived from the native typed binder,
not sampled rows; nullability and origin are unknown. Nested and MAP
type names are currently generic.

Parameter inputs currently support None, bool, int, finite float, str,
finite Decimal. Binary, temporal and nested parameters, Python
DataFrame conversion, relation API, cancellation, full DB-API
type objects and exact DuckDB Python API compatibility remain open.
This is a DB-API-style adapter, not yet a certified PEP 249 implementation.
The public exception classes exist, but fine-grained error classification
is incomplete. The native SQL binder and its resource limits still apply.
Python 3.14 builds and runtime behavior have not been verified.

## Arrow interoperability

Install a compatible PyArrow runtime for these optional Python operations.
Connection register(view_name, python_object) consumes a CPU Arrow C Stream
into a session-local read-only relation; unregister removes it. SQL SELECT,
CTAS and INSERT SELECT can use the registered source. The producer is
consumed before the native session mutex is acquired, with cumulative
limits of 256 MiB, one million rows and 65,536 batches. The compatible native
physical value buffers can be shared; other lanes are converted.

Cursor fetch_record_batch(rows_per_batch=1000000) and arrow() return a
PyArrow RecordBatchReader; fetch_arrow_table() returns a PyArrow Table.
They export unread rows from the existing typed result without executing
SQL twice. These are materialized SQL results, not lazy query execution.
The C Stream capsule transfers ownership and preserves empty schemas.

Run the opt-in Rust/PyArrow integration regression from this crate with
`cargo test pyarrow_registration_ctas_and_cursor_remaining_rows -- --ignored`.
No native build, Python runtime test, or full DuckDB compatibility is claimed.


## Native snapshot table streaming

Connection.arrow_table(table, schema="main") returns an owned PyArrow
RecordBatchReader over the native table's MVCC snapshot. It retains
immutable native blocks and converts one block at a time, including
zero-copy-compatible lanes; no complete SQL row result is created.
The reader can outlive the connection and does not see later committed
mutations. Registered sources may first require native materialization
when accessed through this table API; use query_arrow_stream for the
admitted projected IPC scans instead.

Two optional integration fixtures check the table snapshot after a
write and connection close, and the IPC stream lifetime after
unregister. Run them with a compatible PyArrow runtime and cargo test
using --ignored. Compilation and execution have not been verified.
General SQL joins, sorting and aggregation are not claimed to stream.

## Repeatable IPC scans

`conn.register_arrow_ipc("input", ipc_bytes)` accepts a standard Arrow
IPC file or stream as Python bytes (at most 256 MiB). Only the schema is
decoded when registering; scans reopen the immutable Rust-owned bytes.
`conn.query_arrow_stream("SELECT x FROM input WHERE x > 0")` returns a
PyArrow RecordBatchReader backed by the native block iterator. The
result can outlive the connection and reads incrementally, with native
residual predicates and global LIMIT/OFFSET. Unsupported streaming SQL
shapes use ordinary execute/arrow materialization instead; the explicit
streaming method reports them as unsupported. Unlike foreign producer
registration, this path retains no Python-owned input buffers.

## Prepared native streaming

`conn.query_arrow_stream("SELECT x FROM t WHERE x >= ?", [2])`
now streams supported SELECTs over ordinary native tables as well as
registered sources. Parameters use the same token-based binder as
execute (positional sequences and named mappings). The PyArrow reader
owns its snapshot, including after closing the connection. The explicit
streaming API rejects SQL shapes outside its admitted subset.

Run the additional opt-in regression with a compatible PyArrow runtime:
`cargo test pyarrow_prepared_native_stream_retains_mvcc_snapshot -- --ignored`.
Native compilation and execution remain unverified.


## Structured parameters and cells

    value = rustedduck.Structured("STRUCT(a BIGINT,items VARCHAR[])",
                                '{"a":7,"items":["x",null]}')
    con.execute("INSERT INTO t VALUES (?)", [value])
    cursor = con.execute("SELECT * FROM t")
    value = cursor.structured_cell(0, 0)
    packet = value.packet()
    con.execute("INSERT INTO t VALUES (?)", [value])

Structured validates its explicit schema and JSON; packet() exports
the native packet and Structured.from_packet(bytes) reconstructs it.
is_null() distinguishes a typed SQL NULL from a non-NULL compound
value. structured_cell uses absolute zero-based positions in a
materialized result, without advancing the cursor. Ordinary
fetch methods and Python list/dict inference are unchanged.
See docs/BINDINGS.md for MAP/UNION conventions and size limits.
