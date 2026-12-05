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
DataFrame/Arrow conversion, relation API, cancellation, full DB-API
type objects and exact DuckDB Python API compatibility remain open.
This is a DB-API-style adapter, not yet a certified PEP 249 implementation.
The public exception classes exist, but fine-grained error classification
is incomplete. The native SQL binder and its resource limits still apply.
Python 3.14 builds and runtime behavior have not been verified.
