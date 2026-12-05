# RustedDuck ODBC

Native Rust ODBC 3 driver over the shared RustedDuck C ABI and SQL MVCC.
The driver is an independent cdylib; no additional database runtime,
C implementation or kernel dependency is introduced.

Build with a Rust toolchain from this directory:

    cargo build --release

On Linux with unixODBC, register the resulting shared library in
odbcinst.ini (use an actual absolute library path):

    [RustedDuck]
    Description=RustedDuck native ODBC driver
    Driver=/absolute/path/librustedduck_odbc.so

An optional user DSN in ~/.odbc.ini:

    [RustedDuckLocal]
    Driver=RustedDuck
    Database=/absolute/path/test.rdb

Connection strings: DRIVER={RustedDuck};Database=:memory:;
or DRIVER={RustedDuck};Database=/absolute/path/test.rdb;.
SQLConnect resolves Database from the DSN profile (ODBCINI,
~/.odbc.ini, ODBCSYSINI/odbc.ini). No credentials or interactive
prompting. Persistent databases inherit the native Unix single-owner
contract; canonical paths share a native database owner within this
driver instance, with independent MVCC connections.

Implemented: environment/connection/statement lifecycle; ANSI UTF-8
and UTF-16 W connect, prepare and direct execute; input parameter binding;
autocommit and connection-level transaction completion; single-row
forward-only fetch, bound columns, chunked SQLGetData, row counts,
declared result column metadata, capability discovery and diagnostic
records. Result sets are materialized by the existing engine.
The driver advertises only the exported core ODBC functions.
SQLLEN and SQLULEN use pointer width, SQLWCHAR is 16 bits.
Applications must allocate valid application buffers and keep bound
parameter/column buffers alive through execution/fetch.
Close statements before disconnect and disconnect before freeing DBC.

Input supports NULL, signed/unsigned integers, BIT, finite floating
values, UTF-8/UTF-16 text and exact DECIMAL via character buffers with
explicit precision/scale. Other types are limited by the native
prepared binder. Output supports character/wide character, BLOB to
binary buffers, integer and floating C targets; scalar text retains
full 128-bit and decimal precision. Temporal, interval, list and
nested outputs use logical text for character targets. No silent
integer narrowing. NULL requires an indicator pointer. Chunked
SQLGetData reports remaining byte length, preserves UTF-8 and UTF-16
boundaries, and reports 01004 on truncation.

Current explicit limits: 4096 driver handles; up to 4096 rows per fetch;
no data-at-execution, output parameters,
SQL_C_NUMERIC/date/time struct conversions, cancellation, scrollable
or updatable cursors, descriptor handles, SQLColumns/SQLTables/
SQLGetTypeInfo catalog APIs, complete SQLGetInfo, full ODBC 2 compatibility, Windows registration
or driver packaging.
Only one final result per direct SQL batch is exposed. SQLPrepare metadata
is available after execution, not before. SQLDescribeCol reports
unknown nullability and no guessed VARCHAR maximum. Unsupported
operations return errors or are not exported. Fine-grained engine
SQLSTATE mapping is incomplete. This is a functional source-level
ODBC subset, not certified ODBC or DuckDB driver parity.

Rust test fixtures cover connection strings, exact conversion and
handle/prepare/execute/fetch/truncation lifecycle. They have not been
compiled or executed. Driver-manager interoperability and binary
loading must still be verified; no built library is included.


The driver also exports the standard ANSI A aliases, basic ODBC 2
handle lifecycle aliases, and SQLColAttribute/SQLColAttributes
(including W variants) for declared column type names, numeric
metadata, labels and conservative origin information.
String parameter scans are bounded by the application's declared
BufferLength, including SQL_NTS. A positive buffer extent is
required for nonempty character inputs.

## Driver-manager integration fixture (Unix)

After compiling the library and registering it in unixODBC, run:

    cargo run --release --example driver_manager_smoke

The example uses the installed driver manager (libodbc) rather than
calling driver exports directly. It tests loading, prepare/bind,
typed execution, fetch, diagnostics, and handle closure. Supply an
optional connection string as the first argument. It assumes an empty
database, uses no external network, and is not executed automatically.
Development verification of this fixture is still pending.

## Catalog discovery

SQLTables, SQLColumns and SQLPrimaryKeys (ANSI/A/W) return standard-shaped typed native metadata cursors, including schema/type enumeration and empty results. Patterns use percent, underscore and backslash escaping. Named catalogs are not available. Unknown default, size and constraint-name fields are NULL. SQLGetTypeInfo, foreign-key and index metadata, metadata-ID mode and full ODBC compatibility remain open. No build or test run is claimed.

## Key and index discovery

SQLForeignKeys and SQLStatistics (ANSI/A/W) expose immediate referential constraints, composite key positions, named index definitions and unique-only filtering. Accuracy flags are accepted but no cardinality or page counts are estimated; unknown statistics remain NULL, as do expression-index column names and absent constraint names. Full SQLGetTypeInfo and driver-manager verification remain open.

## Built-in type discovery

The driver exposes the standard type-info result shape for built-in scalar SQL domains, including the native DECIMAL precision ceiling of 38. Unknown lengths and unsupported or inapplicable attributes are not guessed. ODBC supports exact SQL-type filtering and returns an empty typed cursor for unsupported types. User-defined types, arbitrary nested domains, full conversion parity and runtime verification remain open.


## Parameter arrays

SQL_ATTR_PARAMSET_SIZE (1..4096), SQL_ATTR_PARAM_BIND_TYPE (column-wise
or row-wise stride up to 16 MiB), SQL_ATTR_PARAM_BIND_OFFSET_PTR,
SQL_ATTR_PARAM_OPERATION_PTR, SQL_ATTR_PARAM_STATUS_PTR and
SQL_ATTR_PARAMS_PROCESSED_PTR are supported for SQLExecute. Application
buffers remain caller-owned; the driver checks arithmetic, not allocation
validity. All arrays must be disjoint where the driver writes status.
Only the current set is copied into Rust. Ignored sets are not read and
retain SQL_PARAM_UNUSED. Processing stops on the first failure; processed
count includes the examined positions including the failing/ignored set.
SQLGetDiagField(SQL_DIAG_ROW_NUMBER) reports the one-based failing set.
SQL_SUCCESS_WITH_INFO is returned after a partially successful array;
SQL_ERROR if no set succeeded. Subsequent sets remain unused.

SQLRowCount reports the cumulative affected count. In autocommit mode
each successful set commits independently; in manual mode all sets use
the current native transaction, which may need rollback after an error.
No automatic retry, implicit savepoint or compensation is performed.
SQLGetInfo reports SQL_PARC_NO_BATCH and SQL_PAS_BATCH. Prepared SELECT
and RETURNING arrays expose separate result cursors. Statements without
markers execute once. Direct execution with arrays, data-at-execution
and output parameters remain unsupported.

Regression fixtures cover column/row layouts, offsets, skipped/error
status, rollback, and separate result-producing arrays. Neither
compilation nor driver-manager execution is claimed.


## Bound rowsets

SQL_ATTR_ROW_ARRAY_SIZE (1..4096), SQL_ATTR_ROW_BIND_TYPE (column-wise
or row-wise stride up to 16 MiB), SQL_ATTR_ROW_BIND_OFFSET_PTR,
SQL_ATTR_ROW_STATUS_PTR and SQL_ATTR_ROWS_FETCHED_PTR support batched
forward-only SQLFetch / SQLFetchScroll(SQL_FETCH_NEXT). Fixed C types
use their native widths, variable C targets use BufferLength.
Offsets and extent arithmetic are checked; application allocations
and disjoint writable buffers remain the caller's responsibility.
The final partial block reports SQL_ROW_NOROW for unused slots and
does not overwrite those value buffers. Conversion failures mark
SQL_ROW_ERROR and other rows continue; truncation marks
SQL_ROW_SUCCESS_WITH_INFO. One diagnostic is retained, prioritizing
the first error, with a one-based row number within the block.
All-row conversion failure returns SQL_ERROR; mixed results return
SQL_SUCCESS_WITH_INFO. Fetched count includes error rows.

SQLSetPos(row, SQL_POSITION, SQL_LOCK_NO_CHANGE) selects a one-based
row of the current block for SQLGetData. For array size greater than
one, explicit positioning is required; single-row fetch retains
automatic positioning. No scrollable/updatable cursor, positioned
mutation, lock changes or SQLBulkOperations are implemented.
SQLGetData capabilities include SQL_GD_BLOCK. Native results remain
materialized; this feature batches only client-side buffer transfer.
Four regression fixtures were added; build and runtime verification
are still pending.


## Result-producing parameter arrays

SQLExecute evaluates every admitted parameter set in order, copying
only that set's input buffers. SELECT and supported RETURNING mutations
retain independent typed results, including empty cursors, accessible
via SQLMoreResults. Skipped sets have no cursor. Earlier successful
results remain available after a later failed set. Pure affected-row
arrays retain their cumulative SQLRowCount behavior. The result queue
holds at most 1024 cursors and a conservative 64 MiB retained-result
charge; shared variable-size payloads are charged per reference.
Before a new result-producing mutation commits, the native transaction
checks the remaining budget. Budget failure discards that autocommit
mutation or aborts the active manual transaction. No successful
statement is replayed. SQLCloseCursor, SQLFreeStmt(SQL_CLOSE), a new
execute/prepare, and handle closure release all queued results.
SQLMoreResults releases only the current result. SQL_MULT_RESULT_SETS
and SQL_PAS_BATCH advertise this limited multiple-result support.
Direct multi-statement SQL still exposes only its final result.

The bound applies to queued result storage, not transient execution
memory; the existing materializing SQL executor is unchanged. The
native ABI rd_execute_prepared_array returns a typed result handle or
an affected-row count and an explicit retained byte charge.
The added tests cover ordering, empty results, partial failure,
resource release and prepublication budget rejection. Build and
runtime verification remain outstanding.


## Native fixed-width C structures

DATE/TIME/TIMESTAMP, SQL_C_NUMERIC and SQL_C_GUID structures now
support matching native domains on input and output, including
parameter arrays and rowsets (6/6/16/19/16-byte fixed widths).
Exact numeric rescaling rejects overflow; numeric output uses
the source precision and scale, not application descriptor
overrides. Values beyond DECIMAL(38) remain available as text.
Fractional TIME cannot fit the whole-second C structure and is
rejected rather than silently truncated. Date infinity, unsupported
calendar years, out-of-range fields and timestamp precision loss are
rejected by these conversions. Timestamp input selects the native NS
domain when the declared scale exceeds six; target-column coercion
still uses the existing SQL rules. Offset timestamps and interval C
structures remain unsupported. Three regression fixtures cover
negative timestamp coordinates, numeric and GUID roundtrips.
Build and driver-manager verification remain outstanding.


## Structured parameters and cells

Use ordinary SQL_C_CHAR or SQL_C_WCHAR parameters in the constant-only
SQL bridge: INSERT INTO t VALUES (rd_structured_json('BIGINT[2]',?)).
Bind JSON text such as [7,null]. The shared native decoder checks
schema, dimensions and values. Alternatively bind the hexadecimal
native packet to rd_structured_literal(?).

As a RustedDuck extension, SQLGetData with SQL_C_BINARY on a non-NULL
compound column returns the native rebindable packet with the existing
chunked byte protocol; SQL NULL uses the standard NULL indicator.
BLOB output remains raw bytes. This does not advertise an additional
ODBC SQL type code or imply generic standard ODBC structured support.
See docs/BINDINGS.md for the native packet layout and limits.
