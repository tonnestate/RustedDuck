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

Current explicit limits: 4096 driver handles; one row per fetch;
no rowsets, parameter arrays, data-at-execution, output parameters,
SQL_C_NUMERIC/date/time struct conversions, cancellation, scrollable
or updatable cursors, descriptor handles, SQLColumns/SQLTables/
SQLGetTypeInfo catalog APIs, complete SQLGetInfo, full ODBC 2 compatibility, Windows registration
or driver packaging.
Only one final result per SQL batch is exposed. SQLPrepare metadata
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
