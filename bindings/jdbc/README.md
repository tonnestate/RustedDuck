# RustedDuck JDBC

Java 17+ JDBC interface adapter over a Rust JNI library. SQL, storage,
transactions, parameter parsing and result typing remain in the native
RustedDuck engine; the Java code implements the required java.sql interfaces.
The separate crate adds no JNI dependencies to the core.

Build from this directory:

    cargo build --release
    mvn package

Add target/rustedduck-jdbc-0.1.0.jar to the Java classpath and put the
Rust cdylib directory (target/release) on java.library.path. The JAR
registers its driver through META-INF/services/java.sql.Driver.
No binary or JAR has been built or published by this change.

Use DriverManager.getConnection("jdbc:rustedduck::memory:") or
DriverManager.getConnection("jdbc:rustedduck:/absolute/path/db.rdb").
Each memory URL opens an independent database. Persistent URLs share a
native owner in the same Java classloader using the canonical path.
The kernel's Unix single-owner storage rules still apply. No remote
server or DuckDB runtime is loaded.

Implemented interface subset: forward-only read-only ResultSet, Statement,
PreparedStatement, positional bound values, update counts, batch execution,
ResultSetMetaData, partial ParameterMetaData, autoCommit, explicit commit/
rollback, repeatable-read isolation, and resource closure. AutoCommit starts
enabled. Setting false lazily begins a native transaction on execution.
An error in an explicit transaction may require rollback. Close releases
the native connection and rolls back uncommitted changes. Result sets are
materialized; holdability is HOLD_CURSORS_OVER_COMMIT. The driver accepts
only one result per SQL call (native final batch result). Use JDBC transaction
methods rather than SQL transaction-control strings.

Supported parameter inputs: null, Boolean, signed/unsigned integers
including BigInteger, finite Float/Double, BigDecimal and String. Prepared
bindings use the existing native parameter template rather than SQL text
interpolation. BLOB, temporal, array and structured input parameters are
not yet supported by the native binder. Result values retain exact
128-bit integers, decimal coefficients/scale, temporal precision and
binary data; common temporal outputs are java.time objects, intervals
are CalendarInterval, list outputs Object[], MAP and nested outputs are
logical text. SQL NULL is distinct from empty string/binary.

Unsupported features fail explicitly via SQLFeatureNotSupportedException.
Catalog-listing DatabaseMetaData methods, generated keys, callable statements, savepoints, scrollable
or updatable cursors, JDBC SQL Array/Blob objects, timeout/cancellation,
origin and precise parameter-type metadata, fine-grained SQLState mapping,
cross-platform library bundling and full JDBC/DuckDB driver parity remain
open. jdbcCompliant() deliberately returns false. JNI errors currently
surface as SQLException. Source-level native tests are included, but
native compilation and Java integration execution are not claimed.


## Resource limits and smoke test

Java-side prepared bindings are bounded to 1 MiB, and JDBC batches to
4096 items and 16 MiB of estimated retained parameter/SQL payload.
Binding admission happens before starting a new implicit transaction.
DatabaseMetaData exposes the implemented driver and transaction
capabilities; schema/table/column listing awaits native catalog APIs.

After building the JNI library and Maven JAR, execute the standalone
integration fixture (Maven compiles test sources but does not run this
main class automatically):

    java -Djava.library.path=target/release -cp target/classes:target/test-classes io.rustedduck.jdbc.JdbcSmoke

Optionally supply a fresh persistent database filename on Unix to test
two connections' snapshot visibility. The fixture leaves that file in
place. The fixture covers parameter binding, batch execution, empty
result metadata, NULL, exact decimals, rollback and unsupported methods.
This command has not been executed in the development session.

## Catalog discovery

DatabaseMetaData.getSchemas, getTables, getColumns, getPrimaryKeys, getCatalogs and getTableTypes now use native snapshot reports. Schema/table/column patterns support SQL metadata wildcards and backslash escaping. Primary-key names and unavailable default/size/origin fields are NULL; actual column types, precision, nullability and ordinal positions are returned. The engine has no named catalogs, so getCatalogs is empty. Foreign keys, indexes and full JDBC metadata parity remain open. No build or test run is claimed.

## Key and index discovery

Imported/exported keys, cross references and getIndexInfo use the same transaction snapshot as the other catalog reports. Immediate foreign-key rules and composite key positions are reported. Only named index definitions are listed, with unique-only filtering. Index cardinalities, pages, sort direction, expression column names and unavailable constraint names are NULL. No query or table scan is performed to manufacture statistics. Full type discovery and build/runtime verification remain open.

## Built-in type discovery

The driver exposes the standard type-info result shape for built-in scalar SQL domains, including the native DECIMAL precision ceiling of 38. Unknown lengths and unsupported or inapplicable attributes are not guessed. ODBC supports exact SQL-type filtering and returns an empty typed cursor for unsupported types. User-defined types, arbitrary nested domains, full conversion parity and runtime verification remain open.


## Structured parameters and cells

PreparedStatement.setObject(index, new RustedDuckDriver.StructuredValue(
"STRUCT(a BIGINT)", "{\"a\":7}")) binds an explicit structured value
through the shared native decoder. ResultSet.getObject(index,
RustedDuckDriver.StructuredPacket.class) returns an immutable copied
packet for a non-NULL compound cell (SQL NULL returns null and sets
wasNull). StructuredPacket can be passed back to setObject. This is
a driver extension, not implicit java.sql.Array/Struct mapping.
See docs/BINDINGS.md for the native data conventions and bounds.
