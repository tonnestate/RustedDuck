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
DatabaseMetaData, generated keys, callable statements, savepoints, scrollable
or updatable cursors, JDBC SQL Array/Blob objects, timeout/cancellation,
origin and precise parameter-type metadata, fine-grained SQLState mapping,
cross-platform library bundling and full JDBC/DuckDB driver parity remain
open. jdbcCompliant() deliberately returns false. JNI errors currently
surface as SQLException. Source-level native tests are included, but
native compilation and Java integration execution are not claimed.
