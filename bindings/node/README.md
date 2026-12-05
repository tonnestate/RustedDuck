# RustedDuck Node.js native adapter

Separate Rust cdylib using napi-rs 2 and Node-API 6. No additional
database runtime; the adapter invokes the native SQL/MVCC session API.
The root crate has no Node dependencies.

Build with a Rust toolchain, Node 18 or newer, and platform linker:

    cd bindings/node
    npm install
    npm run build

The napi CLI generates the platform loader, TypeScript declarations and
native .node binary. Generated artifacts are not committed. No published
npm package or verified prebuilt binary is claimed.

## Public API

    const { openDatabase } = require('./index.js')
    const db = await openDatabase(':memory:')
    const conn = db.connect()
    await conn.execute('CREATE TABLE t(id BIGINT, name VARCHAR)')
    const stmt = conn.prepare('INSERT INTO t VALUES (?, ?)')
    await conn.begin()
    await stmt.execute([
      {kind:'integer', integer:7n},
      {kind:'text', text:'native'}
    ])
    await conn.commit()
    const result = await conn.execute('SELECT id,name FROM t')
    console.log(result.columns(), result.fetchMany())
    result.close()
    stmt.close()
    await conn.close()
    db.close()

The examples are API illustrations, not observed runtime output.

Open, execute, begin, commit, rollback and connection close return
Promises. SQL work runs on the libuv worker pool. One operation per
connection may be in flight; await it before issuing another, including
transaction control. Other connections can run concurrently. A busy
connection rejects a new operation rather than reordering it.
Explicit transaction errors retain the core's aborted state until
rollback. Do not saturate the worker pool with blocking FORCE CHECKPOINT
operations waiting for commits on other connections. Cancellation and
dedicated checkpoint scheduling are not implemented.

Database.close prevents new connections but existing sessions retain
their owner. Connection.close drops any active transaction and prevents
future operations, including prepared execution. Prepared statement and
result close release their own resources. Immutable result data can
outlive the connection.

Parameter descriptors are supplied in native parameter-slot order.
Supported forms: {kind:'null'}, {kind:'boolean',boolean:true},
{kind:'integer',integer:1n}, {kind:'unsigned',integer:1n},
{kind:'double',number:1.5}, {kind:'text',text:'value'},
{kind:'decimal',text:'123.45',precision:5,scale:2}.
No JavaScript Number is implicitly converted to an integer.
Named and numbered templates are supported; parameterNames returns
slot names. Templates rebind against the active native snapshot.
Binary, temporal, nested and nonfinite numeric parameter binding remain
outside the currently admitted SQL template types.

Rows are positional arrays, not objects: duplicate column headings
are preserved. columns returns name and native logical type, including
DECIMAL precision/scale; nullability and origin are not yet exposed.
fetchMany defaults to 1024 rows and caps an individual conversion at
4096 rows. remaining, rowCount and affectedRows use BigInt. The native
result is materialized, not a streaming SQL operator. Read-only result
fetches convert values synchronously on the JS thread.

SQL integer/count values map to BigInt (full native 128-bit domain),
floating values to Number, DECIMAL to exact fixed-point strings, BLOB
to Buffer, VARCHAR to string, BOOLEAN to boolean, NULL to null.
Lists preserve null elements. DATE/TIME/TIMESTAMP/TIMESTAMPTZ/TIMETZ,
UUID and BITSTRING use logical strings. TIMESTAMP_S/MS/NS use exact
BigInt coordinates with units given by the column metadata. INTERVAL
uses months, days and microseconds (BigInt). MAP and other nested
values remain textual. No conversion narrows native integers to
JavaScript Number.

This is RustedDuck's own native Node API, not a drop-in implementation
of DuckDB's Node Neo API or legacy callback API. Full Arrow-vector/streaming coverage, automatic JS parameter inference, structured nested values,
cancellation, npm distribution and full DuckDB parity remain open.
The Rust test fixtures are source-level only; addon build and Node
runtime verification remain required.

## Arrow IPC and streaming

Register an immutable Arrow IPC file or stream Buffer with
`await conn.registerArrowIpc('input', ipcBytes)`. Eligible single-source
SELECTs use projected reads and predicate pushdown. Use
`const reader = await conn.queryArrowStream('SELECT x FROM input WHERE x > 0')`.
`reader.schemaIpc()` returns an empty IPC stream containing the result
schema. `await reader.fetchNextIpc()` yields one standalone IPC stream
per nonempty batch, or null/undefined at EOF. Decode each with an Arrow
client; do not concatenate standalone IPC streams. `reader.close()`
drops the source reader. The reader can outlive its originating connection.
`await conn.unregisterArrow('input')` removes the registration.

`QueryResult.fetchArrowIpc(count=4096)` exports the next unread materialized
rows and advances the same cursor as fetchMany. Each fetch is limited to
4096 rows and 256 MiB encoded IPC. Imports retain a bounded immutable
copy of the IPC bytes; no JavaScript callbacks execute under a native
connection mutex. The optional Arrow dependencies are confined to the
adapter feature. This does not implement DuckDB's complete Node Neo API.

## Prepared native streaming

`await conn.queryArrowStream('SELECT x FROM t WHERE x >= ?', [{kind:'integer',integer:2n}])`
and `await stmt.queryArrowStream([{kind:'integer',integer:2n}])`
use the native prepared binder on the same connection snapshot.
The latter requires a prepared SELECT. Ordinary native tables and
registered Arrow snapshots now support the same independent batch reader.
The worker regression checks bound values, IPC chunks and result lifetime.
IPC serialization copies encoded output; it is not a zero-copy
JavaScript Arrow vector ABI. Native compilation and addon execution
remain unverified.


## Structured parameters and cells

Use an explicit descriptor
{kind:"structured",typeSql:"BIGINT[2]",text:"[7,null]"} or
{kind:"structured_packet",bytes:buffer}. The Rust binder validates
the native schema and value; exact large integers and fixed-point
DECIMAL children can be supplied as JSON strings.

QueryResult.structuredCell(row,column) returns a Buffer containing
the native parameter packet (zero-based absolute indices). Rebind it
with the structured_packet descriptor. Ordinary fetchMany output
remains unchanged. The packet carries typed SQL NULL and UNION member
tags. See docs/BINDINGS.md for conventions and bounds.
