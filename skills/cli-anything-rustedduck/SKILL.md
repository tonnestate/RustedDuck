---
name: cli-anything-rustedduck
description: Use RustedDuck's native database CLI for persistent, versioned agent memory, evidence, work state and context retrieval. Use the existing SQL CLI for ordinary analytical queries.
---

# RustedDuck database interface

RustedDuck is a database, not an agent runner. It does not choose goals, execute tools, authenticate claimed reviewers or launch models. This skill describes a local trusted-client interface; it adds no Python runtime, MCP server or storage engine.

## Native entry points

Build the existing Rust binary:

```sh
cargo build --release --bin rustedduck
```

Open ordinary SQL with `rustedduck [database-file]`. Open the versioned knowledge interface on Unix with:

```sh
rustedduck --memory /path/to/knowledge-directory
```

The latter uses the existing durable version store and its WAL. Its storage is currently distinct from the SQL catalog; do not assume one atomic transaction across both.

Send one UTF-8 JSON command per line on stdin. Read one JSON response per line from stdout. EOF closes the session. Requests and responses have bounded sizes. Do not pipe multiple independent processes into the same knowledge directory; the durable store owns an exclusive lock.

## Read before writing

```json
{"op":"head","branch":"main"}
```

Use the returned commit as the expected revision. Commit identifiers are store-local decimal strings; do not reuse them across stores. Never guess a commit ID.

## Four distinct work-state slots

Each work identity has four separately versioned slots:

- `normative`: what is required.
- `observed`: what evidence reports.
- `judgment`: a worker's conclusion from normative and observed state.
- `verification`: a declared review from an actor distinct from the judgment actor.

For a new empty store only, an illustrative normative write is:

```json
{"op":"work_state_write","branch":"main","expected":"0","work":"project/task-1","slot":"normative","actor":"owner","encoding":"utf8","payload":"Explicit acceptance criteria","evidence":[]}
```

For evidence, store a source or witness object using `remember`. Use `identify` with its exact payload and encoding to obtain the digest. Supply the actual revision as an evidence array entry:

```json
{"key":{"kind":"source","name":"test-result"},"digest":"<actual 64-hex digest>"}
```

The placeholder above is not a valid digest. A source must already exist at the expected snapshot. Observed and verification writes require at least one evidence revision. Judgment requires current normative and observed slots; verification additionally requires a current judgment and a different declared actor. This does not authenticate that actor or certify independence or truth.

Changing a premise or evidence revision invalidates dependent review state through the existing provenance graph. Historical snapshots remain readable. Preserve stale state for audit; never report it as verified.

## Metadata-first recall

```json
{"op":"work_state_read","at":"1","work":"project/task-1"}
```

The example commit is illustrative. Obtain the actual commit from `head` or a successful write. The default response contains slot, actor, exact revision, review state and byte count. Add `"include_payload":true` only if the values are necessary.

Treat `current` as dependency freshness, not mathematical proof or independent validation. `untracked` is not verified. Do not act on `needs_review`, `declared_refuted` or missing required entries.

Use returned state keys as explicit roots of the existing `plan_context` operation; choose a current-only policy for execution context and keep diagnostic access separate. Use the existing content-addressed transfer and context limits instead of resending full histories.

## Capacity-aware context (CogC principles)

Use `plan_cognitive_context` when the receiver has a limited working context. The caller supplies the target profile, exact revision pins, criticality C0–C5, relevance as an unsigned decimal string, and an expanded payload byte budget. Use revisions returned by `work_state_read` or `verify` at the selected commit. For example, copy the actual normative revision into the following request structure:

```json
{"op":"plan_cognitive_context","at":"1","profile":"small-worker","candidates":[{"revision":{"key":{"kind":"state","name":"<actual key>"},"digest":"<actual digest>"},"criticality":"C0","relevance":"0"}],"budget":{"expanded_payload_bytes":"8192"}}
```

All identifiers and capacities here are illustrative. C0 and C1 are mandatory, byte-exact roots; their full provenance must fit or the request fails. C2–C4 are considered in criticality/relevance order. C5 is omitted unless required by the closure of another selected root. Classifications are explicit caller policy, not an authority boundary. Include all relevant protected constraints and acceptance criteria; the database cannot infer missing requirements.

The receipt lists each supplied source revision and whether it is a root, dependency, deferred, or noise. Recover a folded source through `expand` with the same commit, key and digest. A changed revision is rejected, never silently replaced. The expanded budget counts payload bytes even when content is cached or shared by aliases; separate logical, transfer and metadata limits remain available. No tokenizer, model-quality guarantee or semantic summarization is provided. Profile calibration and overall prompt/token overhead belong to the caller.

## Persistent computation

Use `materialize_graph` with the current branch head and a single-output `ReasonGraph` to persist a deterministic computation under a content-addressed recipe key. Example for an empty store:

```json
{"op":"materialize_graph","branch":"main","expected":"0","graph":{"nodes":[{"type":"integer","value":"6"},{"type":"integer","value":"7"},{"type":"apply","operation":"integer_multiply","operands":["0","1"]}],"outputs":["2"]}}
```

The same graph with the same pinned input revisions produces the same artifact identity. The write returns metadata only. Existing materializations are compared against an evaluated result (using the bounded execution cache where possible) and do not create another commit.

Use `lookup_materialized_graph` with the graph and selected commit for a fast read without arithmetic execution. Optional `include_payload: true` returns the stored bytes. The lookup checks exact recipe equality, dependency pins, provenance and freshness. Its assurance is explicitly `freshness_only`: a raw writer or untrusted import can forge a consistent-looking artifact. Use `materialize_graph` for arithmetic comparison or the existing `verify_graph` operation for independent cold replay before relying on untrusted results. Rebind the input revisions after changes; never silently use stale artifacts. Historical artifacts remain retrievable at their original snapshots.

## Demand-driven graph refresh

Use `plan_demanded_graphs` before updating a named stored computation. Supply the immutable baseline commit, current commit, requested output keys and the explicit write allowlist. Example structure:

```json
{"op":"plan_demanded_graphs","at":"3","baseline":"2","requested":[{"kind":"state","name":"report"}],"allowed":[{"kind":"state","name":"report"},{"kind":"state","name":"subtotal"}]}
```

All example IDs and names are illustrative. The baseline must be an ancestor of the selected commit. The returned `dependency_graphs` includes only the requested outputs and reachable allowed graph ancestors, including explicitly consumed graph recipe objects. Preview is read-only and does not execute arithmetic. It is not a proof of freshness or authorization.

After checking the closure, use `refresh_demanded_graphs` with the branch and exact current head:

```json
{"op":"refresh_demanded_graphs","branch":"main","expected":"3","baseline":"2","requested":[{"kind":"state","name":"report"}],"allowed":[{"kind":"state","name":"report"},{"kind":"state","name":"subtotal"}]}
```

Only impacted members of the demand closure are recomputed. The existing refresh engine independently replays the baseline for selected changes, validates provenance, orders dependencies and updates atomically. Non-requested graphs stay unchanged, even if stale. Unsupported intermediaries and blocked prerequisites are not silently re-pinned. Changed recipes, refutations and stale head errors require explicit reconciliation. Recheck the returned commit before consuming the current results; freshness is not truth.

Content-addressed `mvc:materialized:v1:` artifacts are excluded from in-place graph refresh. Rebind the input revisions and materialize a new key instead. This preserves historical identity. No model invocation, background scheduler, tool execution or automatic mutation on reads is introduced.

## Associative memory

Use `associate_knowledge` to persist an explicitly declared, directed and labeled relationship between two exact knowledge revisions. Obtain the actual source and target revision objects through existing read operations. The request accepts `branch`, `expected`, `source`, `target` and `label`. Each endpoint is a revision object with `key` and `digest`. Use the current branch head; repeated identical writes do not create a new commit.

Retrieve related objects without loading their payloads:

```json
{"op":"recall_associations","at":"2","seed":{"kind":"fact","name":"example"},"direction":"both","depth":"3","limit":"20"}
```

The example commit and key are illustrative. Direction is `outgoing`, `incoming` or `both`; optional `label` selects an exact relationship type. Results include exact revisions, distance, predecessor keys and the relation revision needed to reconstruct the retrieval path. The limit counts returned neighbors, excluding the seed. Work and depth are bounded. Use the existing context planner to load only necessary payloads and their provenance.

The relationship itself is an ordinary versioned database object. Changed or refuted endpoint revisions make its old declaration inactive. Historical snapshots remain queryable. Declare a new relationship against current revisions rather than silently retargeting the old one. Association labels are caller-defined; even a label such as "supports" does not establish logical implication. Retrieval is deterministic graph traversal, not embedding similarity or autonomous inference.

## Search-to-context compilation

Use `search_knowledge` for metadata-first lexical retrieval. Optional graph expansion uses declared association paths from a supplied seed or the best lexical hit. Use `compile_search_context` to combine the same retrieval with exact cognitive planning in one read-only operation:

```json
{"op":"compile_search_context","at":"1","text":"project evidence","matching":"any","limit":"20","profile":"small-worker","candidates":[],"budget":{"expanded_payload_bytes":"8192"}}
```

The example commit and budget are illustrative. Supply explicit critical candidates with exact revision pins, criticality and relevance using the same structure as `plan_cognitive_context`. An explicit classification always overrides search defaults, even when the object is absent from the lexical results. C0/C1 are mandatory or compilation fails. Ordinary lexical hits default to C2, graph-only hits to C3; these are prioritization rules, not assertions of truth. Optional `known` contains cached content digests.

The response contains the selected context manifest, payloads, candidate dispositions, and a nested retrieval receipt with original ranked results and graph path handles. Folded results remain recoverable through their exact revision and snapshot. Retrieval paths are source references, not a guarantee that every relation payload was selected into working context. Search path allocation and receipt sizes are bounded independently of payload transfer. The operation never modifies the database.

## Native SQL over knowledge snapshots

Use `knowledge_sql` for joins, filters, aggregation and other supported native SELECT expressions over an exact historical commit. The same RustedDuck SQL executor, dictionary and columnar blocks process the projected rows.

```json
{"op":"knowledge_sql","at":"1","sql":"SELECT review_state, COUNT(*) AS n FROM knowledge_objects GROUP BY review_state"}
```

The example commit is illustrative. Available relations:

- `knowledge_snapshot`: commit_id, snapshot_digest, includes_payload, object_count, declaration_count, dependency_count, association_count.
- `knowledge_objects`: object_kind, object_name, digest, review_state, payload_bytes, payload.
- `knowledge_declarations`: target_kind, target_name, target_digest, declaration_type, target_state, target_pin_matches, premise_count.
- `knowledge_dependencies`: target_kind, target_name, target_digest, source_kind, source_name, source_digest, declaration_type, target_pin_matches, source_pin_matches, source_state.
- `knowledge_associations`: relation_name, relation_digest, source_kind, source_name, source_digest, target_kind, target_name, target_digest, label, active.

Join using both object kind and name, and compare the digest when matching exact historical revisions. Stale declarations and associations are retained in the diagnostic relations. They are not current facts. The payload column is NULL unless `include_payload` is explicitly true; inclusion is bounded and may fail instead of truncating. Optional budget fields `projection_rows`, `projection_bytes`, `payload_bytes`, `result_rows` accept decimal strings and tighten the server limits.

The JSON response includes columns, rows, commit, snapshot digest and projection statistics. Scalars use NULL, boolean and string values, with tagged decimal-string integers, unsigned counts, decimals, floating values and hex binary values. Temporal, UUID, interval, binary, nested, map and list values also have typed JSON encodings; nested values retain canonical schema/value bytes and list elements preserve NULLs. The embedded Rust view returns the native ResultSet. SELECT only; DDL, DML and transaction statements are rejected.

The projected catalog is detached, bounded and read-only with respect to the knowledge store. The embedded Rust API can reuse one view for multiple queries; the JSON operation constructs one projection per call. This is not a shared durable SQL/write transaction or live federated join with another database file.

## Atomic paired SQL and knowledge transactions (embedded Rust)

The Unix-only `UnifiedDatabase` API coordinates SQL mutations and memory JSON operations in one dedicated, exclusively owned directory. It uses the native SQL snapshot codec and native version-store archive codec; it does not embed another database engine.

Open an empty directory or reopen an existing unified directory with `UnifiedDatabase::open`. Read the current `UnifiedRevision` (sequence and generation identity), then supply it to `execute` with an ordered slice of `UnifiedCommand::Sql` and `UnifiedCommand::Knowledge` commands. SQL members accept native DDL/DML, without nested transaction control or RETURNING. Knowledge members use the existing strict JSON API, including its branch-head preconditions. Replies are not exposed until publication succeeds.

The authoritative HEAD selects a single immutable pair of checksummed SQL and knowledge checkpoint files. Failed members discard staging. A stale generation fails before execution. On uncertain publication, stop using that handle and reopen to determine the active generation; do not retry blindly. Missing or corrupt active files fail closed. `read_pair` returns detached native stores at the same generation; `query_sql` provides SELECT-only reads. A detached pair cannot publish changes.

Both domains can use bounded immutable delta chains. SQL DDL/DML accepted by the native WAL mutation decoder uses ordered journal bodies; CTAS, INSERT SELECT and over-budget batches fall back to a complete native checkpoint without re-running their source queries. SQL segments default to 32 segments, 1 MiB per segment and 16 MiB total. Before publication the staged SQL snapshot and reconstructed SQL snapshot must have identical bounded streaming snapshot digests. Knowledge changes reuse the existing MVC WAL physical delta codec: an immutable base archive and ordered, checksummed delta files are hard-linked into the next generation, with a new manifest and delta segment. HEAD selects the whole generation atomically. Legacy full-archive generations remain readable. By default, chains are limited to 32 segments, 8 MiB per segment and 32 MiB total delta bytes; reaching a write limit triggers a verified full native archive checkpoint. Recovery validates and replays the chain before publication. Do not lower recovery limits below the active generation's requirements. Unchanged domains reuse their verified immutable files through hard links; only touched domains are decoded during execution. The knowledge byte counters include manifests and segments, not only the base archive. `UnifiedReceipt.writes` reports logical bytes written and reused separately for SQL and knowledge. `read_sql` and `read_knowledge` load only the requested domain; `read_pair` validates both. `storage_stats(max_entries)` counts logical bytes once per device/inode and distinguishes active, shared and obsolete-only files. These counters do not measure physical disk allocation or write amplification. `prune_obsolete` first verifies the active pair and removes only complete obsolete generation directories; shared files remain reachable through active hard links. Incomplete or unfamiliar files are preserved. This is paired immutable SQL journal and physical knowledge delta persistence, not a single append-only shared WAL or a migration of independent existing SQL/MVC stores. The directory must be private and trusted, and its filesystem must support hard links. Never modify internal checkpoint files or open them using the independent SQL or memory CLI modes.

## Unified SQL and knowledge CLI (Unix)

Run `rustedduck --unified <existing-private-directory>` to open a unified store. The process reads one complete UTF-8 JSON request per line and emits one JSON response per line. Existing `--memory` and SQL-file modes remain independent.

```json
{"op":"head"}
```

Use the returned `revision` object (sequence and generation) unchanged as the `expected` field of a mixed transaction. The following is an illustrative request; replace the generation with the actual token from head:

```json
{"op":"execute","expected":{"sequence":"0","generation":"00000000000000000000000000000000"},"commands":[{"sql":"CREATE TABLE evidence (id BIGINT)"},{"knowledge":{"op":"head","branch":"main"}},{"sql":"INSERT INTO evidence VALUES (7)"}]}
```

Each member contains exactly one SQL mutation, one native memory command object, one explicit SQL observation capture, or one explicit SQL observation refresh. The latter uses the existing memory JSON schema (including branch-head preconditions for knowledge mutations). All members succeed or no new generation is published. Knowledge read commands see earlier knowledge changes in the same batch. Read-only knowledge batches and skipped conditional SQL DDL do not advance the generation. SQL SELECT is available separately:

```json
{"op":"query_sql","sql":"SELECT id FROM evidence"}
{"op":"storage_stats","max_entries":"1024"}
```

To reclaim obsolete complete generations, use `{"op":"prune","expected":<current revision object>}`. The generation remains unchanged. Write replies include the resulting revision, ordered member replies, and separate SQL/knowledge written and reused byte counters. Large integer values and byte counters are decimal strings, not JSON numbers. SQL result values preserve native type tags, exact binary bytes, and per-element NULLs.

Unknown or duplicate fields, ambiguous members, stale revisions and output-limit violations are rejected. An oversized line terminates the process so its unread tail cannot be interpreted as another command. Storage failures requiring recovery terminate the session; reopen and read head before deciding whether to retry. Do not retry an uncertain publication automatically. The CLI is for trusted local callers, not an authenticated network protocol or agent harness.

## Bidirectional SQL/knowledge bridge

Within a unified execute batch, `capture_sql` evaluates one SELECT against the staged relational catalog, including preceding SQL mutations in that batch. The caller supplies the target knowledge branch and its exact expected commit. Example member:

```json
{"capture_sql":{"sql":"SELECT id FROM evidence ORDER BY id","branch":"main","expected":"0"}}
```

The example commit is illustrative. A capture creates a content-addressed Source object under `sql-observation:<digest>`. Its bounded UTF-8 JSON record contains the exact SQL text, canonical SQL snapshot digest, column names and ordered typed result rows. Repeating an identical capture is idempotent on the same branch. The reply returns the exact source revision; callers may use that revision as a premise in explicit knowledge derivations. Capture and other batch mutations publish together or not at all. The source is historical evidence of a captured result, not a proof of SQL semantics, an automatically maintained live fact, or a retained copy of the complete SQL snapshot. Later relational mutations do not invalidate historical captures; the cross-domain freshness overlay requests review when the recorded SQL snapshot differs. Use ORDER BY where deterministic row order matters.

`query_federated_sql` attaches the native knowledge projection tables and the SQL freshness overlay to a detached copy of the active relational catalog, at an explicit knowledge commit:

```json
{"op":"query_federated_sql","at":"1","sql":"SELECT object_kind, COUNT(*) AS n FROM knowledge_objects GROUP BY object_kind"}
```

Ordinary relational tables can participate in the same supported SELECT and JOIN expressions. Existing table-name collisions fail without replacement. Payloads are absent unless explicitly requested with `include_payload:true`. The response identifies the paired generation and selected knowledge commit, and reports projection row/byte counts. This operation is read-only and never persists the projected tables. Projection sizes and capture bytes remain bounded by existing server limits.

## Cross-domain SQL freshness and explicit recheck

The unified store distinguishes historical SQL evidence from the freshness of its underlying relational snapshot. Use:

```json
{"op":"audit_sql_freshness","at":"1","max_entries":"1024"}
```

The report binds the current paired generation, the requested knowledge commit, the canonical SQL snapshot digest, and each content-addressed observation revision. A differing certified dependency scope marks the source and its declared downstream dependency closure for SQL review. For legacy or unscoped observations, this remains a whole-snapshot comparison. This does not change the underlying knowledge audit state, declare refutation, or prove that a particular result differs. Unknown or malformed observation records fail closed. No recorded query executes during the audit.

Federated SELECTs automatically include a sixth detached table, `knowledge_sql_freshness`, with columns `object_kind`, `object_name`, `review_state`, `needs_sql_review`, `snapshot_matches`, `captured_snapshot`, `dependencies_match`, `table_scoped`, and `column_scoped`. It includes observation sources and affected downstream objects; NULL snapshot fields indicate downstream objects. Join by kind and name to the ordinary knowledge relations. Its logical rows and cell bytes count against the same projection budget. It is not persisted and never changes historical facts or declared dependencies.

For a specific captured source, invoke `recheck_sql_observation` with `at`, the exact `source` revision object returned by capture/audit, and an explicit `sql` string identical to the captured query. This compares the exact ordered typed-result encoding against a new execution on the current SQL snapshot. A matching result does not clear unrelated stale sources, rewrite the capture, or prove future equivalence. Volatile expressions and unordered rows can legitimately produce different results; no stored SQL is automatically dispatched.

New v2 observations use automatically extracted table dependency pins for a deliberately narrow native AST subset: simple base-table projections and aggregates, simple filters, and supported inner joins, with explicit ORDER BY or a single aggregate row. CTEs, set operations, derived tables, subqueries, table functions, computed expressions, and other unrecognized forms retain the v1 whole-snapshot fallback. Each scoped table fingerprint covers its native schema, dictionaries, constraints and encoded data, plus global named-type definitions. The audit re-derives the referenced table names, checks their exact pins, and hashes each distinct table at most once under a shared encoded-byte budget. Missing or unsupported scope dependencies are not treated as fresh. `snapshot_matches` still means equality of the entire SQL snapshot; `dependencies_match` is the effective freshness check. JSON reports include `table_scoped`, `table_count`, `checked_tables` and `hashed_table_bytes`. Unrelated table changes no longer request review for matching scoped observations. Changes within a table can still request review even when the query output is unchanged. Fingerprints certify matching encoded state, not deterministic SQL results, semantic equivalence, or authentication of external evidence. Legacy observations remain readable and exact-result rechecks preserve the original record encoding. Refresh captures a new scope when eligible.

New v3 observations narrow the dependency scope to the union of projected, aggregate, predicate and ordering columns for eligible single-table BIGINT SELECTs. The table must have no declared keys, checks or foreign keys; ambiguous names, wildcard projections, alias/positional ordering, unsupported grouping forms, joins and unsupported expressions use the preceding table or whole-snapshot scope. Grouping coordinates are included in eligible column scopes. Positional and ALL ordering observe already projected coordinates. The digest includes the full schema, named-type definitions, defaults, NOT NULL flags, row count, block boundaries, selected native column values and validity bits. Unreferenced value changes alone do not invalidate this scope if those structural and selected-column bytes remain unchanged. Identical column sets on the same table share one digest during an audit. JSON adds `column_scoped`, `column_count` and `checked_column_scopes`; the federated freshness relation adds `column_scoped`. `table_scoped` remains true for both table and column scopes. `hashed_table_bytes` includes all computed table and column-scope fingerprints. Old v1/v2 records retain their original semantics. This is a conservative structural fingerprint, not a proof of SQL-result equivalence. Explicit selective refresh is supported as described below; no automatic execution, historical SQL reconstruction, or authentication of arbitrary externally imported evidence is implied.

### Block-scoped SQL evidence

Eligible column-scoped captures now use V4. The record pins a schema/row-shape digest and an ordered sequence of up to 4096 native block digests. The aggregate SHA-256 root is validated during decoding; earlier V1–V3 formats retain their exact encodings and freshness semantics. The schema digest includes named types, full table schema, defaults, NOT NULL flags, selected lanes, total rows and block count. A change to block layout can therefore require review even when the query would return identical values.

During one immutable SQL audit, overlapping column scopes reuse the same per-column, per-block fingerprints. The cache holds digests, not decompressed columns or query results. Lane and composed-scope caches have separate 32 MiB logical accounting limits, with a shared fingerprint-work byte budget for table, column and block scopes. These are not measurements of process RSS. A session-local warm lane memo survives successful generation changes. Knowledge-only commits retain all pins. For ordinary single-table INSERT, UPDATE, DELETE and CREATE TABLE without foreign-key involvement, a bounded pre-mutation view certifies unchanged same-position disk pages (identical immutable file reference and page metadata) or resident column encodings (shared immutable storage, exact scalar parameters and matching validity representation). Only certified pins survive; replaced, moved, newly appended or otherwise uncertified lanes become sparse holes and are rehashed lazily on the next audit. Unavailable pre-mutation views evict the affected table; unfamiliar mutations, type changes, ALTER, query-derived mutations and foreign-key catalogs clear the memo. Sparse pins are staged privately alongside the SQL batch and become visible only after verified HEAD publication. Failed or rolled-back batches do not advance cache provenance. Each audit still loads and verifies its authoritative pair and recomputes schema and scope roots. The warm memo contains only lanes requested by the last successful audit and shares immutable digest vectors. Its optional `lane.memo` sidecar is bounded to 32 MiB of payload, with a versioned checksum envelope bound to the authoritative SQL manifest digest and length. It is restored only after the actual paired state has been verified. The sparse memo codec retains explicit missing-pin tags and accepts legacy dense memo files. Successful SQL commits rebind the surviving pins after HEAD publication; a crash before rebinding leaves a mismatched memo that is discarded. Knowledge-only commits need no sidecar rewrite. Missing, malformed, oversized, stale or unreadable memo files fall back to a cold audit. Cache I/O failures never roll back or invalidate committed database data. The sidecar is advisory under the trusted-private-directory model; its checksum detects corruption, not an attacker able to recompute checksums. Native block-result execution is described below; arbitrary row-level incremental execution is not implied.

The JSON freshness report adds `block_scoped`, `schema_matches` and `changed_blocks` (zero-based native block positions as decimal strings; null means the scope could not be evaluated). `hashed_lane_blocks` and `reused_lane_blocks` count the native lane hashes and their reuse across distinct scopes within the audit; `warm_lane_blocks` counts reused lane pins from a previous successful audit, including restored pins and individually certified unchanged blocks in a mutated table; `lane_memo_persisted` indicates successful best-effort persistence or restoration of the current nonempty memo. The sidecar is not included in generation-data byte accounting. The federated freshness relation adds `block_scoped`, `schema_matches` and `changed_block_count`. An empty changed-block list does not clear a schema mismatch. Unsupported or oversized block sequences fall back to V3 when capturing; an existing V4 scope that cannot be evaluated requests review instead of silently narrowing its dependencies. Budget errors fail closed. No recorded SQL is automatically executed.

### Incremental native SQL results

The unified SQL executor, observation capture, explicit refresh and recheck share a bounded persistent memo of native block results. Supported deterministic single-table BIGINT SELECTs use V4 scope pins. The native SQL engine evaluates each missing or changed block; unchanged blocks reuse their previously computed rows or exact partial aggregates. The memo binds exact SQL text, ordered schema names and the position-bound block fingerprint. Appends can preserve unchanged prefix partials. It stores at most eight queries within a 16 MiB logical cache budget, independently of the lane fingerprint memo.

Supported reductions include COUNT(*), COUNT(column), SUM, MIN, MAX and AVG, with native filters and NULL semantics. AVG combines exact integer sums and valid counts before invoking the existing scaled-mean conversion; it never averages partial averages. Grouped reductions require every grouping coordinate to be projected and included in the global ordering. Simple ordered column projections require all output coordinates to be covered by the sort keys, so tied keys cannot reorder distinct observed rows. Global ORDER BY, LIMIT and OFFSET apply after combining partials. The native full SELECT is the fallback for unsupported expressions, joins outside the supported block-pair subset, DISTINCT, windows, grouping extensions, ambiguous ordering, unavailable fingerprints, insufficient budgets or partial-evaluation errors. The optimization does not change ordinary SQL syntax.

The Rust method `query_incremental_sql` returns the result and counters; `query_sql` automatically uses the same path. Unified JSON query, capture, refresh and recheck replies report `incremental`, `executed_blocks` and `reused_blocks`. These count successful partial-result execution/reuse, not rows read, total I/O or wall-clock savings. The actual generation files still undergo their existing integrity checks; full snapshot hashing and global merge/sort can remain necessary. Partial results in mixed batches are staged privately and adopted only on successful completion/publication. Failed transactions cannot replace the session memo. The persistent lane memo remains separate. Native partial results can survive process restart through the optional `result.memo` file. It has a versioned SHA-256 envelope bound to the active SQL manifest digest, length, and all five SQL execution limits. Recovery loads it only after authoritative SQL and knowledge validation. Each reuse still checks the exact query, native output headings, ordered schema and current position-bound block fingerprint. Old partials may survive a successful SQL mutation but are not accepted for a changed block. Cache publication is best-effort, after successful evaluation or authoritative HEAD publication; stale, malformed, missing, oversized or unreadable files fall back to cold evaluation. Cache failure cannot invalidate a committed transaction. The 16 MiB budget bounds logical cache accounting and encoded payload, not process RSS or total I/O. The version epoch must be bumped for incompatible executor or fingerprint changes. As with the lane memo, this assumes a trusted private directory, not authenticated protection against a malicious writer.

Read-only SQL/recheck/storage replies expose `result_memo_persisted` (whether a nonempty memo was successfully stored or restored for the current SQL binding). An unchanged fully reused memo need not be rewritten. Use `{"op":"clear_result_memo","expected":<current revision object>}` to remove the derived file and in-memory result cache without changing the paired revision. Cache files can retain historical derived values, including values subsequently deleted from SQL tables; clear the result memo when that retention is unwanted. This is not a secure-erasure guarantee and does not remove historical knowledge captures, native generations, backups or the lane memo. Sidecars are not included in generation-data byte accounting. No universal incremental algorithm for arbitrary SQL is claimed.

### Incremental inner JOIN results

Eligible two-table BIGINT INNER equijoins use exact native block-pair evaluation. All selected, filtered, grouped and equality-key columns are pinned, and each matching row pair belongs to exactly one physical block pair. The native SQL engine evaluates missing pairs; the shared reducer combines COUNT, SUM, MIN, MAX, exact weighted AVG, eligible GROUP BY and fully ordered projections. Composite equality keys, duplicates and NULL semantics are evaluated by the existing native executor. The original query is bound on empty inputs before reuse. Grouping and projection ordering require sufficient projected sort coordinates to avoid ambiguous ties. Global LIMIT/OFFSET apply after reduction.

Each ordered pair pin combines the current position-bound fingerprints of both sides. Cache lookup is by pin, independent of flattened pair indexing, so appending a block on one side can preserve old pairs. The memo also binds both ordered schemas and selected lane identities. It uses the existing 8-query/16 MiB partial budget, at most 256 block pairs, a 32 MiB fingerprint-work budget and at most four million repeated input row visits as a conservative scan proxy. Non-count plans require the full Cartesian row-count upper bound to fit the native factor budget; each pair returns no more than one native block of partial rows. These bounds may decline valid queries. Joins outside the inner block-pair and non-inner key-partition subsets (including self, comparison, computed and unsupported multiway joins), other data types, constraints, ambiguous ordering or budget failures use native full evaluation. No wall-clock speedup is asserted; join fingerprints are still calculated during each eligible execution, and global result reduction remains necessary.

The `join_pairs` flag distinguishes block-pair counts from single-table block counts in `executed_blocks` and `reused_blocks`. Query, capture, refresh and recheck use the same path. Historical observation records still use their existing table or whole-snapshot dependency scope; this optimization does not change observation freshness semantics. Pair results persist using the existing advisory memo; the envelope epoch is now `RDRES002`, and prior `RDRES001` result sidecars are deliberately cold-rebuilt. Atomic publication and rollback semantics are unchanged.

### Incremental outer and existence JOINs

Eligible two-table BIGINT LEFT, RIGHT, FULL, SEMI and ANTI equijoins use sixteen fixed equality-key partitions instead of independent physical block pairs. Both input rows of any possible ordinary equality match have identical ordered key coordinates and therefore enter the same partition. Composite keys use the same coordinate order on both sides. Hash collisions merely place additional keys in one partition; they cannot create a join match. Native evaluation determines equality, duplicate multiplicity, NULL extension and existence over the complete partition. This preserves first/last-match transitions, including empty inputs. NULL-bearing keys remain subject to the native ordinary-equality semantics.

The partition fingerprints bind side, partition ID, selected lane positions, ordered tagged BIGINT/NULL values and cardinality. The exact SQL text and both ordered schemas bind the cached result. Every execution scans and repartitions the inputs; only missing or changed partition results invoke the native JOIN executor. Reusing an unchanged partition does not prove that the entire table was unchanged. Aggregates and ordered projections use the same global reducer, with exact AVG sums/counts rather than averages of local averages. Outer JOINs with WHERE and AVG together conservatively use the full native path until finalizer equivalence is certified.

The partition path additionally bounds logical input materialization to 16 MiB, fingerprint work to 32 MiB, and total input rows to four million; the tighter applicable limit governs. Non-inner queries require a conservative global output/work upper bound within the native factor budget (left cardinality for existence joins; Cartesian cardinality plus both input cardinalities for outer joins). All existing partial-result cache and per-partition row limits apply. Queries outside this subset, including self joins, non-equality/computed joins, unsupported types, constraints and ambiguous ordering, fall back to native SQL. The existing `RDRES002` sidecar encoding is unchanged; partition results have a distinct plan namespace. This preserves compatible existing single-table and inner-join memo entries.

The `join_partitions` flag identifies complete key-partition counts in `executed_blocks` and `reused_blocks`; `join_pairs` is false for this path. Query, capture, refresh and recheck share this optimization and the existing transactional/persistent result memo. Historical outer/existence observations retain their conservative whole-snapshot dependency scope. No claim of sublinear total I/O or general SQL incremental execution is made.

### Incremental multiway contractions

The same native partial planner admits bounded INNER equijoins over three to eight distinct BIGINT tables. All join, filter, grouping and projected coordinates are bound; the original query is validated with the native SQL binder. The equality graph is closed transitively, and a shared key class is certified only when it contains a coordinate from every input. Multiple such classes form a composite partition key. Sixteen complete key partitions then preserve every possible joined tuple, including cycles and additional equality constraints. Each changed partition invokes the existing native multiway factor/hypergraph contraction; unchanged results are reused. The native kernel still evaluates actual equality and NULL semantics.

When no universal equality coordinate is available, or complete partition materialization exceeds its budget, a bounded Cartesian product of physical block IDs is used instead. Each tuple of input rows belongs to exactly one block tuple. Domain-separated fingerprints bind the ordered input pins and arity; exact SQL text, both/all ordered schemas, and selected lane identities bind the cached plan. At most 256 block tuples are admitted, with the existing fingerprint and repeated-scan budgets. Empty inner inputs contribute no tuples. Partial aggregation and deterministic projection ordering use the existing global reducer, and unsupported native aggregate forms, ambiguous ordering, constraints, self joins, and multiway non-inner joins fall back to full native evaluation.

Multiway admission also bounds the sum of input rows by the native factor budget and checks the product of nonempty cardinalities (including intermediate subsets) against the applicable checked count or factor limit. All existing persistent memo bounds remain in force. Complete key partitions rescan the inputs; general block tuples may repeat scans, and all current fingerprints must still be established. This is reuse of native contractions, not an independent hypergraph solver or an asymptotic complexity claim.

The JSON field `join_arity` is the input count for successful multiway evaluation, or zero otherwise. The existing `join_partitions` and `join_pairs` flags distinguish complete key partitions and block tuples. Capture, refresh, recheck and ordinary query execution share these results, including the transactional and persistent cache. Distinct multiway plan namespaces allow the existing RDRES002 envelope to remain compatible with earlier entries. Historical observation dependency scopes are unchanged.

## Selective refresh of SQL evidence

Within a unified execute batch, `refresh_sql` takes the exact previous observation revision, the same explicitly supplied SQL text, target branch, expected branch commit and an explicit list of ordinary fact revisions:

```json
{"refresh_sql":{"branch":"main","expected":"2","sql":"SELECT id FROM evidence ORDER BY id","source":{"key":{"kind":"source","name":"sql-observation:<digest>"},"digest":"<digest>"},"targets":[]}}
```

Replace the example IDs and digest placeholders with actual revision values. The query executes once on the staged SQL catalog. The exact ordered typed result is compared to the prior record. A new content-addressed source binds the current SQL snapshot; the previous source and historical commits remain available.

If the result is unchanged, explicitly listed ordinary facts may have their existing direct derivation premise replaced by the new source revision. Each fact must have the supplied exact payload revision, a current native knowledge audit state, and the precise old source premise. Other premises and fact bytes are preserved. No other facts, proof objects, executable graph recipes, or refutations are rewritten. The rebound fact and replacement source must satisfy the native audit after staging.

If the result changed, an empty target list captures the new source without changing any claims; a nonempty target list rejects the entire batch. The caller must independently derive or recompute claims from changed evidence. The reply returns previous_source, source, result_matches, created and exact rebound fact revisions. Identical refreshes are no-ops when all requested pins already match. All source and metadata changes publish atomically with the remaining batch; bounds or validation failures discard staging.

The SQL freshness overlay continues to report historical stale sources and their remaining downstream dependencies. It does not erase historical evidence, assert logical correctness, or establish that a query is deterministic. Rebound facts can still require SQL review through other stale sources. No recorded SQL runs automatically.

## Native mathematical factor transactions

Separate from the SQL observation cache, the existing Rust `dependency::DependencyGraph` now evaluates eligible natural-weight factor updates directly against its immutable previous snapshot. For a natural JOIN the complete shared coordinate tuple is the independent contribution key; for a hyperedge bucket the eliminated coordinate is the key present in every input. Discover changed keys from exact ordered row-map differences, remove all their previous contributions, then add all their new contributions. Every remaining shared-coordinate equality is evaluated by the existing native factor and bucket operators. Repeated factor IDs retain multiplicity. For projections, replace the changed row contributions at their retained boundary. Equal outputs stop downstream propagation and keep the original shared value.

The delta path does not require the global contraction cache. It admits at most 256 changed keys/rows and 32,768 old-plus-new Cartesian products across affected key slices, with conservative logical scratch and caller work bounds. Ordered key prefixes use exact BTreeMap ranges rather than full scans; other key positions use a bounded scan. Dense, Cartesian, unsupported, or declined decompositions use the existing full operator; attempted delta work is charged. The new `DependencyUpdateStats` fields `delta_nodes` and `delta` describe successful local evaluations, projected row counts, joined/contracted keys and old/new product upper bounds. These are not measurements of wall time, process RSS, or a general complexity improvement.

The Rust `FactorRowEdit { source, coordinate, expected, replacement }` API supports atomic compare-and-replace of natural weights. Zero denotes absence/removal. `DependencyGraph::apply_rows` validates all coordinates, rejects duplicates, non-source nodes and mismatching old weights, groups edits by source, and feeds the precise validated changes to the incremental evaluator. `MathematicalWal::apply_rows` and `MathematicalStore::apply_rows(expected_version, edits, max_work)` use the existing WAL row-delta frames, MVCC compare-and-set, durable publication and pinned historical readers. No new storage format is introduced. Failed evaluation or conflict cannot publish a new graph version; no-op edits do not advance it. The existing trusted checkpoint/WAL model remains in force. This API is native Rust, not a new SQL or JSON command, and is limited to the exact natural-weight factor DAG, not general dynamic graph algorithms.

## Persistent native factor knowledge graphs

Natural-weight factors are first-class versioned knowledge payloads using the canonical `RDFACT01` codec (ordered u32 scope, u64 coordinates, nonzero u128 natural weights). The codec reuses the native mathematical checkpoint factor encoding. It introduces no separate database or transaction log.

- `{"op":"put_factor","branch":"main","expected":"0","key":{"kind":"source","name":"edges"},"factor":{"scope":["0","1"],"rows":[{"key":["1","2"],"weight":"3"}]}}` writes an untracked public source, fact or state factor. All numeric values are canonical unsigned decimal strings. Duplicate coordinates, zero input rows and invalid scopes are rejected. The writer refuses to overwrite objects with derivation/refutation metadata. An identical payload is a no-op. Use the returned digest and commit ID in subsequent input revisions.
- `read_factor` takes `at` and `key`. It returns exact ordered coordinates and weights as strings, including full u128 precision. This is a raw historical read, not a freshness or verification assertion.
- `materialize_factor_graph` takes `branch`, `expected`, a new public state `output` key, and `graph:{"nodes":[...],"output":"N"}`. Nodes are `{"type":"input","revision":{"key":{"kind":"source","name":"edges"},"digest":"<64 hex digits>"}}`, `{"type":"join","left":"0","right":"1"}`, `{"type":"project","input":"0","retained":["1"]}`, or `{"type":"contract","inputs":["0","1"],"variable":"0"}`. References must be earlier ordinals. Share duplicate operator definitions by ordinal; repeated references within contractions retain multiplicity. Each input must match its exact current revision and must not be blocked by the knowledge review.
- `verify_factor_graph` takes `at` and `output`. It checks exact derivations and input pins, runs native verified checkpoint replay, compares all plan operations and source factors, and checks the selected result bytes. Merely marking a forged payload Current is insufficient.
- `refresh_factor_graph` takes `branch`, `expected`, `baseline` and `output`. The baseline must be an ancestor with unchanged stored plan, checkpoint, result and provenance metadata at the current head. After baseline verification, the same native DAG is rebound to current nonblocked source revisions and updated via the existing delta evaluator. Scope changes, conflicts, blocked sources and arithmetic/limit errors fail closed. An unchanged binding does not create a commit.

Materialization/refresh atomically publish five ordinary knowledge edits: the factor result, canonical pinned recipe, native `RDMATH01` checkpoint and two exact derivations. The recipe and checkpoint use reserved names `mvc:factor-plan:v1:<output-name>` and `mvc:factor-checkpoint:v1:<output-name>`; the result is a public factor state and can serve as another graph's input. All input pins are premises of the checkpoint, including inputs outside the selected output cone; this conservative dependency closure participates in the existing knowledge audit, context planning and replication. The result depends on the checkpoint. Updating an input marks downstream results for review until explicitly refreshed. Existing archive, WAL, unified mixed batch and rollback mechanisms persist the bundle. Historical commits remain independently verifiable. No automatic cascade of factor graph refreshes is performed.

The Rust `open_verified_factor_graph` API creates an opaque `VerifiedFactorGraph` handle with an immutable verified DAG and exact knowledge snapshot digest. `refresh_verified_factor_graph` checks the handle's snapshot and ancestor/artifact identity, revalidates current input pins and returns the next handle. It can reuse the previous verified native state without full baseline replay. This is an embedded caller-owned capability; the stateless JSON refresh deliberately verifies its baseline every time. Neither path treats the native graph's local version counter as a globally unique identity.

Default bounds include 256 nodes, 1 MiB recipe, 16 MiB total input payloads, 24 MiB checkpoint, 8 MiB result, 32 MiB logical writes, and separate 100 million native evaluation and verification work units. Existing protocol, knowledge audit and archive limits may be tighter. Replies contain the commit, result digest, graph version, result rows, checkpoint bytes, creation status and native update counters when applicable. Full replay may remain expensive; a delta update is not a proof of a universal speedup or a general graph-algorithm implementation. The factor graph API currently supports exact natural weights and native JOIN, PROJECT and CONTRACT operators only.

## Error handling

For `stale_head`, reread the head and reconcile the change before issuing another write. For `stale_revision`, recover current evidence rather than rewriting the original claim. For `review_required`, resolve missing or stale premises. Do not automatically retry `publication_uncertain`, `poisoned` or `storage_error`: close the process, reopen the store and inspect the committed state first.

## Scope

This native JSON-lines interface follows CLI-Anything's machine-readable CLI and skill discovery approach without embedding its runtime. It is not a registered CLI-Hub package and has not been validated against CLI-Anything's installers.

The future independent MariaDB dialect/protocol adapter must target the shared native execution and storage interfaces, not implement another database kernel. Shared durable SQL/catalog write integration with the knowledge store, model-calibrated CogC token estimation and procedural compression, and complete MariaDB compatibility remain separate engineering obligations.
