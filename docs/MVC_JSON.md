# Native MVC knowledge JSON protocol (experimental V1)

The embedded Rust API is `VersionStore::execute_memory_json(input, MemoryJsonLimits::default())`. It reuses RustedDuck's bounded JSON parser. It accepts a single JSON object per call and returns a JSON success object or a typed Rust error; `MemoryJsonError::error_json()` provides a coarse machine-readable error response. There is no network listener, authentication, user isolation or automatic persistence.

## Identity and transport

- Commit IDs are decimal strings local to the originating store, not Git SHA or globally unique event IDs.
- Object keys have the shape `{"kind":"fact","name":"example"}`. Kinds are fact, rule, theorem, proof, witness, constraint, procedure, state, obligation, source and relation.
- A revision is `{"key":<object key>,"digest":"<64 hex digits>"}`. The digest is SHA-256 over the bytes of the domain prefix "RustedDuck/MVC/content/v1" followed by one NUL byte, then the original payload.
- Payloads use `"encoding":"utf8"` with a JSON string or `"encoding":"hex"` with an even number of hexadecimal digits. Text is preserved exactly, not normalized.
- Unknown or duplicate protocol fields are rejected. Numeric JSON values are not accepted as commit IDs.
- The manifest fingerprint protects against accidentally applying a delta to the wrong context state; it is not an authenticated proof of membership.

## Commands

| op | Required fields | Optional fields | Effect |
|---|---|---|---|
| head | branch | | Read current local commit ID |
| identify | encoding, payload | | Calculate digest without committing |
| branch | name, at | | Create branch at immutable commit |
| remember | branch, expected, message, edits | | Atomic compare-and-set commit |
| merge | branch, expected, source, message | | Three-way merge with revision-freshness gate |
| recall | at, roots | known, policy | Complete dependency-closed manifest and missing payloads |
| plan_context | at, roots, optional | known, policy, budget, certificate, previous | Priority-based dependency-closed context selection and optional manifest delta |
| verify | at, roots | | Diagnostic review manifest only |
| expand | at, key, digest | | Retrieve exact payload of specified revision |
| delta | before, after, roots | previous_roots, known, policy | Changed entries, removed keys, target roots and missing payloads |
| reason | at, operation, inputs | | Read-only exact calculation at pinned revisions |
| reason_store | branch, expected, operation, inputs, output, message | | Commit a fresh computed state, recipe and dependency metadata |
| verify_reason | at, output | | Replay the saved recipe and compare the exact result |
| reason_cache_stats | | | Read local result-cache counters and encoded result bytes |
| normalize_gf2 | at, input | | Return the canonical row space and its separate semantic digest |
| reason_graph | at, graph | | Evaluate a bounded DAG and return requested outputs and reuse statistics |
| reason_graph_store | branch, expected, graph, output, message | | Commit one computed state with its full graph recipe and input revisions |
| verify_graph | at, output | | Independently replay the stored graph and compare the result |
| reason_graph_refresh | before, after, graph | | Explicitly rebind graph inputs at a new snapshot and evaluate incrementally |
| graph_cache_stats | | | Read store-local cross-graph cache counters and charged bytes |
| snapshot_identity | at | | Canonical Merkle root digest, object count and logical trie node count |
| snapshot_diff | before, after | | Exact changed object revisions and shared-subtree statistics |
| merkle_page | at, path, expected | | Fetch one Merkle node and its root-to-node proof |
| merkle_payload | at, revision | | Fetch exact bytes for a committed object revision |
| replica_inventory | | | Advertise locally present commit and content digests |
| replica_export | at | known | Export missing ancestor commits and required content in a binary bundle encoded as hex |
| replica_import | branch, trusted_tip, bundle | expected | Atomically create a tracking branch or fast-forward an expected existing branch |
| replica_index_stats | | | Return the local incremental digest index counters |
| replica_resolve | digest | | Resolve a portable commit digest to a local commit ID or null |
| merge_gf2 | branch, expected, source, message, allowed | | Merge explicitly allowed equivalent GF(2) state conflicts, subject to the knowledge audit |

`known` is an array of digests actually available to the receiver. `policy` is "current" (default, blocks stale/missing/refuted dependencies) or "diagnostic" (returns explicit review states). "untracked" and "current" are not assertions of mathematical truth. Verification checks revision freshness and declared dependency structure, not the contents of proofs. Exact algebraic reasoning is restricted to the explicitly defined operations below; no universal reasoning or proof solver is implemented.

## Mutations

A remember command accepts an array of edits:

- put: action, key, encoding, payload.
- remove: action, key.
- derive: action, target (revision), premises (array of revisions).
- refute: action, target (revision), evidence (revision).
- underive / unrefute: action, key.

The reserved knowledge metadata namespace is accessible only through typed edits. Use identify to calculate a new payload's digest before submitting both the object and its derivation in the same commit. Remember may intentionally install stale or refuted knowledge; use verify before relying on it. Merge rejects a candidate with unresolved revision-freshness issues, but does not check the truth of untracked objects.

Example requests (one per call, starting from an empty store):

```json
{"op":"remember","branch":"main","expected":"0","message":"initial fact","edits":[{"action":"put","key":{"kind":"fact","name":"example"},"encoding":"utf8","payload":"A fact"}]}
```

```json
{"op":"recall","at":"1","roots":[{"kind":"fact","name":"example"}],"policy":"diagnostic"}
```

## Exact reasoning

Inputs are ordered revision objects with exact content digests. Both input identity and the declared knowledge freshness are checked; untracked inputs remain unverified facts. Supported operations:

| Operation | Input | Result |
|---|---|---|
| sum | One i64 vector | Checked i128 sum |
| dot | Two equal-length i64 vectors | Checked i128 dot product |
| add | Two equal-length i64 vectors | Checked i64 vector |
| equal | Two arbitrary payloads | Exact byte equality |
| gf2_rank | One GF(2) matrix | Row-space rank |
| gf2_intersection | Two GF(2) matrices of equal width | Dimension of row-space intersection |
| gf2_span_equal | Two GF(2) matrices of equal width | Row-space equality |

In addition to utf8 and hex, identify and put accept encoding i64_vector with an array of decimal-string i64 lanes, or gf2_rows with a payload object containing width (decimal string, 0 to 128) and rows (array of decimal-string u128 bitmasks, within the width). These encode explicitly tagged binary payloads; ordinary text is never interpreted as an algebraic vector.

The reason response includes operation, ordered inputs, canonical output digest, and a typed value. Integer results are decimal strings, vector results are arrays of decimal strings, and Boolean results are JSON Booleans. Arithmetic rejects overflow rather than silently rounding. reason_store accepts a fresh state output key, stores the ordered recipe under the procedure key mvc:reason:v1:<output-name>, and commits the result, recipe and revision-pinned dependencies together. A changed input or recipe invalidates dependent results. verify_reason recomputes from the stored recipe in the specified historical snapshot. A matching result establishes only the corresponding calculation, not authenticity or the mathematical truth of input assertions.

## Exact calculation reuse

The local computation cache uses immutable interned content identifiers or complete canonical GF(2) row spaces, not names, branch IDs or SHA-256 equality alone, as its authority for exact reuse. Only explicitly symmetric operations canonicalize operand order. Every request still checks revision identities, dependency freshness and current resource limits. Receipts retain the requested operand order. Explicit replay through verify_reason bypasses the computation cache.

The default cache holds at most 256 results and 16 MiB of canonical encoded result payloads, with FIFO eviction; these bounds exclude allocator overhead. Rust callers can reset the cache and set lower limits using ReasonCacheLimits. Results are not trusted from archives; reopening starts with an empty computation cache. The JSON reason_cache_stats response reports decimal-string hits, misses, evictions, skipped, entries and result_bytes. These counters measure logical cache activity, not elapsed time or model tokens.

## GF(2) semantic identities

For explicitly typed binary matrices, the reduced row-space normal form is unique at a fixed width. Row permutations, duplicate or zero rows and invertible row operations produce the same normal form. Width remains part of the identity. The separate semantic digest uses the domain prefix "RustedDuck/MVC/gf2-row-space/v1" followed by one NUL byte and the canonical matrix payload. Original payload digests, revision dependencies and historical states are unchanged.

The rank, intersection dimension and span-equality operations reuse results keyed by complete canonical row spaces. Ordinary byte equality and all other operations retain exact content keys. Raw input size, row count, revision freshness and output limits are checked per request, including cache hits. Explicit verification uses the original uncached computation. normalize_gf2 returns the original input revision, semantic_digest, and normal with width and decimal-string rows.

Rust callers also have exact membership, subspace inclusion, space sum, orthogonal complement and intersection operations through Gf2NormalForm. These operate only on GF(2) subspaces, not arbitrary mathematical expressions.

The bounded input-normalization FIFO uses the same configured entry and encoded-byte limits independently of the result cache. Result keys can retain at most two additional canonical forms per result entry, each no larger than 2072 encoded bytes. Allocator overhead is excluded. JSON cache diagnostics additionally report normal_hits, normal_misses, normal_entries and normal_bytes. No runtime or token savings have been measured.

## Exact expression graphs

A graph contains a topologically ordered nodes array and a nonempty outputs array of decimal-string zero-based node indices. Every node must be reachable from an output. A node is one of:

- input: type and revision (the exact object key and digest).
- integer: type and value (decimal-string i128 literal).
- boolean: type and value (JSON Boolean).
- apply: type, operation and operands (one or two prior node indices as decimal strings).

All seven reason operations are available, plus integer_add, integer_subtract, integer_multiply, boolean_and, boolean_or and boolean_not. Scalar operations consume canonical scalar payloads; the other operations use their existing explicit typed payload contracts. Boolean operators are strict, not short-circuiting. Checked arithmetic rejects intermediate overflow; reassociation, cancellation and distributive expansion are not applied.

Example:

```json
{"op":"reason_graph","at":"0","graph":{"nodes":[{"type":"integer","value":"7"},{"type":"integer","value":"2"},{"type":"apply","operation":"integer_add","operands":["0","1"]},{"type":"apply","operation":"integer_add","operands":["1","0"]},{"type":"apply","operation":"integer_multiply","operands":["2","3"]}],"outputs":["4"]}}
```

The two addition nodes have identical structural meaning and are evaluated once. Exact local common-subexpression keys use interned input identities and canonical child indices; expression fingerprints are domain-separated SHA-256 commitments to the expression structure, not the authority for local equality or mathematical equivalence in general. Input revision checks are not deduplicated across different object keys. Original provenance and operand order are retained in the stored recipe.

Responses contain requested node indices, expression fingerprints and exact content payloads (UTF-8 or hex), plus submitted_nodes, unique_nodes, reused_nodes, executed_operations, retained_bytes and work_bytes. The last two counters measure logical retained payload bytes and operand bytes of executed operations, not wall-clock or total allocated memory. Default native graph bounds are 4096 nodes, 256 outputs, 64 MiB retained payloads, 256 MiB operand work and 16 MiB requested output payloads; per-operation ReasonLimits also apply. JSON applies its request, response and edit-count bounds.

reason_graph_store requires exactly one output and a fresh state key. The complete graph recipe is stored as a procedure under mvc:graph:v1:<output-name>, along with the exact dependency revisions, in one commit. verify_graph independently replays the original graph without structural reuse; replay can need a larger explicit native resource budget. It establishes reproduction of the calculation, not authenticity or the truth of source assertions. Graph reuse spans evaluations within one store. A bounded FIFO operation cache uses the operation and full exact operand payloads, with digests only accelerating ordering. Equal operand values from different expression structures can reuse a calculation; expression fingerprints are recomputed from actual provenance. Every request checks revision freshness, input byte and lane limits, output size and retained payload limits. Explicit replay bypasses both local structural reuse and the cross-graph cache.

reason_graph_refresh checks the graph's original revision pins at before, then explicitly rebinds the same named inputs at after and evaluates with the normal freshness gate. It returns a rebindings array containing each changed input node index and its old and new revision. Apply those replacements to the client graph before another refresh. Ordinary reason_graph never silently rebinds a stale revision. A refresh does not create a commit or change a stored graph.

Graph evaluation statistics additionally include cache_hits, cache_misses and reused_work_bytes (operand bytes of cache-satisfied operations). The default cross-graph cache admits at most 256 entries and 32 MiB of charged operand plus result bytes, independently of the single-operation reason cache; shared allocations are charged conservatively and allocator overhead is excluded. Rust callers can reset it via GraphCacheLimits. Archives never persist trusted cached results. No wall-clock or token savings have been measured.

## Context synchronization

Keep the complete previous manifest and a digest-indexed cache. After obtaining a new commit, request delta with the previous and current commit IDs and the same roots (or explicitly provide previous_roots). Compare the returned base fingerprint to the retained manifest, apply changed entries and removals, replace roots and verify the resulting target manifest fingerprint. Validate every supplied payload against its digest and ensure all referenced known digests are present before publishing the new consumer state. The native ContextSession API implements logical patch validation in Rust; a separate network client/decoder is still required.

Payload byte counters exclude JSON framing, manifest overhead and model tokenization. No token reduction or runtime benchmark is claimed.

## Persistent Merkle snapshots

Snapshots now use immutable path-copied compressed binary Merkle tries. Domain-separated SHA-256 object-key hashes determine the routing bits, with sorted exact-key collision buckets. Branch depth is bounded by 256. Updating a key replaces only its path; unaffected subtrees and payloads are shared through Arc. Deletion collapses unary branches. At equal object-key/content-digest mappings the root is canonical across edit order and local content IDs. Snapshot identity is distinct from commit identity: commits with different histories can share a snapshot digest.

snapshot_identity returns snapshot_digest, objects and nodes. snapshot_diff returns ordered changed keys with before/after content digests or null and compared_subtrees, shared_subtrees and skipped_entries counters. The diff skips shared pointers, never unverified hash equality. Three-way merge applies only source-side changes relative to the merge base, preserving conflict detection and target subtree sharing.

The Rust Snapshot type is now an immutable-root struct instead of a BTreeMap alias. Read access via get, contains_key, len, is_empty, indexing, keys and iter remains available. Sorted iteration materializes temporary sorted references; it no longer has the BTreeMap iterator type. Existing callers relying on arbitrary BTreeMap mutation or concrete map types must adapt. Trie updates are internal to VersionStore. V1/V2/V3 archives retain their existing logical encoding and reconstruct shared Merkle roots on load; conservative cumulative logical snapshot limits remain in place. The archive is not yet a standalone content-addressed node database or a partial-replication protocol. Merkle digests are commitments, not authentication signatures.

## Selective Merkle synchronization

A receiver starts with a separately trusted snapshot_digest. The source's local commit ID selects the historical snapshot but does not confer trust. MerkleRequest contains a positional path (a JSON string of zeroes and ones, empty for root) and the expected node digest. merkle_page returns root, node and proof. Branch nodes contain bit (decimal string), left and right child digests; leaf nodes contain route and sorted entries of exact key/digest revisions; the empty root has type empty. Proof steps are ordered root to node with bit, side ("0" or "1") and sibling digest.

MerkleNodeCache verifies every admitted page against the trusted root and the original request, then caches exact records by digest. A conflicting record for the same digest is rejected. frontier requests missing nodes only, while lookup follows a single object's route and returns a missing page request, an exact revision, or absence. materialize requires the complete reachable index and checks its canonical root by reconstruction. Partial lookup assumes a canonical trusted snapshot. No local ContentIds are sent.

Native clients can use admit_json to decode and verify page responses. The merkle_payload command fetches a leaf revision from the same historical snapshot, including internal relation records. decode_merkle_payload_json checks the returned payload bytes against the expected leaf digest. A caller supplies the actual transport and decides which payloads to fetch. A cache can be reused across immutable roots, so unmodified subtrees need not be transmitted again.

The default native receiver bounds are 65,536 node records, 32 MiB key-name bytes, 1,024 entries per leaf, 64 KiB per name, 4,096 missing requests per frontier and 32 MiB per payload. JSON transport has its additional request, response and context byte limits. Cache accounting excludes container overhead. Limits fail explicitly, and there is no automatic eviction. The trusted embedded API exposes all committed object types; deployments must enforce authorization, including protection of internal metadata, before serving pages. Proofs establish hash commitments, not truth, authorship, authorization or history authenticity. This is snapshot-index synchronization and selective payload retrieval, not remote branch installation, commit-history replication or a network server.

## Distributed logical commit replication

ReplicaInventory contains sorted sets of complete locally available commit and content digests. The JSON inventory object has commits and contents arrays of 64-digit hexadecimal digests. replica_export accepts that object as known (omit it for a full ancestor closure). The resulting tip is the existing V1 logical commit digest, not a local ID or snapshot root. Each missing commit includes ordered parent digests, its message and a sorted first-parent delta of typed keys with new content digests or deletion. Required payloads are deduplicated and omitted if advertised as present. A missing advertised dependency fails import.

The portable binary bundle RDRPL001 includes the tip, ordered commits, digest-sorted payloads and a domain-separated SHA-256 integrity footer. Local numeric IDs are never serialized. Rust clients can use ReplicaBundle::to_bytes and from_bytes; JSON wraps the bytes as a hexadecimal string in bundle. The response includes tip and bundle. Hex encoding doubles wire payload size; native binary transport avoids this overhead.

replica_import requires an independently trusted_tip, the target branch name and the exported bundle string. Supply expected as the existing branch's local commit ID (decimal string) for compare-and-set fast-forward. Omit expected only when creating a new branch. The receiver verifies payloads, parent closure, canonical deltas, logical commit digests, the trusted tip, reachability and resource limits before appending staged objects/commits or moving any branch. Divergence returns diverged without publication; use a separate tracking branch and the existing explicit merge operation. Fast-forward requires actual local ancestry. Equal logical commit events are coalesced by identity; histories containing indistinguishable merge parents are rejected rather than silently changing topology. A logical digest is not a globally unique event ID.

Default native limits include 4,096 exported/imported commits, 1,000,000 total delta edits, 64 MiB conservative metadata, 128 MiB total payload bytes and 192 MiB encoded bundle bytes. Existing local history indexing also has record and byte budgets. The append-only in-memory digest index extends only for new content and commits. Import staging uses sparse overlays, not a copy of the complete index. Reopening an archive reconstructs the index lazily from validated history; no independent on-disk index or trusted cached index bytes are present. replica_resolve chooses the earliest local representative of the logical digest; replica_index_stats reports indexed contents, commits, distinct_commits and conservative indexed_bytes, not allocated memory. JSON request and response budgets impose smaller bundle limits. Large transfers may require incremental batches using ancestor tips. No automatic batching, network listener, authentication, authorization, remote branch discovery or background synchronization is provided. Import verifies structure and content integrity, not mathematical truth. Publication is atomic within the in-memory store; durability requires an explicit archive checkpoint.

## Opt-in mathematical conflict resolution

merge_gf2 extends checked three-way merge only for explicitly allowed State keys. For a genuine conflicting pair of existing payloads, both must be valid tagged GF(2) matrices with exactly equal canonical row spaces, including equal width. The target bytes are retained and both parent commits remain in history. Deletion conflicts, unequal spaces and non-allowed keys are not resolved. The candidate then undergoes the existing full knowledge audit; exact revision pins are never silently rewritten. The JSON command returns the resulting commit ID, while the native Gf2MergeReceipt also returns the resolved key and both original content digests plus the semantic digest. The allowed list expresses permission to treat those specific states by their row-space semantics, not an assertion that arbitrary downstream consumers are row-space invariant. No general expression equivalence or truth checking is inferred. The merge does not create new mathematical payloads.

## Structural history archive V3

Native Rust callers can select to_structural_archive or, on Unix, save_structural_archive_atomic. V1 and V2 encoders remain available; from_archive and load_archive recognize all three formats.

V3 retains all V2 numerical codecs and additionally tries exact structural patches for the explicitly tagged RDGRAPH1, RDKNOW01, RDREAS01 and RDGF2M01 record families. It compares with the most recent earlier payload of the same family. A splice preserves an exact common prefix and suffix and replaces the middle. Equal-length records can instead use ordered nonoverlapping replacement runs. Candidates are admitted only when smaller than the raw payload encoding. This is a byte-exact structural compression, not a proof of semantic equivalence, and it does not change object content digests or graph provenance.

V3 also optionally encodes repeated commit-delta object keys through a sorted exact key dictionary when the full dictionary plus references costs fewer bytes than the raw keys. The V3 format adds a dictionary-mode byte even when the dictionary is omitted. Therefore an arbitrary V3 archive need not be smaller than V2.

Decoding checks earlier base references, patch bounds, decoded payload budgets, key dictionary ordering and references, all original content digests, commit digests and the archive checksum. Snapshot reconstruction retains the existing entry and key-byte bounds; dictionary key bytes count toward the latter. Archives do not persist trusted computation cache results. The writer still constructs a complete checkpoint in memory rather than appending a WAL.

Regression fixtures cover structural edits, dictionary selection, historical reconstruction and replay of actual stored expression graphs. Compression ratios in those fixtures are assertions awaiting native execution, not measured performance results.

## Durable MVC store (Unix)

DurableVersionStore::open(directory, DurableVersionLimits::default()) opens an existing private directory, holds an exclusive standard-library file lock on owner.lock for its lifetime, and recovers checkpoint.mvc plus journal.mvc. This API requires Rust 1.89 or newer on supported Unix filesystems. Do not remove or replace the lock file or modify store files externally while a handle is active.

Use execute_json instead of executing mutations directly on an in-memory VersionStore. The underlying store is exposed only through read-only store(). Each successful logical mutation writes a single bounded, sequence-numbered, SHA-256 chained journal frame containing new exact payloads, local commit IDs and ordered parent references, first-parent snapshot deltas and changed branch references. The frame is synced before returning the success response. Read-only calls and no-op branch updates do not advance the sequence. Recovery reconstructs the recorded state, not the original commands; it does not rerun algebraic computations or trust warm caches.

The journal has a checksummed identity/base-sequence header. The checkpoint envelope binds the same identity, sequence and chain digest to a V1 archive. V1 is intentionally used for this durable wrapper to preserve conservative raw archive admission bounds; standalone V2/V3 archives remain available. Atomic checkpoint publication precedes atomic journal replacement. Recovery verifies complete frames even when already covered by the checkpoint, checks their chain against the checkpoint position and applies only later frames. Incomplete final frames are truncated after successful recovery; complete corrupt frames cause open to fail. Missing required journal/checkpoint files are rejected. A journal beginning at sequence zero can recover without a checkpoint.

Default journal limits are 256 MiB total and 64 MiB per frame body. An automatic checkpoint is attempted before the next request once the journal exceeds 32 MiB of frames. A manual checkpoint is available through checkpoint(). Setting checkpoint_bytes to zero disables automatic rotation. The conservative V1 archive limits apply to the entire durable state, even between checkpoints. Limits can reject large transactions or histories. If a transaction would exceed the remaining journal capacity, reopen and checkpoint the last durable state before retrying.

If an operation changes the private in-memory store but cannot encode or publish its journal frame, the handle becomes poisoned. The caller must reopen; no successful mutation response is returned. An I/O error during append/sync reports PublicationUncertain: a complete frame may survive even if acknowledgement did not. The caller must inspect the recovered state before retrying. Checkpoint publication errors also poison the handle. Locking and sync guarantees assume a correctly functioning local filesystem and cooperating processes; this is not multiwriter MVCC, an authenticated remote service or a distributed durability protocol. Native crash-window regression fixtures are defined but have not been executed.

## Atomic batches and isolated agent read views

VersionStore::execute_batch_json accepts a slice of existing JSON command strings and BatchLimits, returning their responses in order only on success. Commands observe earlier writes in the same batch, including provisional local commit IDs. A failure returns a zero-based failing command index (for command errors) or a batch limit error. The entire logical history and branch table are rolled back; old immutable payloads and snapshots are not copied. Rollback invalidates derived computation and replication caches so reused local numeric IDs cannot select provisional results. Cache diagnostics are not transactional. A batch cannot be nested through the JSON command dispatcher.

DurableVersionStore::execute_batch journals a successful changing batch as one physical delta frame, with one sequence increment and one sync before acknowledgement. Prepublication resource failures restore the prior state and archive budget without poisoning the handle. If append or sync fails, the handle is poisoned and the durable outcome must be determined by reopening. Existing single-command execute_json retains its earlier failure behavior. Default batch bounds are 128 commands, 16 MiB aggregate request bytes, 32 MiB aggregate response bytes, 4,096 new commits, 65,536 new content objects and 64 MiB newly interned payload bytes. The durable owner's per-command bounds and caller bounds are intersected. These are admission and logical size limits, not peak allocator measurements.

VersionStore::read_view captures an immutable commit snapshot with shared Merkle nodes and one Arc reference per distinct reachable payload. ReadView supports get, revision, keys and digest without retaining the mutable store or holding a lock. Its default bounds are one million objects and 128 MiB of unique referenced payload bytes. Capture builds a payload index and temporarily enumerates snapshot keys. A view exposes raw historical committed objects, including internal metadata; it is not a substitute for the knowledge freshness audit or authorization. Old read views remain valid after new commits and after dropping the original store.

SharedDurableVersionStore shares one durable owner across threads. read_branch captures both a detached view and an opaque DurableRevision token. execute_batch_if compares the full token (store identity, durable sequence and chain digest) under the writer lock before executing the batch. Any intervening committed mutation, even on another branch, conservatively rejects a stale token. Checkpoint rotation alone does not invalidate tokens. The token is not an authentication credential. Writers and read-view capture are serialized; reads from already captured views proceed independently. This is snapshot-style multi-version reading with optimistic whole-store validation, not concurrent write execution, SQL MVCC, cross-process multiwriter locking or a network transaction service. The batch API accepts JSON commands through Rust; no separate remote batch protocol is provided.

## Object-level optimistic transactions

VersionStore::begin_object_transaction captures a branch view; ObjectTransaction records point reads (including absent keys) and staged writes. Reads observe staged writes, and every write implicitly validates the original value. At publication, commit_object_transaction compares the recorded keys against the latest branch head by exact bytes, not hash equality. Disjoint transactions can rebase without losing either update; conflicting reads or writes are rejected with structured conflicts. A net-no-op transaction does not create a commit. Restored identical values are acceptable: this is state-value validation, not event-sensitive validation.

For predicates, keys and guard_snapshot conservatively protect the full snapshot. keys_with_prefix protects a typed name prefix, including changes to existing matching values, additions and deletions. The validation uses exact structural snapshot differences and skips pointer-identical Merkle subtrees; it does not reject unrelated changes merely because the branch head advanced. Prefix enumeration currently scans the base snapshot rather than using a dedicated ordered prefix index. Applications must use these guards for all predicate or external snapshot dependencies; unrecorded reads and external effects are not validated.

DurableVersionStore and SharedDurableVersionStore expose begin_object_transaction and commit_object_transaction, with the durable transaction bound to the store identity. Preparation can proceed independently on different threads. Validation and durable publication are serialized by the owner; a successful changing transaction writes one synced WAL frame. Prepublication failures restore state and admission counters, while uncertain journal publication poisons the handle as before. This native Rust API is separate from the existing whole-store token-based JSON batch API. Default transaction limits are 4,096 observed keys/prefixes, 8 MiB tracked key-name bytes, 32 MiB staged write bytes, 64 KiB message and 128 MiB validation bytes. The view and durable archive limits also apply. No general SQL serializability, automatic validation of arbitrary application reads, or simultaneous physical writer execution is claimed.

## Incremental knowledge impact and graph refresh

VersionStore::knowledge_index creates a bounded, reusable index for one immutable local snapshot. KnowledgeIndex::advance computes the exact structural delta, decodes only added or changed dependency declarations, and updates reverse adjacency with multiplicity (including parallel derivation/refutation edges). It computes downstream closures separately in the old and new graph and unions them. Deletions and cycles are covered; a failed advance leaves the original index intact. The index tracks declared dependency impact, not revision freshness or mathematical truth. Full audit_knowledge remains authoritative. Its initial build enumerates the snapshot; subsequent advances use Merkle differences and sparse adjacency replacements. The index is not persisted or automatically attached to every commit.

The JSON operation knowledge_impact takes before and after commit IDs and returns changed_objects, changed_metadata_targets, affected and stats (changed_snapshot_keys, decoded_records, affected_keys, traversed_edges, skipped_snapshot_entries). It constructs a temporary index per request; Rust clients can reuse the index across successive commits.

The refresh_graphs command takes branch, expected, baseline and allowed (an array of State object keys). The baseline must be an ancestor of the current expected head. Only explicitly allowed outputs within the affected closure are eligible; prospective recipe changes are included in the impact analysis. Each original graph must independently reproduce at baseline with exactly matching derivation metadata. Manual changes to its result, recipe or derivation and explicit refutation records block refresh. The selected graphs are ordered by direct recipe/input dependencies, re-pinned to current revisions and evaluated using the existing graph cache. New outputs, recipes and dependency metadata are stored in the branch history. All selected outputs must be current in the final audit. Unsupported stale prerequisites, cycles, errors or aggregate budget overruns roll back the entire refresh. The native RefreshReceipt exposes ordered outputs, changed-value indicators and graph statistics; JSON returns the final commit ID. A successful refresh through the durable JSON wrapper is journaled as one physical delta frame, even when it creates several logical commits.

Default native refresh limits are 128 allowed outputs, 32,768 aggregate graph nodes, 32 MiB baseline and 32 MiB refreshed recipe bytes, and 32 MiB refreshed output bytes, in addition to the per-graph limits. Impact limits bound snapshot size, metadata records and bytes, edges, changed keys, affected keys and traversal. JSON applies its smaller configured bounds. One full baseline freshness audit initializes a ReviewIndex. Baseline graph replays remain independent cold computations; their freshness checks reuse that exact index. The subsequent head and staged commits advance the review incrementally. This is not incremental evaluation of arbitrary proof obligations. Recalculation is opt-in and limited to stored expression graphs, not arbitrary proofs or a background trigger after every transaction. Unselected downstream objects may remain stale.

## Incremental freshness review

VersionStore::review_index initializes a native ReviewIndex from the full historical audit and decoded dependency index. ReviewIndex::advance stages dependency changes and computes a downstream-closed region containing changed objects, declaration targets, and old/new premise vertices. Incoming boundary edges retain their previous blocker and cycle-residual status. Direct revision mismatches, refutation declarations, Kahn cycle residuals and downstream invalidation are recomputed only inside that region. A removed missing vertex disappears if it has no remaining references or declarations. Cycle removal can restore freshness. State and issue contents follow the full audit; issue iteration order is grouped by target rather than the original audit phase order.

The index tracks the exact local snapshot through shared root identity, never only its digest or local numeric ID. Failed advances publish neither dependency nor review updates. A sparse reference-count overlay maintains the global distinct referenced-content byte total, including the full audit's conditional refutation-evidence check. Global object, metadata, edge and logical revision-byte limits remain enforced. Separate impact and rechecked-edge limits bound incremental work; they can reject an advance even when a full audit would fit.

The JSON operation knowledge_review_delta accepts before and after commit IDs and returns the resulting commit, clear, transitions (key, before, after), and stats (rechecked_keys, reused_keys, rechecked_edges, revision_bytes, closure_edges, logical_revision_bytes). A null state denotes absence from the graph, not ReviewState::Missing. The embedded JSON call initializes a temporary baseline index; native clients can retain a ReviewIndex across arbitrary historical revisions of the same store. reason_graph_indexed and verify_stored_graph_indexed reuse a checked index and still verify each exact input pin; indexed verification bypasses the computation cache. These APIs reject stale or foreign review indices and indices admitted under looser knowledge limits.

refresh_affected_graphs uses indexed review throughout staged graph refresh, with a full baseline audit followed by incremental advances. The receipt includes initial_review and per-graph review work statistics. The previous full audit remains available as an independent reference. The live index is in memory; portable review witnesses and an optional durable sidecar are described below. The differential and budget regression fixtures have not been executed. Freshness remains a statement about declared revision dependencies, not mathematical truth.

## Persistent review witnesses

The native ReviewIndex::to_certificate and VersionStore::review_from_certificate APIs encode and verify a portable rank witness (RDRVW001). It has a 48-byte header containing the immutable snapshot digest and vertex count, eight bytes per vertex in canonical ObjectKey order, and a 32-byte checksum. No local commit or content ID is embedded in the portable witness. The two ranks certify Kahn elimination (or residual cycle ancestry) and least-fixed-point blocker reachability. Finite elimination ranks must increase along predecessor edges; every residual vertex must have a residual predecessor. Every direct blocker has blocker rank zero; all downstream blockers have a strictly smaller ranked predecessor, and the blocker set is closed under outgoing edges. The verifier rebuilds the actual declarations from the receiving snapshot, checks exact revision pins, checks these conditions, reconstructs the states and issues and restores distinct pinned-content accounting. It does not accept a checksum or claimed state as evidence of freshness. The initial verification remains a full graph enumeration and metadata decode, but it does not rerun Kahn elimination or the blocker propagation fixed point. Subsequent revisions use the incremental ReviewIndex.

Default witness limits are 16 MiB and eight million edge visits, in addition to the configured review and knowledge limits. A checkpoint of one million vertices requires 8,000,080 bytes before transport encoding. The JSON command review_certificate accepts at and returns snapshot_digest and the hexadecimal certificate. knowledge_review_delta also accepts an optional certificate for before; the certificate is verified before advancing. Request and response budgets additionally limit hex transport. Invalid ranks, incorrect snapshots, malformed files and resource-limit violations are rejected.

On Unix, DurableVersionStore::save_review_checkpoint writes the optional review.mvc sidecar atomically in the private store directory. The sidecar includes the durable store identity and historical local commit ID, followed by the portable witness. restore_review_checkpoint verifies the recorded snapshot after normal WAL recovery, and, if necessary, advances the restored index to the requested branch head. Missing sidecars return None; malformed or foreign sidecars return an error. This explicit cache operation neither commits a transaction nor advances the WAL sequence, and the cache is not authoritative for database recovery. The caller chooses when to persist it. The raw adjacency index is reconstructed rather than trusted from disk. No performance measurements or native execution of the regression fixtures are claimed.

## Budgeted context controller

VersionStore::plan_context accepts required roots, explicitly prioritized optional candidates, a receiver content inventory, a freshness policy and ContextPlanLimits. Required roots must fit in their entirety. Optional candidates are considered in descending unsigned priority, ties resolved by canonical ObjectKey order. Each candidate is staged privately and charges only the additional vertices, declaration edges, key/metadata bytes and distinct payload bytes in its upstream dependency closure. Already selected closures are reused. The result is a deterministic greedy selection, not an optimal knapsack solution or inferred semantic relevance. No required dependency is silently truncated. A rejected optional root reports a budget or review reason; malformed inputs and aggregate planning work limits fail the whole request.

ContextPlan returns the existing exact ContextPackage and one decision per optional candidate, with marginal object count, logical bytes and transfer bytes for accepted candidates. Rejected candidates have zero admitted marginal costs. It reports expanded payload bytes (sum over admitted keys, including aliases), distinct payload bytes, alias savings, inventory savings, and charged metadata/key bytes. These are exact payload-byte accounting and conservative metadata costs, not model tokenizer counts, compressed text lengths or actual allocator measurements. Planning work limits also charge attempted candidates that are rejected. Default native planning limits are 1,024 optional candidates, 65,536 visited objects, 524,288 visited dependency edges and 256 MiB charged work bytes, in addition to the ContextLimits and full audit bounds.

The native plan_context_indexed API can reuse an existing exact snapshot-bound ReviewIndex admitted under compatible knowledge limits. The JSON command plan_context accepts an optional verified review certificate; otherwise it initializes a full audit. The JSON optional array contains objects with key and priority (unsigned decimal string). roots is the required-root array and may be empty. budget is an optional object with decimal-string fields objects, edges, key_bytes, logical_payload_bytes and transfer_bytes; values can only tighten the server caps. known and policy follow recall. The response includes the standard manifest and payload fields plus decisions and plan_stats. The bounded JSON writer may reject a response whose framing exceeds the response limit even when payload budgets fit.

For incremental session transfer, previous contains at, roots (the previous selected roots, not merely the original required roots) and manifest (the previous manifest fingerprint). The server reconstructs and checks that previous scope under its configured context limits, then returns base, changed, removed and roots_changed instead of the full entries array. The new selected roots and fingerprint are returned in either mode. Payload omission follows the receiver's explicit known inventory; missing inventory references must be fetched before applying the context. The prior manifest reconstruction still runs a full audit. Native callers can also feed a plan's ContextPackage to the existing ContextPatch::between and ContextSession APIs. The patch is not an authenticated network protocol. No automatic tokenizer, semantic summarization, vector ranking or measured LLM token reduction is claimed.

## Boundaries

Request and response sizes, edit counts, context graph sizes, payload hashing and transfer sizes are limited. Output budget failures cannot publish a mutation. VersionStore remains an in-memory core; explicit V1/V2/V3 checkpoints and the separate Unix DurableVersionStore WAL wrapper are available through the Rust API. External ownership, authentication, transport, permission checks, distributed commit ID resolution, WAL and proof checking remain separate work. Native compilation and execution of regression fixtures have not been verified.
