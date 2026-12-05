# External version references (V1)

RustedDuck is the version-control metadata plane. The referenced payload remains in its provider. No Git object, external BLOB, or repository is fetched or copied by these commands.

Each reference uses a logical name, a logical storage-provider ID (not a URL, path resolver or secret), an identity domain (`git-sha1`, `git-sha256`, or `blob-sha256`), a kind (`commit`, `tree`, `blob`, or `tag`), and the complete external object ID. A raw BLOB SHA-256 identity is only valid for a blob. Git IDs use Git's object identity domain, not the RustedDuck metadata digest. Uppercase hexadecimal input is canonicalized; malformed and all-zero IDs are rejected.

Agents use the existing bounded JSON protocol:

```json
{"op":"pin_external_refs","branch":"main","expected":"0","message":"record checkout","entries":[{"name":"project/code","storage":"git/project","identity":"git-sha1","kind":"commit","oid":"0123456789abcdef0123456789abcdef01234567"},{"name":"project/report","storage":"objects/project","identity":"blob-sha256","kind":"blob","oid":"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"}]}
```

```json
{"op":"external_ref","at":"1","name":"project/code"}
```

The response contains the pinned metadata and `availability: "unchecked"`, or a null reference. Multiple pins are published atomically against the expected branch head. A batch that changes no metadata returns the existing commit. Names and storage IDs are bounded slash-separated ASCII identifiers. A malformed record is rejected on decoding. This is a trusted-caller API, not an authenticated provider registry.

References are ordinary typed Source records named `external-ref:v1:<name>`; the existing exact interned storage, Merkle snapshots, branch diffs, merge, replication and archive/WAL paths apply to metadata without changing their wire format. The existing knowledge SQL projection can list these source records and optionally expose their canonical metadata BLOBs. The ordinary source-object API is not an authorization boundary; callers may write source records, and readers must validate their encoding. A dedicated typed SQL projection, persistent provider configuration, Gitoxide transport, provider retention and external update coordination are future work. Local read-only verification is described below. A pin is not evidence that the object exists, is retained, or is authorized. No benchmark or build-validation claim is made.

## Local provider verification

A trusted host binds a logical provider ID to a Rust `ExternalProvider`. `ExternalProviders` rejects duplicate bindings. The built-in `LocalBlobProvider` reads a regular file at `ROOT/<lowercase-sha256>`; the built-in `LocalGitProvider` reads a local Git directory (bare or actual .git directory) via the installed Git executable and a single bounded cat-file batch response. No shell, fetch, replacement objects, checkout, or write operations are used. Git handles packfiles; Rust independently hashes the object header and raw body. Both SHA-1 and SHA-256 Git domains are supported at the hash layer. Raw blobs use streaming SHA-256. The SHA-1 streaming implementation is shared with the existing SQL SHA1 function.

For agents with an existing memory or unified store (Unix):

```sh
rustedduck --verify-external memory ./memory 1 project/code git/project git /trusted/project/.git 67108864
rustedduck --verify-external memory ./memory 1 project/report objects/project blob /trusted/objects 67108864
```

The caller supplies the provider binding and byte limit; no paths or credentials are read from pinned metadata. The CLI returns JSON status and the number of bytes hashed, never the object payload. Errors include missing_object, wrong_kind, hash_mismatch, unknown_provider and limit. A successful hash match is a point-in-time integrity check, not an assurance of future availability or provenance. The host must provide trusted local roots, Git configuration and executable; this is not a sandbox for hostile repositories. A byte limit bounds bytes read by Rust, not subprocess runtime or all Git resource costs. No external data or verification receipt is automatically written into the database.

## SQL metadata and historical comparisons

The existing read-only `knowledge_sql` and unified `query_federated_sql` commands expose three additional typed relations. `external_references` lists the pinned name, storage ID, identity domain, external kind/OID, MVC metadata digest, knowledge review state and unchecked availability. `external_reference_changes` lists additions, updates and removals between optional `before` and `at` commits, with NULL fields for absent revisions. `external_reference_comparison` records both commits, snapshot identities and Merkle diff diagnostics. Without `before`, both comparison relations are empty. Neither an equal digest nor a shared subtree claims external availability. These relations contain only metadata, independent of include_payload; no provider is contacted. Malformed source records in the external reference namespace fail closed. Existing projection limits apply; comparison additionally bounds both snapshot object counts before materializing the core metadata diff. The Merkle statistics cover all changed snapshot keys, not exclusively external references.

```json
{"op":"knowledge_sql","at":"2","before":"1","sql":"SELECT reference_name, change_type, before_oid, after_oid FROM external_reference_changes ORDER BY reference_name"}
```

For the unified store, use `query_federated_sql` with the same `at`, optional `before`, and SQL statement. The existing catalog rejects collisions with projection relation names. No external mutation or retention operation occurs.

## Versioned provider catalog and Git tracking

The logical provider catalog is versioned as metadata; local paths and credentials remain outside the database. Register a provider, configure a tracked branch name, and synchronize an independently verified commit. Each operation requires the current RustedDuck branch head. Provider identity and tracking mappings cannot be silently changed through these typed commands. The generic trusted Source API remains a lower-level escape hatch, not an ACL boundary.

```json
{"op":"register_external_provider","branch":"main","expected":"0","storage":"git/project","identity":"git-sha1"}
{"op":"track_git_ref","branch":"main","expected":"1","name":"project/code","storage":"git/project","git_ref":"refs/heads/main"}
{"op":"external_provider","at":"2","storage":"git/project"}
{"op":"git_tracking","at":"2","name":"project/code"}
```

```sh
rustedduck --sync-git memory ./memory main 2 project/code git/project /trusted/project/.git 67108864
```

The command resolves the exact configured local branch or remote-tracking ref, verifies the observed immutable commit object, and publishes only its reference against the expected metadata head. Repeated identical observations are no-ops. It does not fetch remote changes or guarantee that the ref is still current at publication; it records an observed OID, not a distributed atomic snapshot. The lower-level `record_tracked_git` JSON command is a trusted metadata operation and does not itself verify the object. No Git files or credentials are copied. The CLI currently uses external Git, not Gitoxide; no background watcher is installed. Rust build and test execution remain to be verified.

## Explicit local Git retention

`--sync-git-retained` takes the same arguments as `--sync-git` and creates a direct local Git GC root at `refs/rustedduck/retained/<oid>` before publishing the observed commit. `--retain-git memory|unified DIRECTORY COMMIT NAME PROVIDER GIT_DIR MAX_BYTES` verifies and retains an already recorded historical reference without changing the MVC head. Both require an explicit host repository binding. Existing identical direct refs are idempotent; conflicting or symbolic refs are rejected and never intentionally overwritten. The managed namespace must be protected from concurrent external ref writers. There is no automatic deletion or retention release.

The retained object stays in Git, not RustedDuck. Normal Git garbage collection preserves objects reachable from these refs in the repository; this cannot protect against manual deletion, repository loss, external alternate-store pruning or corruption. Publication is deliberately ordered retention-first; a crash or failed database write may leave an extra safe GC root. There is no distributed atomic commit or external BLOB retention guarantee. Ordinary `--sync-git` remains read-only against Git. SHA-1 is a legacy Git identity, not collision-resistant authentication. No new dependencies.

## Remote synchronization, external BLOB retention and native Gitoxide

`--sync-git-remote` requires a registered tracking ref `refs/remotes/<remote-name>/<branch>`. The trusted host supplies an HTTPS repository URL without embedded credentials/query/fragment, or an absolute local mirror path. Fetch reads exactly `refs/heads/<branch>` into a random managed staging ref, disables tags, FETCH_HEAD, submodules, pruning and automatic maintenance, verifies the observed commit, retains it, removes the staging ref by CAS, then publishes metadata against the expected MVC head. It never writes local working branches or pushes. The repository and its configuration must be trusted; HTTPS redirects are disabled, TLS verification is enabled, credentials must be configured by the host. Fetch uses installed Git; the byte limit applies to commit verification, not transferred pack bytes, disk usage or runtime. Failed operations may leave extra safe GC roots or downloaded Git objects. No distributed atomicity.

```sh
rustedduck --sync-git-remote memory ./memory main 2 project/code git/project /trusted/project/.git 67108864 https://github.com/owner/project.git
rustedduck --retain-blob memory ./memory 3 project/report objects/project /trusted/objects /trusted/retained 67108864
```

BLOB retention creates a hardlink in a separate protected external directory on the same filesystem and verifies its SHA-256. It is idempotent, including after the original directory entry is removed; the retained directory can be bound as a BLOB provider for verification. A hardlink shares the same inode, so immutable source content and trusted protected directories are required. No cross-filesystem copying, overwrite, automatic deletion or protection from in-place modification/disk failure. No BLOB bytes enter the database.

Build with `cargo build --features gitoxide` to enable the optional native Gitoxide provider (gix 0.91.0, SHA-1 and SHA-256, Rust >=1.95 for this feature). It reads loose/packed Git objects and resolves direct local refs without spawning Git. It checks declared object size before decoding and independently rehashes the decoded body. Gitoxide decodes object bodies in memory; the byte limit is not a bound on all intermediate pack decoding memory. Use `--verify-external ... gitoxide PATH MAX_BYTES` for native verification. Remote fetch and GC-root writes still use installed Git; the optional adapter is read-only. No network features are enabled for gix. Build and regression tests have not been executed in this environment.

## Native Git management and cross-filesystem retention

Build with `cargo build --features gitoxide` for local native object reads, CAS GC-root writes and local-mirror imports. Build with `cargo build --features gitoxide-network` for native HTTPS fetch using reqwest/rustls. The native commands `--sync-git-native`, `--sync-git-native-retained`, `--sync-git-native-remote`, and `--retain-git-native` take the same arguments as their executable-backed counterparts. Existing commands remain compatible. The optional Gitoxide provider implements the same GitVersionProvider interface; no changes to the MVC wire formats. Local-mirror import walks exact commit/tree/blob reachability, independently verifies identities, preserves raw serialized bytes (including signed commits), skips submodule gitlinks, and writes only into the destination Git repository. The uncompressed aggregate local-mirror byte limit and a one-million-object limit bound admitted objects. Native HTTPS fetch uses an exact staging ref, disables automatic tag fetching and URL rewriting, then verifies and retains the observed tip and removes the staging ref by CAS. HTTPS pack transfer/delta workspace is not bounded by the tip verification byte limit. Repository roots and configuration must be trusted; native HTTPS mode is intended for public repositories (interactive authentication and credential helpers are disabled). No push, checkout, remote ref writes or distributed atomicity.

BLOB retention now falls back on a cross-device error to a bounded streaming copy into a private temporary file in the protected destination directory. It verifies the SHA-256 before atomic no-replace publication via a destination-local hardlink and syncs the file and destination directory on Unix. Existing matching retained objects are idempotent and re-synced. Same-device retention still avoids duplication. Copies remain outside RustedDuck. A crash can leave an orphan temporary file; no automatic deletion is performed. Requires a destination filesystem supporting hardlinks. Source/destination directories must be trusted and immutable content must not be modified in place.

The preceding read-only/no-cross-device restrictions are superseded by these explicit commands. Rust compilation and regression execution remain unverified in this environment.

## Authenticated native HTTPS and network resource budgets

Native HTTPS synchronization accepts an optional username and token through trusted process environment variables `RD_GIT_HTTPS_USERNAME` and `RD_GIT_HTTPS_TOKEN` (both required together), or through `GitoxideProvider::with_https_credentials` for exactly one explicit HTTPS URL. Tokens never enter MVC, Git config, CLI argv, remote URLs, or the credential helper store. Store/erase callbacks never persist credentials; there are no external helper or prompt calls. Authentication is limited to the exact Git upload-pack endpoints; TLS verification is mandatory, HTTP redirects, proxies and arbitrary configured HTTP headers are disabled. The host must supply a trusted environment and repository. Use a scoped, read-only token; process environment and memory remain visible to sufficiently privileged host processes. This is username/password or PAT authentication, not an OAuth token acquisition/refresh service.

The native HTTPS backend shares a cumulative budget across HTTP headers, bodies and outgoing Git request bodies at the Gitoxide I/O boundary, including retries, and bounds the number of admitted requests. Defaults and optional environment overrides: `RD_GIT_TRANSFER_BYTES` = 536870912, `RD_GIT_DECODE_BYTES` = 67108864, `RD_GIT_MAX_REQUESTS` = 128, `RD_GIT_TIMEOUT_SECONDS` = 120. Values must be positive; timeout at most 86400 seconds. The Rust API exposes `GitNetworkLimits`. Gitoxide receives pack-entry/decode-workspace limits, one pack-indexing thread and disabled object/delta caches. Request timeouts use remaining wall-clock budget, and pack receiving receives a cooperative cancellation callback. Failure prevents the metadata publication; partially downloaded external Git objects or staging refs may remain. The byte limit counts admitted protocol bytes, not actual TLS wire traffic, library/socket read-ahead, or all HTTP framing; decode limits are not a process-wide RSS/disk bound. A cooperative deadline is not a hard CPU/process kill guarantee. For strict whole-process quotas use OS-level isolation. Existing executable-backed Git commands are unchanged. The earlier public-only HTTPS restriction is superseded for the native adapter. Added regression tests are not executed here; no live private HTTPS verification claimed.

## Linux hard-isolated native HTTPS worker

Build with `cargo build --features gitoxide-isolation` (Linux). `--sync-git-native-isolated-remote` takes the same arguments as `--sync-git-native-remote`. The parent keeps the database transaction; only the Git fetch, verification and retention run in a separate worker. A successful worker receipt supplies the exact immutable OID to the existing CAS publication; failure never publishes the metadata. Ordinary commands remain compatible and are not silently advertised as isolated.

Host prerequisites: a writable **delegated cgroup v2** subtree with memory, cpu and pids controllers enabled (set `RD_GIT_CGROUP_ROOT` to its absolute path under /sys/fs/cgroup), Linux Landlock ABI >=3, and a bare Git repository at the exact root of a dedicated writable ext4, XFS or tmpfs filesystem whose total reported capacity is no greater than the chosen disk budget. No bind subtree, nested mounts, alternate object store, linked worktree or symlinked core paths. The operator provisions and maintains the mount and delegation; RustedDuck never mounts filesystems or escalates privileges. The isolated mode fails closed when prerequisites cannot be established. The host must keep the mount topology, capacity, delegation and repository configuration stable; no claim of defense against a privileged host administrator.

Limits (positive integer environment values): `RD_GIT_OS_MEMORY_BYTES` 1073741824 (cgroup memory.max, no swap), `RD_GIT_OS_ADDRESS_BYTES` 4294967296 (RLIMIT_AS), `RD_GIT_OS_CPU_SECONDS` 120 (RLIMIT_CPU), `RD_GIT_OS_CPU_PERCENT` 100 (cgroup CPU quota), `RD_GIT_OS_PIDS` 32 (cgroup pids.max counts threads), `RD_GIT_OS_WALL_SECONDS` 180 (parent watchdog), and `RD_GIT_OS_DISK_BYTES` 4294967296 (total filesystem capacity plus RLIMIT_FSIZE). The worker disables core dumps and uses Landlock to deny execution and filesystem data writes outside the bound repository. The native HTTP and decode budgets continue to apply. The cgroup is killed on timeout and removed on completion when the kernel permits it. The parent does not belong to the limited worker cgroup. Credentials are passed only through the worker's whitelisted environment, not argv or database. No external Git process or shell is invoked by this worker. Reads outside the repository remain permitted for TLS roots/runtime; this is a resource and write-isolation boundary, not a general untrusted-code sandbox or a network egress firewall. Filesystem capacity bounds all files on the dedicated volume (not merely the size of one pack); a filled volume or killed worker may leave incomplete external Git objects or harmless staging refs. Metadata publication is separate and fails closed. Native fetch compilation and end-to-end privileged isolation tests have not been performed in the development environment.

## Worker startup and host validation

The isolated launcher now attaches the forked child to its delegated cgroup and installs hard RLIMITs **before exec**, using only system calls in the pre-exec callback. The worker confirms membership, limits and its parent-death signal rather than attaching itself. Parent death kills the child; inherited nonstandard descriptors are marked close-on-exec using Linux close_range(CLOEXEC). Kernels without these facilities reject startup. The launcher drains at most 127 bytes of worker receipt through a nonblocking pipe while supervising the wall deadline; excess output, invalid receipts and failure to kill residual cgroup processes reject publication. Cleanup after a killed worker is bounded; an uninterruptible kernel task can delay final cgroup removal until the kernel releases it. No claim that a process in uninterruptible sleep can be killed instantaneously.

Run the real local host probe before enabling isolated transfers:

```sh
cargo build --features gitoxide-isolation
RD_GIT_CGROUP_ROOT=/sys/fs/cgroup/your-delegated-subtree target/debug/rustedduck --check-git-isolation /your/bounded-bare-repository-mount
````

The probe uses the same launcher and worker restrictions, verifies actual cgroup membership and hard resource limits, tests successful creation/removal inside the repository mount and rejection of truncation/creation in a private temporary directory outside it. It makes no network request and publishes no metadata. It fails closed when delegation, close_range, Landlock or filesystem prerequisites are missing. Run the existing tests separately with `cargo test --all-targets --features gitoxide-isolation` on a host with a suitable Rust toolchain. This source change has not been compiled or run under the required host prerequisites.

## External version integration regressions

The executable-backed Git retention adapter rejects dangling symbolic refs before update-ref. Git's null-old-OID CAS alone can overwrite a dangling symbolic ref even with --no-deref (reproduced with Git 2.47.3). The managed namespace must still be protected from concurrent non-RustedDuck ref writers; a separate symbolic-ref check cannot express a single atomic symbolic-target CAS in older Git CLI versions. The native adapter uses exact-target reference transactions. Both reject symbolic tracking refs. Prepared synchronization now checks that the provider receipt has the requested storage, identity domain and commit kind before encoding a metadata mutation.

The local integration target `cargo test --test external_versioning` exercises real Git fixtures, CLI sync, stale-head rejection before fetching, no-op repeat, GC retention, durable WAL checkpoint/reopen, unified SQL historical comparisons and SHA-1/SHA-256 object identities. `cargo test --test external_versioning --features gitoxide` also exercises native local-mirror synchronization. No network service or credentials required. Git fixture creation requires installed Git with SHA-256 support. Rust execution of these new tests remains unverified on hosts without a toolchain; no CI is dispatched by these tests.

## External catalog consistency and checked merges

The typed pin API now rejects a pin whose identity domain contradicts a registered provider, or whose storage/kind/domain contradicts an existing Git tracking record. Registration checks existing metadata before publication (including older pins created before registration). Legacy unregistered pins remain supported and are counted separately. The normal single-pin path uses indexed snapshot lookups; registration and explicit audits scan bounded snapshot metadata. The checked knowledge merge (including JSON `merge`) validates the entire candidate external catalog before publishing or fast-forwarding, so independent branch edits cannot create contradictory provider/tracking/pin relations. Raw trusted `VersionStore::commit` and unchecked `merge` remain low-level escape hatches; they do not automatically enforce semantic invariants. The new read-only audit reports consistency and counts, not external availability or authorization:

```json
{"op":"audit_external_catalog","at":"4"}
```

Rust callers can use `audit_external_catalog(at,max_objects,max_bytes)`. JSON uses configured context/knowledge limits. The audit fails on malformed reserved records, unregistered tracked providers, mismatched registered domains and incompatible tracked pins. It includes all catalog record key/payload bytes in the budget. No external files are read, no payloads are duplicated, no schema migration is necessary. Added tests cover atomic rejection, legacy compatibility, incompatible three-way merge and malformed fast-forward. Build/test execution has not been verified here.
