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

References are ordinary typed Source records named `external-ref:v1:<name>`; the existing exact interned storage, Merkle snapshots, branch diffs, merge, replication and archive/WAL paths apply to metadata without changing their wire format. The existing knowledge SQL projection can list these source records and optionally expose their canonical metadata BLOBs. The ordinary source-object API is not an authorization boundary; callers may write source records, and readers must validate their encoding. A dedicated typed SQL projection, provider configuration, Gitoxide transport, object-existence/content verification, provider retention and external update coordination are future work. A pin is not evidence that the object exists, is retained, or is authorized. No benchmark or build-validation claim is made.
