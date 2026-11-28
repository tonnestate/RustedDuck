# Compatibility contract

RustedDuck is a ground-up Rust database engine with DuckDB and MariaDB as equal compatibility targets. The native mathematical execution core is shared. The two compatibility surfaces are not aliases for a single SQL dialect.

## Public surfaces

| Area | DuckDB target | MariaDB target |
| --- | --- | --- |
| Access | Embedded library, CLI, compatible C API and language bindings | Client/server wire protocol, CLI and existing drivers |
| SQL | DuckDB syntax, functions, types and observable behavior | MariaDB syntax, functions, types, SQL modes and observable behavior |
| Workload | Analytical SQL and external file scans | Transactional SQL and analytics |
| Transactions | DuckDB-visible isolation and conflict behavior | MariaDB-visible transaction isolation, locks, autocommit and concurrency |
| Data | Arrow, Parquet, CSV and DuckDB file interoperability | Logical import/export, schema and migration interoperability |
| Advanced interfaces | Extensions and ABI are distinct obligations | Stored routines, triggers, privileges, metadata, replication and storage-engine APIs are distinct obligations |

Target versions must be pinned before claiming compatibility. Binary compatibility, physical file compatibility and logical SQL compatibility are independent claims. In particular, reading and writing existing DuckDB files and importing native MariaDB storage files require dedicated format implementations; neither format is mandated for the native RustedDuck store.

## Architecture

Dialect-aware parsing and binding -> typed semantic IR -> exact mathematical transformations -> physical planner -> native Rust execution -> shared storage and transaction core.

The semantic IR must retain distinctions in NULL and three-valued logic, bag multiplicity, collations, implicit conversion, signedness, decimal precision, temporal semantics, overflow, evaluation errors, volatility and observable ordering. Rewrite rules require preconditions and must not silently change these behaviors. Dialect-specific functionality can be lowered only when its semantics are preserved. Unsupported functionality must fail explicitly.

MariaDB compatibility additionally requires authenticated network sessions, prepared statements and their binary protocol, metadata, error codes, transaction boundaries and safe concurrent access. DuckDB's embedded entry point must not require a separate server. Native storage should support analytical scans and transactional access without maintaining duplicate databases by default. Storage layout and transaction algorithms remain design work.

## pgRust reference and component reuse

- [pgRust source](https://github.com/malisper/pgrust)
- [pgRust releases](https://github.com/malisper/pgrust/releases)
- [pgRust NOTICE](https://github.com/malisper/pgrust/blob/main/NOTICE)

Candidate mechanisms: Gravity's compiled push-based execution, direct native JIT code generation, TPDE, columnar execution, memory budgeting and parallel scheduling. These are candidates, not existing RustedDuck features or measured speedups. PostgreSQL-specific assumptions must not be inherited into either compatibility surface.

pgRust is AGPL-3.0. Its NOTICE identifies individually licensed third-party components, including TPDE-derived code under Apache-2.0 WITH LLVM-exception. Exact file-level provenance, headers, modifications, transitive dependencies and license compatibility must be established before copying or linking code. RustedDuck's project license has not been selected. Do not copy AGPL-covered code or adopt a project-wide license implicitly; obtain the owner's license decision first. Independent implementations of mathematical and architectural ideas may proceed.

## Existing related work

- [MariaDB DuckDB project](https://mariadb.org/projects/mariadb-duckdb/)
- [MariaDB DuckDB engine](https://github.com/MariaDB/duckdb-engine)
- [Known dialect incompatibilities](https://github.com/MariaDB/duckdb-engine/blob/main/docs/mariadb-duckdb-incompatibilities.md)
- [MariaDB client/server protocol](https://mariadb.com/docs/server/reference/clientserver-protocol)
- [DuckDB documentation](https://duckdb.org/docs/)

The MariaDB DuckDB engine is a useful reference for dialect differences and interoperability, not the intended RustedDuck runtime architecture. Do not embed either database as a substitute for building the new native core.

## Status

Only the initial sparse semiring kernel exists. No SQL parser, client protocol, persistent storage, transaction manager, JIT or compatibility adapter is claimed implemented here. No benchmark or test execution is authorized by this documentation change.
