#ifndef RUSTEDDUCK_ARROW_H
#define RUSTEDDUCK_ARROW_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif

/* Include the standard Arrow C Stream Interface header to allocate
 * an ArrowArrayStream. The descriptor ABI is Apache Arrow, while these
 * entry points and integer connection handles are RustedDuck-specific.
 * Requires the Rust library to be built with feature arrow-ffi.
 */
struct ArrowArrayStream;
int32_t rd_arrow_query(uint64_t connection, const uint8_t *sql, size_t sql_len,
                       struct ArrowArrayStream *out);
int32_t rd_arrow_query_stream(uint64_t connection, const uint8_t *sql, size_t sql_len,
                              struct ArrowArrayStream *out);
/* Uses the bound values on a native prepared statement handle. */
int32_t rd_execute_prepared_arrow_stream(uint64_t statement, struct ArrowArrayStream *out);
int32_t rd_arrow_table(uint64_t connection, const uint8_t *schema, size_t schema_len,
                       const uint8_t *table, size_t table_len, struct ArrowArrayStream *out);
/* Import takes ownership of a live descriptor: mode 0 CREATE, 1 APPEND.
 * The moved-from descriptor is released even when native import fails.
 */
int32_t rd_arrow_import(uint64_t connection, const uint8_t *schema, size_t schema_len,
                        const uint8_t *table, size_t table_len, uint32_t mode,
                        struct ArrowArrayStream *stream, uint64_t *rows);
int32_t rd_arrow_register(uint64_t connection, const uint8_t *name, size_t name_len,
                          struct ArrowArrayStream *stream, uint64_t *rows);
int32_t rd_arrow_register_lazy(uint64_t connection, const uint8_t *name, size_t name_len,
                               struct ArrowArrayStream *stream);
/* IPC registration copies immutable bytes, not foreign pointers. */
int32_t rd_arrow_register_ipc(uint64_t connection, const uint8_t *name, size_t name_len,
                              const uint8_t *bytes, size_t byte_len);
int32_t rd_arrow_unregister(uint64_t connection, const uint8_t *name, size_t name_len);

/* The consumer releases successful output descriptors through their
 * release callback. Streamed readers own independent source snapshots;
 * iteration errors are reported through the standard get_last_error.
 */
#ifdef __cplusplus
}
#endif
#endif
