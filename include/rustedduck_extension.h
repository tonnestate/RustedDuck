/* RustedDuck native extension ABI v1. This is NOT duckdb_extension.h.
 * All handles and buffer conventions follow the rd_* C client ABI.
 * Do not change the order, type or meaning of v1 fields. */
#ifndef RUSTEDDUCK_EXTENSION_H
#define RUSTEDDUCK_EXTENSION_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif

#define RD_EXTENSION_ABI_V1 1u
#define RD_EXTENSION_OK 0
#define RD_EXTENSION_ERROR 1

typedef struct rd_extension_api_v1 {
    uint32_t abi_version;
    size_t struct_size;
    size_t (*last_error)(uint8_t *dst, size_t cap);
    int32_t (*execute)(uint64_t connection, const uint8_t *sql, size_t len, uint64_t *result);
    int32_t (*execute_typed)(uint64_t connection, const uint8_t *sql, size_t len, uint64_t *result);
    int32_t (*result_close)(uint64_t result);
    int32_t (*result_info)(uint64_t result, uint32_t *kind, uint64_t *rows, uint64_t *columns, uint64_t *affected);
    int32_t (*column_name)(uint64_t result, size_t column, uint8_t *dst, size_t cap, size_t *needed);
    int32_t (*column_type)(uint64_t result, size_t column, uint8_t *dst, size_t cap, size_t *needed);
    int32_t (*cell)(uint64_t result, size_t row, size_t column, uint32_t *kind, uint8_t *dst, size_t cap, size_t *needed);
    int32_t (*prepare)(uint64_t connection, const uint8_t *sql, size_t len, uint64_t *statement);
    int32_t (*statement_close)(uint64_t statement);
    int32_t (*parameter_count)(uint64_t statement, size_t *out);
    int32_t (*parameter_name)(uint64_t statement, size_t index, uint8_t *dst, size_t cap, size_t *needed);
    int32_t (*bind)(uint64_t statement, size_t index, uint32_t kind, const uint8_t *data, size_t len);
    int32_t (*clear_bindings)(uint64_t statement);
    int32_t (*execute_prepared)(uint64_t statement, uint64_t *result);
    int32_t (*execute_prepared_typed)(uint64_t statement, uint64_t *result);
    int32_t (*begin)(uint64_t connection);
    int32_t (*commit)(uint64_t connection);
    int32_t (*rollback)(uint64_t connection);
    int32_t (*transaction_state)(uint64_t connection, uint32_t *state);
    int32_t (*catalog)(uint64_t connection, uint32_t kind, const uint8_t *filter, size_t len, uint64_t *result);
} rd_extension_api_v1;

/* Host exports; NULL means unsupported version or structure size. */
const rd_extension_api_v1 *rd_extension_get_api(uint32_t version, size_t minimum_size);
int32_t rd_native_extension_load_v1(uint64_t connection, const uint8_t *path, size_t len);

/* A native extension exports this function. The connection is borrowed
 * for initialization; do not close it or assume it survives the caller.
 * Release each result and statement you create. The function table remains
 * valid for the process lifetime. No implicit transaction is provided. */
#if defined(_WIN32)
#define RD_EXTENSION_EXPORT __declspec(dllexport)
#elif defined(__GNUC__) || defined(__clang__)
#define RD_EXTENSION_EXPORT __attribute__((visibility("default")))
#else
#define RD_EXTENSION_EXPORT
#endif
RD_EXTENSION_EXPORT int32_t rd_extension_init_v1(const rd_extension_api_v1 *api, uint64_t connection);

#ifdef __cplusplus
}
#endif
#endif
