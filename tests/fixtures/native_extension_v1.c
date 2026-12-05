/* Trusted native extension fixture. No dependency on libduckdb or
 * direct RustedDuck client symbols; the host table is the only interface. */
#include "rustedduck_extension.h"
#include <string.h>

RD_EXTENSION_EXPORT int32_t rd_extension_init_v1(const rd_extension_api_v1 *api, uint64_t connection) {
    if (!api || api->abi_version != RD_EXTENSION_ABI_V1 || api->struct_size < sizeof(*api)) {
        return RD_EXTENSION_ERROR;
    }
    const char sql[] = "CREATE TABLE IF NOT EXISTS extension_fixture (id INTEGER)";
    uint64_t result = 0;
    int32_t status = api->execute(connection, (const uint8_t *)sql, strlen(sql), &result);
    if (status != RD_EXTENSION_OK) {
        return status;
    }
    return api->result_close(result);
}
