# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
# Build rules for specie-indexer, the chain indexer that reuses the wallet daemon library.
# Optionally builds a PostgreSQL index store (SPECIE_INDEXER_POSTGRES, needs libpq), and
# registers the indexer, electrum and (with Postgres) store tests.

set(CMAKE_RUNTIME_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}")
set(CMAKE_ARCHIVE_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}")

option(SPECIE_INDEXER_POSTGRES
       "Build specie-indexer with the PostgresIndexStore (requires libpq)" OFF)
if(SPECIE_INDEXER_POSTGRES)
  find_program(PG_CONFIG pg_config)
  if(NOT PG_CONFIG)
    message(
      FATAL_ERROR
        "SPECIE_INDEXER_POSTGRES=ON but pg_config not found (install libpq / postgresql)"
    )
  endif()
  execute_process(
    COMMAND ${PG_CONFIG} --includedir
    OUTPUT_VARIABLE PG_INCLUDEDIR
    OUTPUT_STRIP_TRAILING_WHITESPACE)
  execute_process(
    COMMAND ${PG_CONFIG} --libdir
    OUTPUT_VARIABLE PG_LIBDIR
    OUTPUT_STRIP_TRAILING_WHITESPACE)
  find_library(
    PG_LIBPQ
    NAMES pq libpq
    HINTS ${PG_LIBDIR} REQUIRED)
  message(
    STATUS
      "specie-indexer: PostgresIndexStore ON (include=${PG_INCLUDEDIR} lib=${PG_LIBPQ})"
  )
endif()

set(INDEXER_SRCS ${CMAKE_CURRENT_SOURCE_DIR}/src/main.cpp)
if(SPECIE_INDEXER_POSTGRES)
  list(APPEND INDEXER_SRCS
       ${CMAKE_CURRENT_SOURCE_DIR}/src/postgres_index_store.cpp)
endif()
add_executable(specie-indexer ${INDEXER_SRCS})
target_include_directories(specie-indexer
                           PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/src)
target_link_libraries(specie-indexer PRIVATE specie_walletd)
target_compile_options(specie-indexer PRIVATE -Wall -Wextra -UNDEBUG)
if(SPECIE_INDEXER_POSTGRES)
  target_compile_definitions(specie-indexer PRIVATE SPECIE_INDEXER_POSTGRES)
  target_include_directories(specie-indexer PRIVATE ${PG_INCLUDEDIR})
  target_link_libraries(specie-indexer PRIVATE ${PG_LIBPQ})
endif()

if(BUILD_TESTING)
  add_executable(indexer_test ${CMAKE_CURRENT_SOURCE_DIR}/test/indexer_test.cpp)
  target_include_directories(
    indexer_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/src
                         ${CMAKE_CURRENT_SOURCE_DIR}/../core/test)
  target_link_libraries(indexer_test PRIVATE specie_mocks)
  target_compile_options(indexer_test PRIVATE -Wall -Wextra -UNDEBUG)
  add_test(NAME indexer_test COMMAND indexer_test)

  add_executable(
    electrum_test
    ${CMAKE_CURRENT_SOURCE_DIR}/test/electrum_test.cpp
    ${CMAKE_SOURCE_DIR}/node/src/bitcoin_shell/univalue/lib/univalue.cpp
    ${CMAKE_SOURCE_DIR}/node/src/bitcoin_shell/univalue/lib/univalue_get.cpp
    ${CMAKE_SOURCE_DIR}/node/src/bitcoin_shell/univalue/lib/univalue_read.cpp
    ${CMAKE_SOURCE_DIR}/node/src/bitcoin_shell/univalue/lib/univalue_write.cpp)
  target_include_directories(
    electrum_test
    PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/src
            ${CMAKE_CURRENT_SOURCE_DIR}/../core/test
            ${CMAKE_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include)
  target_link_libraries(electrum_test PRIVATE specie_mocks)
  target_compile_options(electrum_test PRIVATE -Wall -Wextra -UNDEBUG)
  add_test(NAME electrum_test COMMAND electrum_test)

  foreach(_t indexer_test electrum_test)
    if(TEST ${_t})
      set_tests_properties(${_t} PROPERTIES RESOURCE_LOCK live_daemon)
    endif()
  endforeach()

  if(SPECIE_INDEXER_POSTGRES)
    add_executable(
      pg_index_store_test
      ${CMAKE_CURRENT_SOURCE_DIR}/test/pg_index_store_test.cpp
      ${CMAKE_CURRENT_SOURCE_DIR}/src/postgres_index_store.cpp)
    target_include_directories(
      pg_index_store_test
      PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/src
              ${CMAKE_CURRENT_SOURCE_DIR}/../core/test ${PG_INCLUDEDIR})
    target_link_libraries(pg_index_store_test PRIVATE specie_mocks ${PG_LIBPQ})
    target_compile_definitions(pg_index_store_test
                               PRIVATE SPECIE_INDEXER_POSTGRES)
    target_compile_options(pg_index_store_test PRIVATE -Wall -Wextra -UNDEBUG)
    add_test(NAME pg_index_store_test COMMAND pg_index_store_test)
    set_tests_properties(pg_index_store_test PROPERTIES SKIP_RETURN_CODE 77)
  endif()
endif()

if(TARGET check-fast)
  specie_register_test_targets()
endif()
