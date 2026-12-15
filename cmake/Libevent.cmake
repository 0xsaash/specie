# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
# Builds the vendored libevent as a static library for the node.
# Disables TLS backends, tests, samples and benchmarks, keeps thread support, and exposes the
# result as the specie_libevent interface target.

set(EVENT__DISABLE_OPENSSL
    ON
    CACHE BOOL "" FORCE)
set(EVENT__DISABLE_MBEDTLS
    ON
    CACHE BOOL "" FORCE)
set(EVENT__DISABLE_BENCHMARK
    ON
    CACHE BOOL "" FORCE)
set(EVENT__DISABLE_TESTS
    ON
    CACHE BOOL "" FORCE)
set(EVENT__DISABLE_REGRESS
    ON
    CACHE BOOL "" FORCE)
set(EVENT__DISABLE_SAMPLES
    ON
    CACHE BOOL "" FORCE)
set(EVENT__LIBRARY_TYPE
    STATIC
    CACHE STRING "" FORCE)
set(EVENT__DISABLE_THREAD_SUPPORT
    OFF
    CACHE BOOL "" FORCE)

function(specie_add_libevent)
  set(CMAKE_POLICY_VERSION_MINIMUM 3.5)
  set(CMAKE_ARCHIVE_OUTPUT_DIRECTORY
      "${PROJECT_BINARY_DIR}/node/third_party/libevent/lib")
  set(CMAKE_LIBRARY_OUTPUT_DIRECTORY
      "${PROJECT_BINARY_DIR}/node/third_party/libevent/lib")
  add_subdirectory(
    "${PROJECT_SOURCE_DIR}/node/third_party/libevent"
    "${PROJECT_BINARY_DIR}/node/third_party/libevent" EXCLUDE_FROM_ALL)
endfunction()
specie_add_libevent()

if(NOT TARGET specie_libevent)
  add_library(specie_libevent INTERFACE)
  target_link_libraries(specie_libevent INTERFACE event_core_static
                                                  event_extra_static)
  if(TARGET event_pthreads_static)
    target_link_libraries(specie_libevent INTERFACE event_pthreads_static)
  endif()
endif()
