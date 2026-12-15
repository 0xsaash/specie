# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
# Builds the vendored libsecp256k1 as a static library for the node.
# Enables the ellswift, extrakeys, schnorrsig and recovery modules; disables ECDH, MuSig, tests,
# benchmarks, examples and installation.

enable_language(C)

function(specie_add_secp256k1)
  set(BUILD_SHARED_LIBS OFF)
  set(SECP256K1_DISABLE_SHARED
      ON
      CACHE BOOL "" FORCE)
  set(SECP256K1_INSTALL
      OFF
      CACHE BOOL "" FORCE)
  set(SECP256K1_ENABLE_API_VISIBILITY_ATTRIBUTES
      OFF
      CACHE BOOL "" FORCE)
  set(SECP256K1_BUILD_BENCHMARK
      OFF
      CACHE BOOL "" FORCE)
  set(SECP256K1_BUILD_TESTS
      OFF
      CACHE BOOL "" FORCE)
  set(SECP256K1_BUILD_EXHAUSTIVE_TESTS
      OFF
      CACHE BOOL "" FORCE)
  set(SECP256K1_BUILD_CTIME_TESTS
      OFF
      CACHE BOOL "" FORCE)
  set(SECP256K1_BUILD_EXAMPLES
      OFF
      CACHE BOOL "" FORCE)
  set(SECP256K1_ENABLE_MODULE_ELLSWIFT
      ON
      CACHE BOOL "" FORCE)
  set(SECP256K1_ENABLE_MODULE_EXTRAKEYS
      ON
      CACHE BOOL "" FORCE)
  set(SECP256K1_ENABLE_MODULE_SCHNORRSIG
      ON
      CACHE BOOL "" FORCE)
  set(SECP256K1_ENABLE_MODULE_RECOVERY
      ON
      CACHE BOOL "" FORCE)
  set(SECP256K1_ENABLE_MODULE_ECDH
      OFF
      CACHE BOOL "" FORCE)
  set(SECP256K1_ENABLE_MODULE_MUSIG
      OFF
      CACHE BOOL "" FORCE)

  add_subdirectory(
    "${PROJECT_SOURCE_DIR}/node/third_party/secp256k1"
    "${PROJECT_BINARY_DIR}/node/third_party/secp256k1" EXCLUDE_FROM_ALL)
endfunction()
specie_add_secp256k1()
