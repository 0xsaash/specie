# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
# Build file for wallet core: the static `walletcore` library (signer, vault, key management,
# transaction building, recovery) and its test executables.
# Works standalone or as a subdirectory of the main build. Tests run with a fast at-rest KDF and
# a build-tree XMSS key cache; e2e, key manager, recovery scan and tx signing tests carry the `slow` label.

set(CMAKE_RUNTIME_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}")
set(CMAKE_ARCHIVE_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}")

cmake_minimum_required(VERSION 3.22)
if(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)
  project(SpecieWalletCore LANGUAGES C CXX)
  option(BUILD_TESTING "Build and register wallet core tests" ON)
  if(BUILD_TESTING)
    enable_testing()
  endif()
endif()

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
if(NOT CMAKE_BUILD_TYPE)
  set(CMAKE_BUILD_TYPE Debug)
endif()
add_compile_options(-Wall -Wextra)

if(NOT TARGET PkgConfig::SODIUM)
  find_package(PkgConfig REQUIRED)
  pkg_check_modules(SODIUM REQUIRED IMPORTED_TARGET libsodium)
endif()

if(NOT TARGET utf8proc)
  set(UTF8PROC_DIR ${CMAKE_CURRENT_SOURCE_DIR}/../third_party/utf8proc)
  add_library(utf8proc STATIC ${UTF8PROC_DIR}/utf8proc.c)
  target_include_directories(utf8proc PUBLIC ${UTF8PROC_DIR})
  target_compile_definitions(utf8proc PUBLIC UTF8PROC_STATIC)
  target_compile_options(utf8proc PRIVATE -w)
endif()

add_library(
  walletcore STATIC
  src/sha256.cpp
  src/atomic_file.cpp
  src/bip39.cpp
  src/bip39_wordlist.cpp
  src/signer.cpp
  src/binding.cpp
  src/binding_merge.cpp
  src/binding_sign.cpp
  src/delegated_budget.cpp
  src/recovery_journal.cpp
  src/recovery_sign.cpp
  src/binding_store.cpp
  src/leaf_cursor.cpp
  src/xmss_tree.cpp
  src/vault.cpp
  src/coin_tracker.cpp
  src/wallet_mac.cpp
  src/highwater.cpp
  src/salt_source.cpp
  src/tx_builder.cpp
  src/consolidation.cpp
  src/key_manager_store.cpp
  src/key_manager.cpp
  src/tx_sign.cpp
  src/address.cpp
  src/kdf_derive.cpp
  src/sweep.cpp
  src/recovery_leaves.cpp
  src/recovery.cpp
  src/keychain_manifest.cpp
  src/at_rest.cpp)
target_include_directories(walletcore PUBLIC include)
target_link_libraries(walletcore PUBLIC PkgConfig::SODIUM utf8proc)

if(BUILD_TESTING)
  add_library(specie_mocks STATIC mock/mock_abi.cpp mock/mock_chain_client.cpp
                                  mock/mock_tx_digest.cpp)
  target_include_directories(specie_mocks PUBLIC include mock)
  target_link_libraries(specie_mocks PUBLIC walletcore)

  set(WALLET_TESTS
      sha256_test
      abi_test
      consts_test
      coin_tracker_test
      bip39_test
      binding_test
      binding_crash_test
      binding_store_test
      delegated_budget_test
      replay_codec_test
      vault_test
      tx_bind_test
      tx_builder_test
      consolidation_test
      key_manager_test
      tx_sign_test
      e2e_test
      sweep_test
      address_test
      manifest_test
      at_rest_test
      recovery_scan_test
      leaf_cursor_test
      leaf_bands_test
      recovery_sign_test
      highwater_test
      wallet_mac_test
      atomic_file_test
      chain_client_test)
  foreach(t ${WALLET_TESTS})
    add_executable(${t} test/${t}.cpp)
    target_include_directories(${t} PRIVATE test mock)
    if(APPLE)
      target_link_libraries(${t} PRIVATE specie_mocks walletcore)
    else()
      target_link_libraries(${t} PRIVATE -Wl,--start-group specie_mocks
                                         walletcore -Wl,--end-group)
    endif()
    add_test(NAME ${t} COMMAND ${t})
    set_tests_properties(${t} PROPERTIES ENVIRONMENT
                                         "SPECIE_AT_REST_FAST_KDF=1;SPECIE_TEST_TREE_CACHE=${CMAKE_BINARY_DIR}/test-tree-cache")
  endforeach()

  foreach(t e2e_test key_manager_test recovery_scan_test tx_sign_test)
    if(TARGET ${t})
      set_tests_properties(${t} PROPERTIES LABELS "slow")
    endif()
  endforeach()

  target_include_directories(consts_test PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/../../node")
  target_compile_definitions(
    consts_test
    PRIVATE
      CONFORMANCE_JSON="${CMAKE_CURRENT_SOURCE_DIR}/../../conformance/consensus_constants.json"
      FEE_MODEL_KATS="${CMAKE_CURRENT_SOURCE_DIR}/../../conformance/fee_model_kats.json"
  )

  set(SPECIE_WALLET_KATS
      "${CMAKE_CURRENT_SOURCE_DIR}/../../conformance/wallet_kats.json"
      CACHE
        FILEPATH
        "Wallet conformance vectors"
  )
  if(EXISTS "${SPECIE_WALLET_KATS}")
    target_compile_definitions(
      replay_codec_test PRIVATE SPECIE_WALLET_KATS="${SPECIE_WALLET_KATS}")
  endif()
endif()

if(TARGET check-fast)
  specie_register_test_targets()
endif()
