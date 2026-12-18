# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
# Build and test registration for the node test suite.
# Defines the unit, integration, crash-injection and known-answer test executables, the
# crash-injection variants of the storage, ledger and chainstate libraries, and the opt-in
# benchmark targets (excluded from the default build), and registers them with CTest and
# the check-fast target. Tests without an explicit working directory run from the build root.

# Node-only fee tests exercise congestion with a small payload. The fixture
# executable has no fold backend and is built only with the node tests.
add_executable(specied_fee_fixture ${PROJECT_SOURCE_DIR}/node/src/main.cpp
                                  ${PROJECT_SOURCE_DIR}/node/src/node/init.cpp)
target_compile_definitions(specied_fee_fixture PRIVATE SPECIE_FEE_TEST_NODE)
target_compile_options(specied_fee_fixture PRIVATE -UNDEBUG -w)
target_link_libraries(specied_fee_fixture PRIVATE specie_rpc)

set_source_files_properties(
  ${PROJECT_SOURCE_DIR}/node/src/chainstate/body_store.cpp
  ${PROJECT_SOURCE_DIR}/node/src/chainstate/flatfile.cpp
  PROPERTIES COMPILE_OPTIONS "-UNDEBUG;-w")

add_library(specie_chainstate_inject STATIC ${SPECIE_CHAINSTATE_SRC})
target_include_directories(
  specie_chainstate_inject
  PUBLIC ${PROJECT_SOURCE_DIR}/node/src
         ${PROJECT_SOURCE_DIR}/node/src/chainstate
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include)
target_compile_definitions(specie_chainstate_inject PRIVATE SPECIE_CRASH_INJECT)
target_link_libraries(
  specie_chainstate_inject
  PUBLIC bitcoin_shell specie_consensus specie_storage_inject
         specie_ledger_inject specie_tx specie_sync)

add_library(specie_storage_inject STATIC ${SPECIE_STORAGE_SRC})
target_include_directories(
  specie_storage_inject
  PUBLIC ${PROJECT_SOURCE_DIR}/node/src
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
         ${BS_GEN})
target_link_libraries(specie_storage_inject PUBLIC bitcoin_shell)
target_compile_definitions(specie_storage_inject
                           PRIVATE DISABLE_OPTIMIZED_SHA256 SPECIE_CRASH_INJECT)
target_compile_options(specie_storage_inject PRIVATE -w -UNDEBUG)

add_library(specie_ledger_inject STATIC ${SPECIE_LEDGER_SRC})
target_include_directories(
  specie_ledger_inject
  PUBLIC ${PROJECT_SOURCE_DIR}/node/src
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
         ${BS_GEN})
target_link_libraries(specie_ledger_inject
                      PUBLIC bitcoin_shell specie_storage_inject specie_tx)
target_compile_definitions(specie_ledger_inject PRIVATE SPECIE_CRASH_INJECT)
target_compile_options(specie_ledger_inject PRIVATE -w -UNDEBUG)

add_executable(net_linkcheck
               ${PROJECT_SOURCE_DIR}/node/test/integration/net_linkcheck.cpp)
target_link_libraries(net_linkcheck PRIVATE specie_net specie_chainstate)
target_compile_options(net_linkcheck PRIVATE -UNDEBUG -w)

add_executable(peer_stack_test
               ${PROJECT_SOURCE_DIR}/node/test/integration/peer_stack_test.cpp)
target_include_directories(
  peer_stack_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src/p2p/shim
          ${PROJECT_SOURCE_DIR}/node/src/p2p
          ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/chainstate
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
          ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
          ${PROJECT_SOURCE_DIR}/node/third_party/libevent/include
          ${CMAKE_BINARY_DIR}/node/third_party/libevent/include)
target_link_libraries(peer_stack_test PRIVATE specie_peerstack)
target_compile_options(peer_stack_test PRIVATE -UNDEBUG -w)

add_executable(tx_relay_test
               ${PROJECT_SOURCE_DIR}/node/test/integration/tx_relay_test.cpp)
target_include_directories(
  tx_relay_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src/p2p/shim
          ${PROJECT_SOURCE_DIR}/node/src/p2p
          ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/chainstate
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
          ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
          ${PROJECT_SOURCE_DIR}/node/third_party/libevent/include
          ${CMAKE_BINARY_DIR}/node/third_party/libevent/include)
target_link_libraries(tx_relay_test PRIVATE specie_peerstack specie_chainstate)
target_compile_options(tx_relay_test PRIVATE -UNDEBUG -w)
add_test(
  NAME tx_relay_test
  COMMAND tx_relay_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})

add_executable(
  peer_connection_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/peer_connection_test.cpp)
target_include_directories(
  peer_connection_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src/p2p/shim
          ${PROJECT_SOURCE_DIR}/node/src/p2p
          ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/chainstate
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
          ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
          ${PROJECT_SOURCE_DIR}/node/third_party/libevent/include
          ${CMAKE_BINARY_DIR}/node/third_party/libevent/include)
target_link_libraries(peer_connection_test PRIVATE specie_peerstack)
target_compile_options(peer_connection_test PRIVATE -UNDEBUG -w)

add_executable(
  pow_global_restore_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/pow_global_restore_test.cpp)
target_include_directories(
  pow_global_restore_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src/p2p/shim
          ${PROJECT_SOURCE_DIR}/node/src/p2p
          ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/chainstate
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
          ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
          ${PROJECT_SOURCE_DIR}/node/third_party/libevent/include
          ${CMAKE_BINARY_DIR}/node/third_party/libevent/include)
target_link_libraries(pow_global_restore_test PRIVATE specie_peerstack)
target_compile_options(pow_global_restore_test PRIVATE -UNDEBUG -w)
add_test(
  NAME pow_global_restore_test
  COMMAND pow_global_restore_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})

add_executable(
  blockchecked_peer_penalty_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/blockchecked_peer_penalty_test.cpp
  ${PROJECT_SOURCE_DIR}/node/test/util/net.cpp)
target_include_directories(
  blockchecked_peer_penalty_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src/p2p/shim
          ${PROJECT_SOURCE_DIR}/node/src/p2p
          ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/chainstate
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
          ${BS_GEN}
          ${CMAKE_SOURCE_DIR}
          ${PROJECT_SOURCE_DIR}/node/test
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
          ${PROJECT_SOURCE_DIR}/node/third_party/libevent/include
          ${CMAKE_BINARY_DIR}/node/third_party/libevent/include)
target_link_libraries(blockchecked_peer_penalty_test PRIVATE specie_peerstack)
target_compile_options(blockchecked_peer_penalty_test PRIVATE -UNDEBUG -w)
add_test(
  NAME blockchecked_peer_penalty_test
  COMMAND blockchecked_peer_penalty_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})

add_executable(
  blockchecked_outcomes_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/blockchecked_outcomes_test.cpp
  ${PROJECT_SOURCE_DIR}/node/test/util/net.cpp)
target_include_directories(
  blockchecked_outcomes_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src/p2p/shim
          ${PROJECT_SOURCE_DIR}/node/src/p2p
          ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/chainstate
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
          ${BS_GEN}
          ${CMAKE_SOURCE_DIR}
          ${PROJECT_SOURCE_DIR}/node/test
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
          ${PROJECT_SOURCE_DIR}/node/third_party/libevent/include
          ${CMAKE_BINARY_DIR}/node/third_party/libevent/include)
target_link_libraries(blockchecked_outcomes_test PRIVATE specie_peerstack)
target_compile_options(blockchecked_outcomes_test PRIVATE -UNDEBUG -w)
add_test(
  NAME blockchecked_outcomes_test
  COMMAND blockchecked_outcomes_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})

add_executable(
  tx_relay_penalty_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/tx_relay_penalty_test.cpp
  ${PROJECT_SOURCE_DIR}/node/test/util/net.cpp)
target_include_directories(
  tx_relay_penalty_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src/p2p/shim
          ${PROJECT_SOURCE_DIR}/node/src/p2p
          ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/chainstate
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
          ${BS_GEN}
          ${CMAKE_SOURCE_DIR}
          ${PROJECT_SOURCE_DIR}/node/test
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
          ${PROJECT_SOURCE_DIR}/node/third_party/libevent/include
          ${CMAKE_BINARY_DIR}/node/third_party/libevent/include)
target_link_libraries(tx_relay_penalty_test PRIVATE specie_peerstack
                                                    specie_chainstate)
target_compile_options(tx_relay_penalty_test PRIVATE -UNDEBUG -w)
add_test(
  NAME tx_relay_penalty_test
  COMMAND tx_relay_penalty_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})

add_executable(
  aggproof_failed_rounds_net_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/aggproof_failed_rounds_net_test.cpp
  ${PROJECT_SOURCE_DIR}/node/test/util/net.cpp)
target_include_directories(
  aggproof_failed_rounds_net_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src/p2p/shim
          ${PROJECT_SOURCE_DIR}/node/src/p2p
          ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/chainstate
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
          ${BS_GEN}
          ${CMAKE_SOURCE_DIR}
          ${PROJECT_SOURCE_DIR}/node/test
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
          ${PROJECT_SOURCE_DIR}/node/third_party/libevent/include
          ${CMAKE_BINARY_DIR}/node/third_party/libevent/include)
target_link_libraries(aggproof_failed_rounds_net_test PRIVATE specie_peerstack
                                                              specie_chainstate)
target_compile_options(aggproof_failed_rounds_net_test PRIVATE -UNDEBUG -w)
add_test(
  NAME aggproof_failed_rounds_net_test
  COMMAND aggproof_failed_rounds_net_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})

add_executable(specie_node_run
               ${PROJECT_SOURCE_DIR}/node/src/node/node_run_main.cpp)
target_include_directories(
  specie_node_run
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src/p2p/shim
          ${PROJECT_SOURCE_DIR}/node/src/p2p
          ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/chainstate
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
          ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
          ${PROJECT_SOURCE_DIR}/node/third_party/libevent/include
          ${CMAKE_BINARY_DIR}/node/third_party/libevent/include)
target_link_libraries(specie_node_run PRIVATE specie_peerstack)
target_compile_options(specie_node_run PRIVATE -UNDEBUG -w)

add_executable(
  peer_2proc_sync_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/peer_2proc_sync_test.cpp)
add_dependencies(peer_2proc_sync_test specie_node_run)
target_compile_definitions(peer_2proc_sync_test
                           PRIVATE RUNNER_PATH="$<TARGET_FILE:specie_node_run>")
target_compile_options(peer_2proc_sync_test PRIVATE -w)

add_executable(
  peer_2proc_txreorg_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/peer_2proc_txreorg_test.cpp)
add_dependencies(peer_2proc_txreorg_test specie_node_run)
target_include_directories(
  peer_2proc_txreorg_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/test)
target_link_libraries(peer_2proc_txreorg_test PRIVATE specie_chainstate)
target_compile_definitions(peer_2proc_txreorg_test
                           PRIVATE RUNNER_PATH="$<TARGET_FILE:specie_node_run>")
target_compile_options(peer_2proc_txreorg_test PRIVATE -UNDEBUG -w)
add_test(
  NAME peer_2proc_txreorg_test
  COMMAND peer_2proc_txreorg_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})

add_executable(peer_reorg_test
               ${PROJECT_SOURCE_DIR}/node/test/integration/peer_reorg_test.cpp)
add_dependencies(peer_reorg_test specie_node_run)
target_compile_definitions(peer_reorg_test
                           PRIVATE RUNNER_PATH="$<TARGET_FILE:specie_node_run>")
target_compile_options(peer_reorg_test PRIVATE -w)

add_executable(
  peer_floor_reorg_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/peer_floor_reorg_test.cpp)
add_dependencies(peer_floor_reorg_test specie_node_run)
target_compile_definitions(peer_floor_reorg_test
                           PRIVATE RUNNER_PATH="$<TARGET_FILE:specie_node_run>")
target_compile_options(peer_floor_reorg_test PRIVATE -w)
find_package(Boost 1.73 CONFIG REQUIRED)

set(SPECIE_GEN_TEST_DIR ${CMAKE_BINARY_DIR}/gen_test)
set(ASMAP_HEADER ${SPECIE_GEN_TEST_DIR}/test/data/asmap.raw.h)
add_custom_command(
  OUTPUT ${ASMAP_HEADER}
  COMMAND ${CMAKE_COMMAND} -E make_directory ${SPECIE_GEN_TEST_DIR}/test/data
  COMMAND
    ${CMAKE_COMMAND}
    -DRAW_SOURCE_PATH=${CMAKE_SOURCE_DIR}/node/test/data/asmap.raw
    -DHEADER_PATH=${ASMAP_HEADER} -DRAW_NAMESPACE=test::data -P
    ${CMAKE_SOURCE_DIR}/cmake/GenerateHeaderFromRaw.cmake
  DEPENDS ${CMAKE_SOURCE_DIR}/node/test/data/asmap.raw
          ${CMAKE_SOURCE_DIR}/cmake/GenerateHeaderFromRaw.cmake
  VERBATIM)
add_custom_target(specie_asmap_header DEPENDS ${ASMAP_HEADER})

file(
  GLOB UNIVALUE_JSON_SOURCES
  RELATIVE ${CMAKE_SOURCE_DIR}/node/test/data/univalue
  CONFIGURE_DEPENDS ${CMAKE_SOURCE_DIR}/node/test/data/univalue/*.json)
set(UNIVALUE_JSON_HEADERS "")
foreach(json_name IN LISTS UNIVALUE_JSON_SOURCES)
  set(json_header ${SPECIE_GEN_TEST_DIR}/univalue/test/${json_name}.h)
  add_custom_command(
    OUTPUT ${json_header}
    COMMAND ${CMAKE_COMMAND} -E make_directory
            ${SPECIE_GEN_TEST_DIR}/univalue/test
    COMMAND
      ${CMAKE_COMMAND}
      -DJSON_SOURCE_PATH=${CMAKE_SOURCE_DIR}/node/test/data/univalue/${json_name}
      -DHEADER_PATH=${json_header} -P
      ${CMAKE_SOURCE_DIR}/cmake/GenerateHeaderFromJson.cmake
    DEPENDS ${CMAKE_SOURCE_DIR}/node/test/data/univalue/${json_name}
            ${CMAKE_SOURCE_DIR}/cmake/GenerateHeaderFromJson.cmake
    VERBATIM)
  list(APPEND UNIVALUE_JSON_HEADERS ${json_header})
endforeach()
add_custom_target(specie_univalue_json_headers DEPENDS ${UNIVALUE_JSON_HEADERS})
file(GLOB_RECURSE SPECIE_UNIT_TEST_SOURCES CONFIGURE_DEPENDS
     ${CMAKE_SOURCE_DIR}/node/test/unit/*.cpp)
add_executable(
  specie_unit_tests
  ${SPECIE_UNIT_TEST_SOURCES}
  ${PROJECT_SOURCE_DIR}/node/test/util/net.cpp
  ${PROJECT_SOURCE_DIR}/node/test/util/setup_common.cpp
  ${PROJECT_SOURCE_DIR}/node/test/util/logging.cpp
  ${PROJECT_SOURCE_DIR}/node/test/util/random.cpp
  ${PROJECT_SOURCE_DIR}/node/test/util/mining.cpp
  ${PROJECT_SOURCE_DIR}/node/src/tx/tx_digest_abi.cpp)
target_include_directories(
  specie_unit_tests
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src/p2p/shim
          ${PROJECT_SOURCE_DIR}/node/src/rpc/shim
          ${PROJECT_SOURCE_DIR}/node/src/p2p
          ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/chainstate
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
          ${BS_GEN}
          ${CMAKE_SOURCE_DIR}
          ${PROJECT_SOURCE_DIR}/node/test
          ${SPECIE_GEN_TEST_DIR}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
          ${PROJECT_SOURCE_DIR}/node/third_party/libevent/include
          ${CMAKE_BINARY_DIR}/node/third_party/libevent/include)
add_dependencies(specie_unit_tests specie_asmap_header
                 specie_univalue_json_headers)
target_link_libraries(
  specie_unit_tests PRIVATE specie_rpc specie_peerstack Boost::headers blake3
                            specie_anchor specie_signer specie_miner_core)
target_compile_options(specie_unit_tests PRIVATE -UNDEBUG -w)
add_test(
  NAME specie_unit_tests
  COMMAND specie_unit_tests --run_test=!@slow
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
add_test(
  NAME specie_unit_tests_slow
  COMMAND specie_unit_tests --run_test=@slow
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
set_tests_properties(specie_unit_tests_slow PROPERTIES LABELS "slow")
add_test(NAME net_linkcheck COMMAND net_linkcheck)
add_test(NAME peer_stack_test COMMAND peer_stack_test)
add_test(NAME peer_connection_test COMMAND peer_connection_test)
set_tests_properties(peer_connection_test PROPERTIES TIMEOUT 90)
add_test(NAME peer_2proc_sync_test COMMAND peer_2proc_sync_test)
set_tests_properties(peer_2proc_sync_test PROPERTIES TIMEOUT 120)
add_test(NAME peer_reorg_test COMMAND peer_reorg_test)
set_tests_properties(peer_reorg_test PROPERTIES TIMEOUT 120)
add_test(NAME peer_floor_reorg_test COMMAND peer_floor_reorg_test)
set_tests_properties(peer_floor_reorg_test PROPERTIES TIMEOUT 180)
add_executable(gen_mempool_fixture EXCLUDE_FROM_ALL
               ${PROJECT_SOURCE_DIR}/node/test/util/gen_mempool_fixture.cpp)
target_link_libraries(gen_mempool_fixture PRIVATE specie_chainstate
                                                  specie_signer)
target_compile_options(gen_mempool_fixture PRIVATE -w -UNDEBUG)
add_library(specie_pow_shared SHARED
            ${PROJECT_SOURCE_DIR}/node/src/chainstate/pow_c_abi.cpp)
target_include_directories(
  specie_pow_shared
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src ${PROJECT_SOURCE_DIR}/node/consensus
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/third_party/blake3)
target_link_libraries(specie_pow_shared PRIVATE specie_consensus)
target_compile_options(specie_pow_shared PRIVATE -w)

add_library(
  specie_signer_shared SHARED
  ${PROJECT_SOURCE_DIR}/node/src/ledger/wallet_abi_shim.cpp
  ${PROJECT_SOURCE_DIR}/node/src/ledger/wots_verify.cpp
  ${PROJECT_SOURCE_DIR}/node/src/ledger/xmss_verify.cpp
  ${PROJECT_SOURCE_DIR}/node/src/tx/transaction.cpp
  ${PROJECT_SOURCE_DIR}/node/src/tx/tx_digest_abi.cpp)
target_include_directories(
  specie_signer_shared PRIVATE ${PROJECT_SOURCE_DIR}/node/src
                               ${PROJECT_SOURCE_DIR}/wallet/core/include)
target_compile_options(specie_signer_shared PRIVATE -w)
target_link_libraries(specie_signer_shared PRIVATE Threads::Threads)
add_executable(
  bridge_roundtrip_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/bridge_roundtrip_test.cpp)
target_link_libraries(bridge_roundtrip_test PRIVATE specie_rpc specie_peerstack
                                                    specie_signer blake3)
target_compile_options(bridge_roundtrip_test PRIVATE -w -UNDEBUG)
add_test(
  NAME bridge_roundtrip_test
  COMMAND bridge_roundtrip_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
set_tests_properties(bridge_roundtrip_test PROPERTIES LABELS "slow" PROCESSORS
                                                      ${SPECIE_NPROC})

add_executable(
  rpc_server_lifecycle_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/rpc_server_lifecycle_test.cpp)
target_link_libraries(rpc_server_lifecycle_test
                      PRIVATE specie_rpc specie_peerstack specie_signer blake3)
target_compile_options(rpc_server_lifecycle_test PRIVATE -w -UNDEBUG)
add_test(
  NAME rpc_server_lifecycle_test
  COMMAND rpc_server_lifecycle_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})

add_executable(
  bridge_real_fold_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/bridge_real_fold_test.cpp
  ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/prover_client.cpp
  ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/release_verifier_fold.cpp)
target_include_directories(
  bridge_real_fold_test PRIVATE ${PROJECT_SOURCE_DIR}/node/src/consensus/fold)
target_link_libraries(bridge_real_fold_test PRIVATE specie_rpc specie_peerstack
                                                    specie_signer specie_fold blake3)
target_compile_options(bridge_real_fold_test PRIVATE -w -UNDEBUG)
target_compile_definitions(
  bridge_real_fold_test
  PRIVATE SPECIE_PROVERD_PATH="${SPECIE_FOLD_TARGET_DIR}/release/specie-proverd"
)
add_test(
  NAME bridge_real_fold_test
  COMMAND bridge_real_fold_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
set_tests_properties(
  bridge_real_fold_test
  PROPERTIES SKIP_RETURN_CODE 77 LABELS "slow;release" PROCESSORS
             ${SPECIE_NPROC})

add_executable(
  prove_restart_real_fold_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/prove_restart_real_fold_test.cpp
  ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/prover_client.cpp)
target_include_directories(
  prove_restart_real_fold_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src/consensus/fold)
target_link_libraries(prove_restart_real_fold_test
                      PRIVATE specie_rpc specie_peerstack specie_signer blake3)
target_compile_options(prove_restart_real_fold_test PRIVATE -w -UNDEBUG)
target_compile_definitions(
  prove_restart_real_fold_test
  PRIVATE SPECIE_PROVERD_PATH="${SPECIE_FOLD_TARGET_DIR}/release/specie-proverd"
)
add_test(
  NAME prove_restart_real_fold_test
  COMMAND prove_restart_real_fold_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
set_tests_properties(
  prove_restart_real_fold_test
  PROPERTIES SKIP_RETURN_CODE 77 LABELS "slow;release" PROCESSORS
             ${SPECIE_NPROC})

add_executable(
  submitblock_deferred_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/submitblock_deferred_test.cpp)
target_link_libraries(submitblock_deferred_test
                      PRIVATE specie_rpc specie_peerstack specie_signer blake3)
target_compile_options(submitblock_deferred_test PRIVATE -w -UNDEBUG)
add_test(
  NAME submitblock_deferred_test
  COMMAND submitblock_deferred_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})

add_executable(
  bridge_lifecycle_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/bridge_lifecycle_test.cpp)
target_link_libraries(bridge_lifecycle_test PRIVATE specie_rpc specie_peerstack
                                                    specie_signer blake3)
target_compile_options(bridge_lifecycle_test PRIVATE -w -UNDEBUG)
add_test(
  NAME bridge_lifecycle_test
  COMMAND bridge_lifecycle_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
set_tests_properties(bridge_lifecycle_test PROPERTIES LABELS "slow" PROCESSORS
                                                      ${SPECIE_NPROC})

add_executable(
  bridge_mixed_matrix_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/bridge_mixed_matrix_test.cpp)
target_link_libraries(
  bridge_mixed_matrix_test PRIVATE specie_rpc specie_peerstack specie_signer
                                   blake3 specie_translation_shim)
target_compile_options(bridge_mixed_matrix_test PRIVATE -w -UNDEBUG)
add_test(
  NAME bridge_mixed_matrix_test
  COMMAND bridge_mixed_matrix_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
set_tests_properties(bridge_mixed_matrix_test
                     PROPERTIES LABELS "slow" PROCESSORS ${SPECIE_NPROC})

add_executable(
  v3_register_signed_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/v3_register_signed_test.cpp)
target_link_libraries(v3_register_signed_test PRIVATE specie_chainstate
                                                      specie_signer)
target_compile_options(v3_register_signed_test PRIVATE -w -UNDEBUG)
add_test(
  NAME v3_register_signed_test
  COMMAND v3_register_signed_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
set_tests_properties(v3_register_signed_test
                     PROPERTIES LABELS "slow" PROCESSORS ${SPECIE_NPROC})

add_executable(wallet_signer_kat_test
               ${PROJECT_SOURCE_DIR}/node/test/util/wallet_signer_kat_test.cpp)
target_include_directories(
  wallet_signer_kat_test PRIVATE ${PROJECT_SOURCE_DIR}/node/src
                                 ${PROJECT_SOURCE_DIR}/wallet/core/include)
target_compile_definitions(
  wallet_signer_kat_test
  PRIVATE
    SIGNATURE_KAT_JSON="${CMAKE_SOURCE_DIR}/conformance/xmss_signature_kats.json"
)
target_link_libraries(wallet_signer_kat_test PRIVATE specie_signer)
add_test(NAME wallet_signer_kat_test COMMAND wallet_signer_kat_test)
set_tests_properties(wallet_signer_kat_test PROPERTIES LABELS "slow" PROCESSORS
                                                       ${SPECIE_NPROC})

add_executable(xmss_cursor_test
               ${PROJECT_SOURCE_DIR}/node/test/util/xmss_cursor_test.cpp)
target_include_directories(
  xmss_cursor_test PRIVATE ${PROJECT_SOURCE_DIR}/node/src
                           ${PROJECT_SOURCE_DIR}/wallet/core/include)
target_link_libraries(xmss_cursor_test PRIVATE specie_signer)
add_test(NAME xmss_cursor_test COMMAND xmss_cursor_test)

add_executable(
  xmss_tree_test ${PROJECT_SOURCE_DIR}/node/test/util/xmss_tree_test.cpp
                 ${PROJECT_SOURCE_DIR}/wallet/core/src/xmss_tree.cpp
                 ${PROJECT_SOURCE_DIR}/wallet/core/src/signer.cpp
                 ${PROJECT_SOURCE_DIR}/wallet/core/src/sha256.cpp
                 ${PROJECT_SOURCE_DIR}/wallet/core/src/atomic_file.cpp)
target_include_directories(
  xmss_tree_test PRIVATE ${PROJECT_SOURCE_DIR}/node/src
                         ${PROJECT_SOURCE_DIR}/wallet/core/include)
target_link_libraries(xmss_tree_test PRIVATE specie_signer)
add_test(NAME xmss_tree_test COMMAND xmss_tree_test)
set_tests_properties(xmss_tree_test PROPERTIES ENVIRONMENT "SPECIE_TEST_TREE_CACHE=${CMAKE_BINARY_DIR}/test-tree-cache")
add_executable(xmss_tree_cache_test
               ${PROJECT_SOURCE_DIR}/node/test/util/xmss_tree_cache_test.cpp
               ${PROJECT_SOURCE_DIR}/wallet/core/src/xmss_tree.cpp
               ${PROJECT_SOURCE_DIR}/wallet/core/src/signer.cpp
               ${PROJECT_SOURCE_DIR}/wallet/core/src/sha256.cpp
               ${PROJECT_SOURCE_DIR}/wallet/core/src/atomic_file.cpp)
target_include_directories(xmss_tree_cache_test PRIVATE ${PROJECT_SOURCE_DIR}/node/src)
target_link_libraries(xmss_tree_cache_test PRIVATE specie_signer)
add_test(NAME xmss_tree_cache_test COMMAND xmss_tree_cache_test)
set_tests_properties(xmss_tree_cache_test PROPERTIES LABELS "slow")
set_tests_properties(xmss_tree_test PROPERTIES LABELS "slow" PROCESSORS
                                               ${SPECIE_NPROC})

if(NOT TARGET PkgConfig::SODIUM)
  find_package(PkgConfig REQUIRED)
  pkg_check_modules(SODIUM REQUIRED IMPORTED_TARGET libsodium)
endif()
add_executable(
  binding_tree_test
  ${PROJECT_SOURCE_DIR}/node/test/util/binding_tree_test.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/xmss_tree.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/sha256.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/atomic_file.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/address.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/binding.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/signer.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/leaf_cursor.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/kdf_derive.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/atomic_file.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/sha256.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/wallet_mac.cpp)
target_include_directories(
  binding_tree_test PRIVATE ${PROJECT_SOURCE_DIR}/node/src
                            ${PROJECT_SOURCE_DIR}/wallet/core/include)
target_link_libraries(binding_tree_test PRIVATE specie_signer PkgConfig::SODIUM)
add_test(NAME binding_tree_test COMMAND binding_tree_test)
set_tests_properties(binding_tree_test PROPERTIES ENVIRONMENT "SPECIE_TEST_TREE_CACHE=${CMAKE_BINARY_DIR}/test-tree-cache")
set_tests_properties(
  binding_tree_test PROPERTIES LABELS "slow;nightly" PROCESSORS ${SPECIE_NPROC}
                               TIMEOUT 600)

add_executable(
  wallet_kat_conformance_test
  ${PROJECT_SOURCE_DIR}/node/test/util/wallet_kat_conformance_test.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/address.cpp)
target_include_directories(
  wallet_kat_conformance_test PRIVATE ${PROJECT_SOURCE_DIR}/node/src
                                      ${PROJECT_SOURCE_DIR}/wallet/core/include)
target_compile_definitions(
  wallet_kat_conformance_test
  PRIVATE WALLET_KAT_JSON="${CMAKE_SOURCE_DIR}/conformance/wallet_kats.json")
target_link_libraries(wallet_kat_conformance_test PRIVATE specie_signer)
add_test(
  NAME wallet_kat_conformance_test
  COMMAND wallet_kat_conformance_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
set_tests_properties(wallet_kat_conformance_test
                     PROPERTIES LABELS "slow" PROCESSORS ${SPECIE_NPROC})

add_executable(
  wallet_recovery_conformance_test
  ${PROJECT_SOURCE_DIR}/node/test/util/wallet_recovery_conformance_test.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/recovery.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/xmss_tree.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/signer.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/atomic_file.cpp
  ${PROJECT_SOURCE_DIR}/wallet/core/src/sha256.cpp)
target_include_directories(
  wallet_recovery_conformance_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/wallet/core/include)
target_link_libraries(wallet_recovery_conformance_test
                      PRIVATE specie_signer PkgConfig::SODIUM)
add_test(
  NAME wallet_recovery_conformance_test
  COMMAND wallet_recovery_conformance_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
set_tests_properties(wallet_recovery_conformance_test
                     PROPERTIES LABELS "slow" PROCESSORS ${SPECIE_NPROC})

add_executable(
  crash_matrix_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/crash_matrix_test.cpp)
target_include_directories(crash_matrix_test
                           PRIVATE ${PROJECT_SOURCE_DIR}/node/consensus)
target_link_libraries(crash_matrix_test PRIVATE specie_chainstate_inject)
target_compile_definitions(crash_matrix_test PRIVATE SPECIE_CRASH_INJECT)
target_compile_options(crash_matrix_test PRIVATE -w -UNDEBUG)
add_test(
  NAME crash_matrix_cpp_test
  COMMAND crash_matrix_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
set_tests_properties(crash_matrix_cpp_test PROPERTIES ENVIRONMENT
                                                      "SPECIE_CM_ENGINE=cpp")
add_executable(
  coin_state_crash_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/coin_state_crash_test.cpp
  ${PROJECT_SOURCE_DIR}/node/src/ledger/coin_state.cpp)
target_include_directories(
  coin_state_crash_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src ${PROJECT_SOURCE_DIR}/node/consensus
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include)
target_link_libraries(coin_state_crash_test PRIVATE specie_storage_inject
                                                    bitcoin_shell)
target_compile_definitions(coin_state_crash_test PRIVATE SPECIE_CRASH_INJECT)
target_compile_options(coin_state_crash_test PRIVATE -w -UNDEBUG)
add_test(NAME coin_state_crash_test COMMAND coin_state_crash_test)
add_test(NAME vendor_integrity_test
         COMMAND bash ${CMAKE_SOURCE_DIR}/ci/vendor_integrity.sh)
add_executable(
  derust_equivalence_test
  ${PROJECT_SOURCE_DIR}/node/test/equivalence/derust_equivalence_test.cpp)
target_include_directories(
  derust_equivalence_test PRIVATE ${PROJECT_SOURCE_DIR}/node/src
                                  ${PROJECT_SOURCE_DIR}/node/consensus)
target_link_libraries(derust_equivalence_test PRIVATE specie_chainstate
                                                      specie_prover)
target_compile_options(derust_equivalence_test PRIVATE -w -UNDEBUG)
add_test(NAME derust_equivalence_test COMMAND derust_equivalence_test)

add_executable(
  fold_aggregate_kat_test
  ${PROJECT_SOURCE_DIR}/node/test/consensus/fold_aggregate_kat_test.cpp
  ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/aggregate_verifier_fold.cpp)
target_include_directories(
  fold_aggregate_kat_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/consensus/fold ${BS_GEN})
target_link_libraries(fold_aggregate_kat_test PRIVATE specie_fold bitcoin_shell)
target_compile_options(fold_aggregate_kat_test PRIVATE -w)
add_test(
  NAME fold_aggregate_kat_test
  COMMAND fold_aggregate_kat_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})

add_executable(
  fold_history_receipt_kat_test
  ${PROJECT_SOURCE_DIR}/node/test/consensus/fold_history_receipt_kat_test.cpp
  ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/history_receipt_verifier_fold.cpp
)
target_include_directories(
  fold_history_receipt_kat_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/consensus/fold
          ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include)
target_link_libraries(fold_history_receipt_kat_test PRIVATE specie_fold
                                                            bitcoin_shell)
target_compile_options(fold_history_receipt_kat_test PRIVATE -w)
add_dependencies(fold_history_receipt_kat_test specie_univalue_json_headers)
add_test(
  NAME fold_history_receipt_kat_test
  COMMAND fold_history_receipt_kat_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})

add_executable(
  receipt_after_reorg_real_fold_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/receipt_after_reorg_real_fold_test.cpp
  ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/prover_client.cpp
  ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/history_receipt_verifier_fold.cpp
)
target_include_directories(
  receipt_after_reorg_real_fold_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/consensus/fold
          ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include)
target_link_libraries(
  receipt_after_reorg_real_fold_test
  PRIVATE specie_rpc specie_peerstack specie_signer specie_fold bitcoin_shell
          blake3)
target_compile_options(receipt_after_reorg_real_fold_test PRIVATE -w -UNDEBUG)
target_compile_definitions(
  receipt_after_reorg_real_fold_test
  PRIVATE SPECIE_HAVE_FOLD
          SPECIE_PROVERD_PATH="${SPECIE_FOLD_TARGET_DIR}/release/specie-proverd"
)
add_dependencies(receipt_after_reorg_real_fold_test specie_fold_build
                 specie_univalue_json_headers)
add_test(
  NAME receipt_after_reorg_real_fold_test
  COMMAND receipt_after_reorg_real_fold_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
set_tests_properties(
  receipt_after_reorg_real_fold_test
  PROPERTIES SKIP_RETURN_CODE 77 LABELS "slow;release" PROCESSORS
             ${SPECIE_NPROC})

add_executable(
  bridge_chain_replay_test
  ${PROJECT_SOURCE_DIR}/node/test/integration/bridge_chain_replay_test.cpp
  ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/release_verifier_fold.cpp)
target_include_directories(
  bridge_chain_replay_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/consensus/fold
          ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include)
target_link_libraries(bridge_chain_replay_test PRIVATE specie_rpc specie_peerstack
                                                       specie_signer specie_fold blake3)
target_compile_options(bridge_chain_replay_test PRIVATE -w -UNDEBUG)
target_compile_definitions(
  bridge_chain_replay_test PRIVATE SPECIE_HAVE_FOLD
                                   SPECIE_SOURCE_DIR="${PROJECT_SOURCE_DIR}")
add_dependencies(bridge_chain_replay_test specie_fold_build
                 specie_univalue_json_headers)
add_test(
  NAME bridge_chain_replay_test
  COMMAND bridge_chain_replay_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
set_tests_properties(bridge_chain_replay_test PROPERTIES LABELS "slow;release")

add_executable(
  release_accept_kat_test
  ${PROJECT_SOURCE_DIR}/node/test/consensus/release_accept_kat_test.cpp
  ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/release_verifier_fold.cpp)
target_include_directories(
  release_accept_kat_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/consensus/fold ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include)
target_link_libraries(release_accept_kat_test PRIVATE specie_fold specie_tx bitcoin_shell)
target_compile_options(release_accept_kat_test PRIVATE -w)
add_dependencies(release_accept_kat_test specie_univalue_json_headers)
add_test(
  NAME release_accept_kat_test
  COMMAND release_accept_kat_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
set_tests_properties(release_accept_kat_test PROPERTIES ENVIRONMENT
                                                        "SPECIE_FOLD_PROD=1")

add_executable(
  prover_client_reconnect_test
  ${PROJECT_SOURCE_DIR}/node/test/consensus/prover_client_reconnect_test.cpp
  ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/prover_client.cpp
  ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/producer_driver.cpp)
target_include_directories(
  prover_client_reconnect_test
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/consensus/fold
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN})
target_link_libraries(prover_client_reconnect_test PRIVATE bitcoin_shell)
target_compile_options(prover_client_reconnect_test PRIVATE -w)
add_test(
  NAME prover_client_reconnect_test
  COMMAND prover_client_reconnect_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})

add_executable(
  check_indexed_tree
  ${PROJECT_SOURCE_DIR}/node/test/equivalence/check_indexed_tree.cpp)
target_include_directories(check_indexed_tree
                           PRIVATE ${PROJECT_SOURCE_DIR}/node/consensus)
target_compile_options(check_indexed_tree PRIVATE -w -UNDEBUG)
add_test(
  NAME check_indexed_tree
  COMMAND check_indexed_tree
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR}/node/test/fixtures/v4_corpus)
add_executable(
  check_indexed_ledger
  ${PROJECT_SOURCE_DIR}/node/test/equivalence/check_indexed_ledger.cpp)
target_include_directories(check_indexed_ledger
                           PRIVATE ${PROJECT_SOURCE_DIR}/node/consensus)
target_compile_options(check_indexed_ledger PRIVATE -w -UNDEBUG)
add_test(
  NAME check_indexed_ledger
  COMMAND check_indexed_ledger
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR}/node/test/fixtures/v4_corpus)

add_executable(verify_bench EXCLUDE_FROM_ALL
               ${PROJECT_SOURCE_DIR}/node/test/bench/verify_bench.cpp)
target_include_directories(
  verify_bench PRIVATE ${PROJECT_SOURCE_DIR}/node/src
                       ${PROJECT_SOURCE_DIR}/node/src/consensus/fold)
target_link_libraries(verify_bench PRIVATE specie_fold bitcoin_shell)
target_compile_options(verify_bench PRIVATE -w)

add_executable(pow_bench EXCLUDE_FROM_ALL
               ${PROJECT_SOURCE_DIR}/node/test/bench/pow_bench.cpp)
target_include_directories(pow_bench PRIVATE ${PROJECT_SOURCE_DIR}/node/src)
target_link_libraries(pow_bench PRIVATE specie_chainstate)
target_compile_options(pow_bench PRIVATE -w -UNDEBUG)

add_executable(journal_kat_test
               ${PROJECT_SOURCE_DIR}/node/test/equivalence/journal_kat_test.cpp)
target_include_directories(
  journal_kat_test PRIVATE ${PROJECT_SOURCE_DIR}/node/src
                           ${PROJECT_SOURCE_DIR}/node/consensus)
target_compile_options(journal_kat_test PRIVATE -w -UNDEBUG)
add_test(
  NAME journal_kat_test
  COMMAND journal_kat_test
  WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})

add_test(NAME prover_pin_test COMMAND bash ${CMAKE_SOURCE_DIR}/ci/prover_pin.sh)
if(SPECIE_PROVER_PREBUILT)
  set_tests_properties(
    prover_pin_test
    PROPERTIES ENVIRONMENT "SPECIE_PROVER_PREBUILT=${SPECIE_PROVER_PREBUILT}")
endif()

add_test(NAME constants_equivalence_test
         COMMAND bash ${CMAKE_SOURCE_DIR}/ci/constants_equivalence.sh)

foreach(
  _lt
  tx_relay_test
  tx_relay_penalty_test
  aggproof_failed_rounds_net_test
  peer_2proc_txreorg_test
  peer_2proc_sync_test
  peer_reorg_test
  peer_floor_reorg_test
  peer_stack_test
  peer_connection_test
  blockchecked_peer_penalty_test
  blockchecked_outcomes_test
  prover_client_reconnect_test
  coin_state_crash_test
  crash_matrix_cpp_test)
  if(TEST ${_lt})
    set_tests_properties(${_lt} PROPERTIES RESOURCE_LOCK live_daemon)
  endif()
endforeach()

if(TARGET check-fast)
  specie_register_test_targets()
endif()
add_dependencies(check-fast crash_matrix_test)

get_property(
  node_tests
  DIRECTORY
  PROPERTY TESTS)
foreach(test IN LISTS node_tests)
  get_test_property("${test}" WORKING_DIRECTORY working_directory)
  if(NOT working_directory)
    set_tests_properties("${test}" PROPERTIES WORKING_DIRECTORY
                                              "${PROJECT_BINARY_DIR}")
  endif()
endforeach()
