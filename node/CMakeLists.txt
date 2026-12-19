# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
# Build rules for the Specie node's core libraries.
# Defines the portable BLAKE3 library, the consensus library (chainstate, util, network sources),
# the storage library (block and history stores), and the transaction library (tx, WOTS and XMSS
# verification). Asserts stay enabled (-UNDEBUG) in these consensus-critical libraries.

add_library(
  blake3 STATIC
  ${PROJECT_SOURCE_DIR}/node/third_party/blake3/blake3.c
  ${PROJECT_SOURCE_DIR}/node/third_party/blake3/blake3_dispatch.c
  ${PROJECT_SOURCE_DIR}/node/third_party/blake3/blake3_portable.c)
target_include_directories(blake3
                           PUBLIC ${PROJECT_SOURCE_DIR}/node/third_party/blake3)
target_compile_definitions(
  blake3 PRIVATE BLAKE3_NO_SSE2 BLAKE3_NO_SSE41 BLAKE3_NO_AVX2 BLAKE3_NO_AVX512
                 BLAKE3_USE_NEON=0)

set(SPECIE_CONSENSUS_LEAF_SRC
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/block.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/chainparams.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/pow.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/blake3_pow.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/validation.cpp)
file(GLOB SPECIE_CONSENSUS_UTIL_SRC CONFIGURE_DEPENDS
     ${PROJECT_SOURCE_DIR}/node/src/util/*.cpp
     ${PROJECT_SOURCE_DIR}/node/src/network/*.cpp)
add_library(specie_consensus STATIC ${SPECIE_CONSENSUS_LEAF_SRC}
                                    ${SPECIE_CONSENSUS_UTIL_SRC})
target_include_directories(
  specie_consensus
  PUBLIC ${PROJECT_SOURCE_DIR}/node/src ${PROJECT_SOURCE_DIR}/node/consensus
         ${PROJECT_SOURCE_DIR}/node/third_party/blake3
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN})
target_link_libraries(specie_consensus PUBLIC blake3 bitcoin_shell)
target_compile_definitions(specie_consensus PRIVATE DISABLE_OPTIMIZED_SHA256)
target_compile_options(specie_consensus PRIVATE -w -UNDEBUG)

set(SPECIE_STORAGE_SRC
    ${PROJECT_SOURCE_DIR}/node/src/storage/block_db.cpp
    ${PROJECT_SOURCE_DIR}/node/src/storage/history_store.cpp
    ${PROJECT_SOURCE_DIR}/node/src/storage/crash_inject.cpp)
add_library(specie_storage STATIC ${SPECIE_STORAGE_SRC})
target_include_directories(
  specie_storage
  PUBLIC ${PROJECT_SOURCE_DIR}/node/src
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
         ${BS_GEN})
target_link_libraries(specie_storage PUBLIC bitcoin_shell)
target_compile_definitions(specie_storage PRIVATE DISABLE_OPTIMIZED_SHA256)
target_compile_options(specie_storage PRIVATE -w -UNDEBUG)

add_library(
  specie_tx STATIC
  ${PROJECT_SOURCE_DIR}/node/src/tx/transaction.cpp
  ${PROJECT_SOURCE_DIR}/node/src/tx/release_batch.cpp
  ${PROJECT_SOURCE_DIR}/node/src/ledger/wots_verify.cpp
  ${PROJECT_SOURCE_DIR}/node/src/ledger/xmss_verify.cpp)
target_include_directories(
  specie_tx PUBLIC ${PROJECT_SOURCE_DIR}/node/src
                   ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN})
target_link_libraries(specie_tx PUBLIC bitcoin_shell)
target_compile_options(specie_tx PRIVATE -UNDEBUG)
set_source_files_properties(
  ${PROJECT_SOURCE_DIR}/node/src/ledger/wots_verify.cpp
  ${PROJECT_SOURCE_DIR}/node/src/ledger/xmss_verify.cpp
  PROPERTIES COMPILE_OPTIONS "-w;-UNDEBUG")

add_library(specie_sync STATIC ${PROJECT_SOURCE_DIR}/node/src/node/cs_main.cpp)
target_include_directories(
  specie_sync PUBLIC ${PROJECT_SOURCE_DIR}/node/src
                     ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN})
target_link_libraries(specie_sync PUBLIC bitcoin_shell)
target_compile_options(specie_sync PRIVATE -UNDEBUG)

add_library(specie_mempool STATIC
            ${PROJECT_SOURCE_DIR}/node/src/mempool/mempool.cpp)
target_include_directories(
  specie_mempool PUBLIC ${PROJECT_SOURCE_DIR}/node/src
                        ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN})
target_link_libraries(specie_mempool PUBLIC bitcoin_shell specie_tx specie_sync
                                            specie_ledger)
target_compile_options(specie_mempool PRIVATE -UNDEBUG)

set(SPECIE_LEDGER_SRC
    ${PROJECT_SOURCE_DIR}/node/src/ledger/coin_state.cpp
    ${PROJECT_SOURCE_DIR}/node/src/ledger/ledger_abi.cpp
    ${PROJECT_SOURCE_DIR}/node/src/ledger/payload_root.cpp)
add_library(specie_ledger STATIC ${SPECIE_LEDGER_SRC})
target_include_directories(
  specie_ledger
  PUBLIC ${PROJECT_SOURCE_DIR}/node/src
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
         ${BS_GEN})
target_link_libraries(specie_ledger PUBLIC bitcoin_shell specie_storage
                                           specie_tx)
target_compile_options(specie_ledger PRIVATE -w -UNDEBUG)

set(SPECIE_CHAINSTATE_SRC
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/translation_shim.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/body_store.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/aggregate_store.cpp
    ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/witness_bundle.cpp
    ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/witness_emitter.cpp
    ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/producer_driver.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/flatfile.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/block_commit.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/ledger_block_view.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/block_transition.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/bridge_state.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/state_recovery.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/recovery.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/chain.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/block_manager.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/chainstate_manager.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/consensus_graft.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/vendor/vendored_chainstate.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/vendor/block_manager_adapter.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/coin_state_commit_sink_graft.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/chain_persistence_graft.cpp
    ${PROJECT_SOURCE_DIR}/node/src/chainstate/kernel_notifications.cpp)

set_source_files_properties(
  ${PROJECT_SOURCE_DIR}/node/src/chainstate/body_store.cpp
  ${PROJECT_SOURCE_DIR}/node/src/chainstate/flatfile.cpp
  PROPERTIES COMPILE_OPTIONS "-UNDEBUG;-w")
set_source_files_properties(
  ${PROJECT_SOURCE_DIR}/node/src/chainstate/block_commit.cpp
  ${PROJECT_SOURCE_DIR}/node/src/chainstate/recovery.cpp
  ${PROJECT_SOURCE_DIR}/node/src/node/node_context.cpp
  PROPERTIES COMPILE_OPTIONS "-UNDEBUG")
set_source_files_properties(
  ${PROJECT_SOURCE_DIR}/node/src/chainstate/chain.cpp
  ${PROJECT_SOURCE_DIR}/node/src/chainstate/block_manager.cpp
  ${PROJECT_SOURCE_DIR}/node/src/chainstate/chainstate_manager.cpp
  ${PROJECT_SOURCE_DIR}/node/src/chainstate/consensus_graft.cpp
  ${PROJECT_SOURCE_DIR}/node/src/chainstate/vendor/vendored_chainstate.cpp
  ${PROJECT_SOURCE_DIR}/node/src/chainstate/vendor/block_manager_adapter.cpp
  ${PROJECT_SOURCE_DIR}/node/src/chainstate/coin_state_commit_sink_graft.cpp
  ${PROJECT_SOURCE_DIR}/node/src/chainstate/chain_persistence_graft.cpp
  PROPERTIES COMPILE_OPTIONS "-UNDEBUG")

add_library(specie_chainstate STATIC ${SPECIE_CHAINSTATE_SRC})
target_include_directories(
  specie_chainstate
  PUBLIC ${PROJECT_SOURCE_DIR}/node/src
         ${PROJECT_SOURCE_DIR}/node/src/chainstate
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include)
target_link_libraries(
  specie_chainstate PUBLIC bitcoin_shell specie_consensus specie_storage
                           specie_ledger specie_tx specie_sync)
target_compile_options(specie_chainstate PRIVATE -Wswitch -Werror=switch)

add_library(
  specie_node STATIC ${PROJECT_SOURCE_DIR}/node/src/node/node_context.cpp
                     ${PROJECT_SOURCE_DIR}/node/src/node/frontier_follower.cpp
                     ${PROJECT_SOURCE_DIR}/node/src/mempool/release_mempool.cpp
                     ${PROJECT_SOURCE_DIR}/node/src/mempool/release_admission.cpp)
target_include_directories(
  specie_node
  PUBLIC ${PROJECT_SOURCE_DIR}/node/src
         ${PROJECT_SOURCE_DIR}/node/src/chainstate
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include ${BS_GEN})
target_link_libraries(specie_node PUBLIC specie_chainstate specie_mempool
                                         specie_sync specie_anchor)
target_compile_options(specie_node PRIVATE -UNDEBUG)

add_library(
  specie_rpc STATIC
  ${PROJECT_SOURCE_DIR}/node/src/rpc/node_rpc.cpp
  ${PROJECT_SOURCE_DIR}/node/src/rpc/light_serve.cpp
  ${PROJECT_SOURCE_DIR}/node/src/rpc/rpc_server_init.cpp
  ${PROJECT_SOURCE_DIR}/node/src/rpc/rpc_blockchain.cpp
  ${PROJECT_SOURCE_DIR}/node/src/rpc/vendored/net.cpp
  ${PROJECT_SOURCE_DIR}/node/src/rpc/shim/server_util_shim.cpp
  ${PROJECT_SOURCE_DIR}/node/src/rpc/shim/value_from_amount_shim.cpp)
target_include_directories(
  specie_rpc
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src/rpc/shim
          ${PROJECT_SOURCE_DIR}/node/src/p2p/shim
          ${PROJECT_SOURCE_DIR}/node/src/p2p
          ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/chainstate
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
          ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
          ${PROJECT_SOURCE_DIR}/node/third_party/libevent/include
          ${CMAKE_BINARY_DIR}/node/third_party/libevent/include)
target_link_libraries(specie_rpc PUBLIC specie_chainstate specie_peerstack
                                        specie_node specie_anchor)
target_compile_options(specie_rpc PRIVATE -UNDEBUG
                                          ${SPECIE_QUIET_EXCEPT_SWITCH})

add_library(
  specie_net STATIC
  ${PROJECT_SOURCE_DIR}/node/src/p2p/specie_net_processing.cpp
  ${PROJECT_SOURCE_DIR}/node/src/p2p/net_processing.cpp
  ${PROJECT_SOURCE_DIR}/node/src/p2p/release_relay_scheduler.cpp
  ${PROJECT_SOURCE_DIR}/node/src/p2p/shim/validation_shim.cpp
  ${PROJECT_SOURCE_DIR}/node/src/p2p/shim/blockstorage_shim.cpp
  ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/blockencodings.cpp
  ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/headerssync.cpp
  ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/private_broadcast.cpp
  ${PROJECT_SOURCE_DIR}/node/src/p2p/shim/node/txorphanage_shim.cpp
  ${PROJECT_SOURCE_DIR}/node/src/p2p/shim/node/txdownloadman_shim.cpp
  ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/policy/feerate.cpp
  ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/node/timeoffsets.cpp
  ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/util/hasher.cpp
  ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/merkleblock.cpp
  ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/node/warnings.cpp
  ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/validationinterface.cpp
  ${PROJECT_SOURCE_DIR}/node/src/p2p/shim/net_feature_stubs.cpp
  ${PROJECT_SOURCE_DIR}/node/src/p2p/shim/node/txreconciliation_shim.cpp
  ${PROJECT_SOURCE_DIR}/node/src/chainstate/translation_shim.cpp)
target_include_directories(
  specie_net
  PUBLIC ${PROJECT_SOURCE_DIR}/node/src/p2p/shim
         ${PROJECT_SOURCE_DIR}/node/src/p2p
         ${PROJECT_SOURCE_DIR}/node/src
         ${PROJECT_SOURCE_DIR}/node/src/chainstate
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell
         ${BS_GEN}
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/leveldb/include
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include
         ${PROJECT_SOURCE_DIR}/node/third_party/libevent/include
         ${CMAKE_BINARY_DIR}/node/third_party/libevent/include)
target_link_libraries(specie_net PUBLIC bitcoin_shell specie_consensus)
target_compile_options(specie_net PRIVATE -UNDEBUG ${SPECIE_QUIET_EXCEPT_SWITCH})

add_library(specie_peerstack STATIC
            ${PROJECT_SOURCE_DIR}/node/src/node/peer_stack.cpp)
target_include_directories(
  specie_peerstack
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
target_include_directories(specie_peerstack
                           PUBLIC ${PROJECT_SOURCE_DIR}/node/src)
target_link_libraries(specie_peerstack PUBLIC specie_net specie_chainstate
                                              specie_node)
target_compile_options(specie_peerstack PRIVATE -UNDEBUG
                                                ${SPECIE_QUIET_EXCEPT_SWITCH})

add_executable(specied ${PROJECT_SOURCE_DIR}/node/src/main.cpp
                       ${PROJECT_SOURCE_DIR}/node/src/node/init.cpp)
target_link_libraries(specied PRIVATE specie_rpc)
target_sources(
  specied
  PRIVATE
    ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/aggregate_verifier_fold.cpp
    ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/release_verifier_fold.cpp
    ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/history_receipt_verifier_fold.cpp
    ${PROJECT_SOURCE_DIR}/node/src/consensus/fold/prover_client.cpp)
target_include_directories(
  specied PRIVATE ${PROJECT_SOURCE_DIR}/node/src/consensus/fold)
target_link_libraries(specied PRIVATE specie_fold)
target_compile_definitions(
  specied
  PRIVATE SPECIE_HAVE_FOLD
          SPECIE_PROVERD_PATH="${SPECIE_FOLD_TARGET_DIR}/release/specie-proverd"
          SPECIE_PROVERD_PROFILES="${SPECIE_PROVERD_PROFILE_TABLE}"
)
add_dependencies(specied specie_fold_build specie_proverd_profiles)
target_compile_options(specied PRIVATE -UNDEBUG -w)
add_executable(
  specie-cli
  ${PROJECT_SOURCE_DIR}/node/src/cli/specie-cli.cpp
  ${PROJECT_SOURCE_DIR}/node/src/cli/license_info.cpp
  ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/compat/stdin.cpp)
target_include_directories(
  specie-cli
  PRIVATE ${PROJECT_SOURCE_DIR}/node/src/cli ${PROJECT_SOURCE_DIR}/node/src
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN}
          ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include)
target_link_libraries(specie-cli PRIVATE bitcoin_shell)
target_compile_options(specie-cli PRIVATE -UNDEBUG -w)

add_library(
  specie_anchor STATIC
  ${PROJECT_SOURCE_DIR}/node/src/anchor/anchor.cpp
  ${PROJECT_SOURCE_DIR}/node/src/anchor/anchor_watcher.cpp
  ${PROJECT_SOURCE_DIR}/node/src/anchor/bitcoin_rpc.cpp
  ${PROJECT_SOURCE_DIR}/node/src/anchor/bitcoin_spv.cpp
  ${PROJECT_SOURCE_DIR}/node/src/anchor/spv_chain.cpp
  ${PROJECT_SOURCE_DIR}/node/src/anchor/anchor_verify.cpp
  ${PROJECT_SOURCE_DIR}/node/src/anchor/anchor_sync.cpp
  ${PROJECT_SOURCE_DIR}/node/src/anchor/rpc_source.cpp
  ${PROJECT_SOURCE_DIR}/node/src/anchor/esplora_source.cpp)
target_include_directories(
  specie_anchor
  PUBLIC ${PROJECT_SOURCE_DIR}/node/src
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN}
         ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell/univalue/include)
target_link_libraries(specie_anchor PUBLIC bitcoin_shell)

add_library(specie_anchor_curl STATIC
            ${PROJECT_SOURCE_DIR}/node/src/anchor/curl_fetch.cpp)
target_include_directories(specie_anchor_curl
                           PUBLIC ${PROJECT_SOURCE_DIR}/node/src)
set_source_files_properties(
  ${PROJECT_SOURCE_DIR}/node/src/ledger/wallet_abi_shim.cpp
  ${PROJECT_SOURCE_DIR}/node/src/tx/tx_digest_abi.cpp PROPERTIES COMPILE_OPTIONS
                                                                 "-w")
add_library(
  specie_signer STATIC
  ${PROJECT_SOURCE_DIR}/node/src/ledger/wallet_abi_shim.cpp
  ${PROJECT_SOURCE_DIR}/node/src/ledger/wots_verify.cpp
  ${PROJECT_SOURCE_DIR}/node/src/ledger/xmss_verify.cpp)
target_include_directories(
  specie_signer PUBLIC ${PROJECT_SOURCE_DIR}/node/src
                       ${PROJECT_SOURCE_DIR}/wallet/core/include)
find_package(Threads REQUIRED)
target_link_libraries(specie_signer PUBLIC Threads::Threads)
add_custom_command(
  TARGET specie_signer POST_BUILD
  COMMAND ${CMAKE_COMMAND} -E rm -rf ${CMAKE_BINARY_DIR}/test-tree-cache
  COMMENT "specie_signer relinked: clearing the test-tier XMSS tree cache")
add_library(specie_translation_shim INTERFACE)
target_sources(
  specie_translation_shim
  INTERFACE ${CMAKE_SOURCE_DIR}/node/src/chainstate/translation_shim.cpp)
target_include_directories(
  specie_translation_shim
  INTERFACE ${PROJECT_SOURCE_DIR}/node/src
            ${PROJECT_SOURCE_DIR}/node/src/bitcoin_shell ${BS_GEN})

if(BUILD_TESTING)
  add_subdirectory(test)
endif()

if(SPECIE_BUILD_TOOLS)
  add_subdirectory(src/anchor/tool)
endif()
