# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
# Build rules for the wallet daemon.
# Defines the specie_walletd static library (chain client, wallet RPC, server, logging, node tx
# seam), the specie-walletd executable, and the walletd test executables with their CTest labels.
# Tests run with a fast at-rest KDF and a tree cache; those that bind sockets, spawn daemons or
# depend on timing share a resource lock so they do not run in parallel.

set(CMAKE_RUNTIME_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}")
set(CMAKE_ARCHIVE_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}")

add_library(
  specie_walletd STATIC
  src/installation_record.cpp
  src/installation.cpp
  src/installation_storage.cpp
  src/installation_recovery.cpp
  src/installation_lock.cpp
  src/handoff_activation.cpp
  src/installation_directory.cpp
  src/node_rpc_transport.cpp
  src/node_tx.cpp
  src/real_chain_client.cpp
  src/wallet_boot_secrets.cpp
  src/wallet_bridge_plan.cpp
  src/wallet_coins.cpp
  src/wallet_commitment_store.cpp
  src/wallet_enrollment.cpp
  src/wallet_log.cpp
  src/wallet_payment_plan.cpp
  src/wallet_payments.cpp
  src/wallet_recovery_markers.cpp
  src/wallet_replay.cpp
  src/wallet_restore.cpp
  src/wallet_request.cpp
  src/wallet_rpc_recovery_preview.cpp
  src/wallet_recovery_console.cpp
  src/wallet_recovery_native.cpp
  src/wallet_disaster_restore.cpp
  src/wallet_rpc_recovery_review.cpp
  src/wallet_rpc.cpp
  src/handoff_retirement.cpp
  src/handoff_stage.cpp
  src/handoff_state.cpp
  src/handoff_replay.cpp
  src/handoff_request.cpp
  src/wallet_rpc_handoff.cpp
  src/wallet_rpc_transfer.cpp
  src/wallet_rpc_balances.cpp
  src/wallet_rpc_bridge.cpp
  src/wallet_rpc_context.cpp
  src/wallet_rpc_history.cpp
  src/wallet_rpc_mining.cpp
  src/wallet_rpc_payment.cpp
  src/wallet_rpc_receive.cpp
  src/wallet_rpc_session.cpp
  src/wallet_rpc_setup.cpp
  src/wallet_rpc_sweeps.cpp
  src/wallet_rpc_vault.cpp
  src/wallet_scan.cpp
  src/wallet_server.cpp
  src/wallet_signer_setup.cpp
  src/wallet_spend.cpp
  src/wallet_state_files.cpp
  src/wallet_unlock.cpp
  src/wallet_vault_store.cpp)
target_include_directories(specie_walletd
                           PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/src)
target_link_libraries(
  specie_walletd PUBLIC walletcore specie_rpc specie_libevent specie_signer
                        specie_translation_shim)
target_compile_options(specie_walletd PRIVATE -Wall -Wextra
                                              -Wno-unused-parameter -UNDEBUG)

add_executable(specie-walletd src/main.cpp)
target_link_libraries(specie-walletd PRIVATE specie_walletd)
target_compile_options(specie-walletd PRIVATE -Wall -Wextra
                                              -Wno-unused-parameter -UNDEBUG)

add_executable(specie-wallet-cli src/wallet_cli.cpp)
target_link_libraries(specie-wallet-cli PRIVATE specie_walletd)
target_compile_options(specie-wallet-cli PRIVATE -Wall -Wextra
                                                 -Wno-unused-parameter -UNDEBUG)

if(BUILD_TESTING)
  add_executable(real_chain_client_test test/real_chain_client_test.cpp)
  target_link_libraries(real_chain_client_test PRIVATE specie_walletd)
  target_compile_options(real_chain_client_test PRIVATE -w -UNDEBUG)
  add_test(NAME real_chain_client_test COMMAND real_chain_client_test)

  add_executable(walletd_smoke_test test/walletd_smoke_test.cpp)
  target_link_libraries(walletd_smoke_test PRIVATE specie_walletd)
  target_compile_options(walletd_smoke_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_smoke_test COMMAND walletd_smoke_test)
  add_test(
    NAME walletd_observer_cookie_test
    COMMAND python3 -I ${CMAKE_CURRENT_SOURCE_DIR}/test/walletd_observer_cookie_test.py $<TARGET_FILE:specie-walletd>)
  set_tests_properties(walletd_observer_cookie_test PROPERTIES RESOURCE_LOCK live_daemon TIMEOUT 60)
  if(TARGET check-fast)
    add_dependencies(check-fast specie-walletd)
  endif()

  add_library(walletd_fixture_installation OBJECT test/fixture_installation_directory.cpp)
  target_link_libraries(walletd_fixture_installation PRIVATE specie_walletd)
  add_executable(walletd_boot_fixture src/main.cpp $<TARGET_OBJECTS:walletd_fixture_installation>)
  target_link_libraries(walletd_boot_fixture PRIVATE specie_walletd)
  add_executable(walletd_seed_boot_test test/walletd_seed_boot_test.cpp)
  target_link_libraries(walletd_seed_boot_test PRIVATE specie_walletd)
  target_compile_options(walletd_seed_boot_test PRIVATE -w -UNDEBUG)
  target_compile_definitions(
    walletd_seed_boot_test
    PRIVATE SPECIE_WALLETD_BIN="$<TARGET_FILE:walletd_boot_fixture>")
  add_dependencies(walletd_seed_boot_test walletd_boot_fixture)
  add_test(NAME walletd_seed_boot_test COMMAND walletd_seed_boot_test)

  add_executable(walletd_lifecycle_test test/walletd_lifecycle_test.cpp)
  target_link_libraries(walletd_lifecycle_test PRIVATE specie_walletd)
  target_compile_options(walletd_lifecycle_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_lifecycle_test COMMAND walletd_lifecycle_test)

  add_executable(walletd_two_spend_test test/walletd_two_spend_test.cpp)
  target_link_libraries(walletd_two_spend_test PRIVATE specie_walletd)
  target_compile_options(walletd_two_spend_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_two_spend_test COMMAND walletd_two_spend_test)
  set_tests_properties(walletd_two_spend_test PROPERTIES LABELS "slow")

  add_executable(walletd_sign_gate_test test/walletd_sign_gate_test.cpp)
  target_link_libraries(walletd_sign_gate_test PRIVATE specie_walletd)
  target_compile_options(walletd_sign_gate_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_sign_gate_test COMMAND walletd_sign_gate_test)
  set_tests_properties(walletd_sign_gate_test PROPERTIES LABELS "slow")

  add_executable(walletd_delegated_payment_test test/walletd_delegated_payment_test.cpp)
  target_link_libraries(walletd_delegated_payment_test PRIVATE specie_walletd)
  add_test(NAME walletd_delegated_payment_test COMMAND walletd_delegated_payment_test)
  if(TARGET check-fast)
    add_dependencies(check-fast walletd_delegated_payment_test)
  endif()

  add_executable(walletd_receive_gap_test test/walletd_receive_gap_test.cpp)
  target_link_libraries(walletd_receive_gap_test PRIVATE specie_walletd)
  target_compile_definitions(walletd_receive_gap_test PRIVATE
    SPECIE_SWEEP_TREE_FIXTURE="${CMAKE_SOURCE_DIR}/wallet/walletd/test/fixtures/sweepowner_tree0_near_reserve.bin")
  add_test(NAME walletd_receive_gap_test COMMAND walletd_receive_gap_test)

  add_executable(walletd_mempool_fence_test test/walletd_mempool_fence_test.cpp)
  target_link_libraries(walletd_mempool_fence_test PRIVATE specie_walletd)
  add_test(NAME walletd_mempool_fence_test COMMAND walletd_mempool_fence_test)

  add_executable(walletd_rescan_rpc_test test/walletd_rescan_rpc_test.cpp)
  target_link_libraries(walletd_rescan_rpc_test PRIVATE specie_walletd)
  target_compile_options(walletd_rescan_rpc_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_rescan_rpc_test COMMAND walletd_rescan_rpc_test)

  add_executable(walletd_rescan_floor_test test/walletd_rescan_floor_test.cpp)
  target_link_libraries(walletd_rescan_floor_test PRIVATE specie_walletd)
  target_compile_options(walletd_rescan_floor_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_rescan_floor_test COMMAND walletd_rescan_floor_test)

  add_executable(walletd_sweepowner_rpc_test
                 test/walletd_sweepowner_rpc_test.cpp)
  target_link_libraries(walletd_sweepowner_rpc_test PRIVATE specie_walletd)
  target_compile_options(walletd_sweepowner_rpc_test PRIVATE -w -UNDEBUG)
  target_compile_definitions(
    walletd_sweepowner_rpc_test
    PRIVATE
      SPECIE_SWEEP_TREE_FIXTURE="${CMAKE_SOURCE_DIR}/wallet/walletd/test/fixtures/sweepowner_tree0_near_reserve.bin"
  )
  add_test(NAME walletd_sweepowner_rpc_test COMMAND walletd_sweepowner_rpc_test)
  set_tests_properties(walletd_sweepowner_rpc_test
                       PROPERTIES LABELS "slow;nightly" TIMEOUT 600)

  add_executable(walletd_expiry_unfreeze_test
                 test/walletd_expiry_unfreeze_test.cpp)
  target_link_libraries(walletd_expiry_unfreeze_test PRIVATE specie_walletd)
  target_compile_options(walletd_expiry_unfreeze_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_expiry_unfreeze_test
           COMMAND walletd_expiry_unfreeze_test)
  add_executable(walletd_recovery_leaf_journal_test test/walletd_recovery_leaf_journal_test.cpp)
  target_link_libraries(walletd_recovery_leaf_journal_test PRIVATE specie_walletd)
  add_test(NAME walletd_recovery_leaf_journal_test COMMAND walletd_recovery_leaf_journal_test)

  add_executable(walletd_vault_freeze_transfer_test test/walletd_vault_freeze_transfer_test.cpp)
  target_link_libraries(walletd_vault_freeze_transfer_test PRIVATE specie_walletd)
  add_test(NAME walletd_vault_freeze_transfer_test COMMAND walletd_vault_freeze_transfer_test)

  add_executable(walletd_recovery_preview_test test/walletd_recovery_preview_test.cpp)
  target_link_libraries(walletd_recovery_preview_test PRIVATE specie_walletd)
  add_test(NAME walletd_recovery_preview_test COMMAND walletd_recovery_preview_test)
  add_executable(walletd_recovery_sign_test test/walletd_recovery_sign_test.cpp)
  target_link_libraries(walletd_recovery_sign_test PRIVATE specie_walletd)
  add_test(NAME walletd_recovery_sign_test COMMAND walletd_recovery_sign_test)
  set_tests_properties(walletd_recovery_sign_test PROPERTIES TIMEOUT 270)

  add_executable(walletd_recovery_review_test test/walletd_recovery_review_test.cpp)
  target_link_libraries(walletd_recovery_review_test PRIVATE specie_walletd)
  add_test(NAME walletd_recovery_review_test COMMAND walletd_recovery_review_test)
  set_tests_properties(walletd_recovery_review_test PROPERTIES TIMEOUT 360)

  add_executable(walletd_handoff_move_test test/walletd_handoff_move_test.cpp)
  target_link_libraries(walletd_handoff_move_test PRIVATE specie_walletd)
  add_test(NAME walletd_handoff_move_test COMMAND walletd_handoff_move_test)

  add_executable(walletd_handoff_retirement_test test/walletd_handoff_retirement_test.cpp)
  target_link_libraries(walletd_handoff_retirement_test PRIVATE specie_walletd)
  add_test(NAME walletd_handoff_retirement_test COMMAND walletd_handoff_retirement_test)

  add_executable(walletd_handoff_state_test test/walletd_handoff_state_test.cpp)
  target_link_libraries(walletd_handoff_state_test PRIVATE specie_walletd)
  add_test(NAME walletd_handoff_state_test COMMAND walletd_handoff_state_test)

  add_executable(walletd_handoff_receiver_test test/walletd_handoff_receiver_test.cpp)
  target_link_libraries(walletd_handoff_receiver_test PRIVATE specie_walletd)
  add_test(NAME walletd_handoff_receiver_test COMMAND walletd_handoff_receiver_test)

  add_executable(walletd_reservation_restart_test test/walletd_reservation_restart_test.cpp)
  target_link_libraries(walletd_reservation_restart_test PRIVATE specie_walletd)
  add_test(NAME walletd_reservation_restart_test COMMAND walletd_reservation_restart_test)

  add_executable(walletd_slotless_payment_test test/walletd_slotless_payment_test.cpp)
  target_link_libraries(walletd_slotless_payment_test PRIVATE specie_walletd)
  add_test(NAME walletd_slotless_payment_test COMMAND walletd_slotless_payment_test)

  add_executable(walletd_payment_status_test
                 test/walletd_payment_status_test.cpp)
  target_link_libraries(walletd_payment_status_test PRIVATE specie_walletd)
  target_compile_options(walletd_payment_status_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_payment_status_test
           COMMAND walletd_payment_status_test)
  add_test(NAME walletd_restart_before_broadcast_test
           COMMAND walletd_payment_status_test --restart-before-broadcast)
  add_test(NAME walletd_twin_replay_restart_test
           COMMAND walletd_payment_status_test --restart-with-twins)
  add_executable(walletd_vault_freshness_test
                 test/walletd_vault_freshness_test.cpp)
  target_link_libraries(walletd_vault_freshness_test PRIVATE specie_walletd)
  target_compile_options(walletd_vault_freshness_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_vault_freshness_test
           COMMAND walletd_vault_freshness_test)
  add_executable(walletd_freshness_unavailable_test
                 test/walletd_freshness_unavailable_test.cpp)
  target_link_libraries(walletd_freshness_unavailable_test PRIVATE specie_walletd)
  target_compile_options(walletd_freshness_unavailable_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_freshness_unavailable_test
           COMMAND walletd_freshness_unavailable_test)
  add_executable(walletd_freshness_blackbox_test test/walletd_freshness_blackbox_test.cpp)
  target_link_libraries(walletd_freshness_blackbox_test PRIVATE specie_walletd)
  target_compile_options(walletd_freshness_blackbox_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_freshness_blackbox_test COMMAND walletd_freshness_blackbox_test)
  add_executable(walletd_model_replay_test test/walletd_model_replay_test.cpp)
  target_link_libraries(walletd_model_replay_test PRIVATE specie_walletd)
  target_compile_options(walletd_model_replay_test PRIVATE -w -UNDEBUG)
  target_compile_definitions(walletd_model_replay_test PRIVATE MODEL_TRACES_PATH="${CMAKE_SOURCE_DIR}/wallet/model/replay_traces.json")
  add_test(NAME walletd_model_replay_test COMMAND walletd_model_replay_test "${CMAKE_SOURCE_DIR}/wallet/model/replay_traces.json" 25)
  add_test(NAME walletd_model_replay_full COMMAND walletd_model_replay_test "${CMAKE_SOURCE_DIR}/wallet/model/replay_traces.json")
  set_tests_properties(walletd_model_replay_full PROPERTIES LABELS "slow;nightly" TIMEOUT 1800)
  add_test(NAME wallet_model_selftest
           COMMAND python3 -I ${CMAKE_SOURCE_DIR}/wallet/model/vault_state_model.py --selftest --depth 4 --walks 5000)

  add_executable(walletd_change_salt_test test/walletd_change_salt_test.cpp)
  target_link_libraries(walletd_change_salt_test PRIVATE specie_walletd)
  target_compile_options(walletd_change_salt_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_change_salt_test COMMAND walletd_change_salt_test)

  add_executable(walletd_sync_tick_test test/walletd_sync_tick_test.cpp)
  target_link_libraries(walletd_sync_tick_test PRIVATE specie_walletd)
  target_compile_options(walletd_sync_tick_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_sync_tick_test COMMAND walletd_sync_tick_test)

  add_executable(walletd_chain_fork_test test/walletd_chain_fork_test.cpp)
  target_link_libraries(walletd_chain_fork_test PRIVATE specie_walletd)
  target_compile_options(walletd_chain_fork_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_chain_fork_test COMMAND walletd_chain_fork_test)

  add_executable(walletd_rpc_serialization_test
                 test/walletd_rpc_serialization_test.cpp)
  target_link_libraries(walletd_rpc_serialization_test PRIVATE specie_walletd)
  target_compile_options(walletd_rpc_serialization_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_rpc_serialization_test
           COMMAND walletd_rpc_serialization_test)

  add_executable(walletd_backup_pending_test
                 test/walletd_backup_pending_test.cpp)
  target_link_libraries(walletd_backup_pending_test PRIVATE specie_walletd)
  target_compile_options(walletd_backup_pending_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_backup_pending_test COMMAND walletd_backup_pending_test)

  add_executable(walletd_idle_lock_test test/walletd_idle_lock_test.cpp)
  target_link_libraries(walletd_idle_lock_test PRIVATE specie_walletd)
  target_compile_options(walletd_idle_lock_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_idle_lock_test COMMAND walletd_idle_lock_test)

  add_executable(walletd_invoice_salt_test test/walletd_invoice_salt_test.cpp)
  target_link_libraries(walletd_invoice_salt_test PRIVATE specie_walletd)
  target_compile_options(walletd_invoice_salt_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_invoice_salt_test COMMAND walletd_invoice_salt_test)

  add_executable(walletd_listcoins_status_test
                 test/walletd_listcoins_status_test.cpp)
  target_link_libraries(walletd_listcoins_status_test PRIVATE specie_walletd)
  target_compile_options(walletd_listcoins_status_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_listcoins_status_test
           COMMAND walletd_listcoins_status_test)

  add_executable(walletd_bridge_recovery_risk_test
                 test/walletd_bridge_recovery_risk_test.cpp)
  target_link_libraries(walletd_bridge_recovery_risk_test
                        PRIVATE specie_walletd)
  target_compile_options(walletd_bridge_recovery_risk_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_bridge_recovery_risk_test
           COMMAND walletd_bridge_recovery_risk_test)

  add_executable(walletd_anti_rollback_test test/walletd_anti_rollback_test.cpp)
  target_link_libraries(walletd_anti_rollback_test PRIVATE specie_walletd)
  target_compile_options(walletd_anti_rollback_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_anti_rollback_test COMMAND walletd_anti_rollback_test)
  set_tests_properties(walletd_anti_rollback_test PROPERTIES LABELS "slow")

  add_executable(walletd_change_tracking_test
                 test/walletd_change_tracking_test.cpp)
  target_link_libraries(walletd_change_tracking_test PRIVATE specie_walletd)
  target_compile_options(walletd_change_tracking_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_change_tracking_test
           COMMAND walletd_change_tracking_test)
  set_tests_properties(walletd_change_tracking_test PROPERTIES LABELS "slow")

  add_executable(walletd_mining_gate_test test/walletd_mining_gate_test.cpp)
  target_link_libraries(walletd_mining_gate_test PRIVATE specie_walletd)
  target_compile_options(walletd_mining_gate_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_mining_gate_test COMMAND walletd_mining_gate_test)
  set_tests_properties(walletd_mining_gate_test PROPERTIES LABELS "slow")

  add_executable(walletd_coins_to_units_test
                 test/walletd_coins_to_units_test.cpp)
  target_link_libraries(walletd_coins_to_units_test PRIVATE specie_walletd)
  target_compile_options(walletd_coins_to_units_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_coins_to_units_test COMMAND walletd_coins_to_units_test)

  add_executable(walletd_owner_expansion_test
                 test/walletd_owner_expansion_test.cpp)
  target_link_libraries(walletd_owner_expansion_test PRIVATE specie_walletd)
  target_compile_options(walletd_owner_expansion_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_owner_expansion_test
           COMMAND walletd_owner_expansion_test)
  set_tests_properties(walletd_owner_expansion_test PROPERTIES LABELS "slow")

  add_executable(walletd_reemit_test test/walletd_reemit_test.cpp)
  target_link_libraries(walletd_reemit_test PRIVATE specie_walletd)
  target_compile_options(walletd_reemit_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_reemit_test COMMAND walletd_reemit_test)
  set_tests_properties(walletd_reemit_test PROPERTIES LABELS "slow")

  add_executable(walletd_mnemonic_test test/walletd_mnemonic_test.cpp)
  target_link_libraries(walletd_mnemonic_test PRIVATE specie_walletd)
  target_compile_options(walletd_mnemonic_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_mnemonic_test COMMAND walletd_mnemonic_test)
  set_tests_properties(walletd_mnemonic_test PROPERTIES LABELS "slow")

  add_executable(wallet_cli_convert_test test/wallet_cli_convert_test.cpp)
  target_link_libraries(wallet_cli_convert_test PRIVATE specie_walletd)
  target_compile_options(wallet_cli_convert_test PRIVATE -w -UNDEBUG)
  add_test(NAME wallet_cli_convert_test COMMAND wallet_cli_convert_test)

  add_executable(wallet_cli_rpc_test test/wallet_cli_rpc_test.cpp)
  target_link_libraries(wallet_cli_rpc_test PRIVATE specie_walletd)
  target_compile_options(wallet_cli_rpc_test PRIVATE -w -UNDEBUG)
  target_compile_definitions(
    wallet_cli_rpc_test
    PRIVATE SPECIE_WALLET_CLI_BIN="$<TARGET_FILE:specie-wallet-cli>")
  add_dependencies(wallet_cli_rpc_test specie-wallet-cli)
  add_test(NAME wallet_cli_rpc_test COMMAND wallet_cli_rpc_test)
  set_tests_properties(wallet_cli_rpc_test PROPERTIES LABELS "slow")

  add_executable(walletd_rebroadcast_test test/walletd_rebroadcast_test.cpp)
  target_link_libraries(walletd_rebroadcast_test PRIVATE specie_walletd)
  target_compile_options(walletd_rebroadcast_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_rebroadcast_test COMMAND walletd_rebroadcast_test)

  add_executable(walletd_recovery_marker_test
                 test/walletd_recovery_marker_test.cpp)
  target_link_libraries(walletd_recovery_marker_test PRIVATE specie_walletd)
  target_compile_options(walletd_recovery_marker_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_recovery_marker_test
           COMMAND walletd_recovery_marker_test)

  add_executable(walletd_datadir_lock_test test/walletd_datadir_lock_test.cpp)
  target_link_libraries(walletd_datadir_lock_test PRIVATE specie_walletd)
  target_compile_options(walletd_datadir_lock_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_datadir_lock_test COMMAND walletd_datadir_lock_test)

  add_executable(walletd_passive_backup_test test/walletd_passive_backup_test.cpp)
  target_link_libraries(walletd_passive_backup_test PRIVATE specie_walletd)
  target_compile_options(walletd_passive_backup_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_passive_backup_test COMMAND walletd_passive_backup_test)

  add_executable(walletd_vault_replicas_test test/walletd_vault_replicas_test.cpp)
  target_link_libraries(walletd_vault_replicas_test PRIVATE specie_walletd)
  add_test(NAME walletd_vault_replicas_test COMMAND walletd_vault_replicas_test)

  add_executable(walletd_installation_identity_test test/walletd_installation_identity_test.cpp)
  target_link_libraries(walletd_installation_identity_test PRIVATE specie_walletd)
  target_compile_definitions(walletd_installation_identity_test PRIVATE SPECIE_WALLETD_BIN="$<TARGET_FILE:walletd_boot_fixture>")
  add_dependencies(walletd_installation_identity_test walletd_boot_fixture)
  add_test(NAME walletd_installation_identity_test COMMAND walletd_installation_identity_test)

  add_executable(walletd_vault_test test/walletd_vault_test.cpp)
  target_link_libraries(walletd_vault_test PRIVATE specie_walletd)
  target_compile_options(walletd_vault_test PRIVATE -w -UNDEBUG)
  target_compile_definitions(
    walletd_vault_test
    PRIVATE
      SPECIE_WALLET_KATS="${CMAKE_SOURCE_DIR}/conformance/wallet_kats.json")
  add_test(NAME walletd_vault_test COMMAND walletd_vault_test)

  add_executable(walletd_lost_freeze_test test/walletd_lost_freeze_test.cpp)
  target_link_libraries(walletd_lost_freeze_test PRIVATE specie_walletd)
  target_compile_options(walletd_lost_freeze_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_lost_freeze_test COMMAND walletd_lost_freeze_test)

  add_executable(walletd_kdf_derive_test test/walletd_kdf_derive_test.cpp)
  target_link_libraries(walletd_kdf_derive_test PRIVATE specie_walletd)
  target_compile_options(walletd_kdf_derive_test PRIVATE -w -UNDEBUG)
  target_compile_definitions(
    walletd_kdf_derive_test
    PRIVATE
      SPECIE_WALLET_KATS="${CMAKE_SOURCE_DIR}/conformance/wallet_kats.json")
  add_test(NAME walletd_kdf_derive_test COMMAND walletd_kdf_derive_test)

  add_executable(walletd_sig_leaf_kat_test test/walletd_sig_leaf_kat_test.cpp)
  target_link_libraries(walletd_sig_leaf_kat_test PRIVATE specie_walletd)
  target_compile_options(walletd_sig_leaf_kat_test PRIVATE -w -UNDEBUG)
  target_compile_definitions(
    walletd_sig_leaf_kat_test
    PRIVATE
      SPECIE_WALLET_KATS="${CMAKE_SOURCE_DIR}/conformance/wallet_kats.json")
  add_test(NAME walletd_sig_leaf_kat_test COMMAND walletd_sig_leaf_kat_test)
  set_tests_properties(walletd_sig_leaf_kat_test PROPERTIES LABELS "slow")

  add_executable(walletd_binding_test test/walletd_binding_test.cpp)
  target_link_libraries(walletd_binding_test PRIVATE specie_walletd)
  target_compile_options(walletd_binding_test PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_binding_test COMMAND walletd_binding_test)
  set_tests_properties(walletd_binding_test PROPERTIES LABELS "slow")

  add_executable(walletd_behavioral_harness test/walletd_behavioral_harness.cpp)
  target_link_libraries(walletd_behavioral_harness PRIVATE specie_walletd)
  target_compile_options(walletd_behavioral_harness PRIVATE -w -UNDEBUG)
  add_test(NAME walletd_behavioral_harness COMMAND walletd_behavioral_harness)
  set_tests_properties(walletd_behavioral_harness PROPERTIES LABELS "slow")

  add_executable(node_tx_test test/node_tx_test.cpp)
  target_link_libraries(node_tx_test PRIVATE specie_walletd)
  target_compile_options(node_tx_test PRIVATE -w -UNDEBUG)
  add_test(NAME node_tx_test COMMAND node_tx_test)

  add_executable(real_e2e_test test/real_e2e_test.cpp)
  target_link_libraries(real_e2e_test PRIVATE specie_walletd)
  target_compile_options(real_e2e_test PRIVATE -w -UNDEBUG)
  add_test(
    NAME real_e2e_test
    COMMAND real_e2e_test
    WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})

  add_executable(walletd_restore_fence_e2e_test
                 test/walletd_restore_fence_e2e_test.cpp)
  target_link_libraries(walletd_restore_fence_e2e_test PRIVATE specie_walletd)
  target_compile_options(walletd_restore_fence_e2e_test PRIVATE -w -UNDEBUG)
  add_test(
    NAME walletd_restore_fence_e2e_test
    COMMAND walletd_restore_fence_e2e_test
    WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
  set_tests_properties(walletd_restore_fence_e2e_test PROPERTIES LABELS "slow")

  add_executable(real_e2e_keygen_test test/real_e2e_keygen_test.cpp)
  target_link_libraries(real_e2e_keygen_test PRIVATE specie_walletd)
  target_compile_options(real_e2e_keygen_test PRIVATE -w -UNDEBUG)
  add_test(
    NAME real_e2e_keygen_test
    COMMAND real_e2e_keygen_test
    WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
  set_tests_properties(real_e2e_keygen_test PROPERTIES LABELS "acceptance"
                                                       TIMEOUT 900)

  add_executable(walletd_stack_verify test/walletd_stack_verify.cpp)
  target_link_libraries(walletd_stack_verify PRIVATE specie_walletd)
  target_compile_options(walletd_stack_verify PRIVATE -w -UNDEBUG)
  add_test(
    NAME walletd_stack_verify
    COMMAND walletd_stack_verify
    WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
  set_tests_properties(walletd_stack_verify PROPERTIES LABELS "acceptance" TIMEOUT
                                                  900)

  set_property(TEST walletd_seed_boot_test wallet_model_selftest walletd_invoice_salt_test
               APPEND PROPERTY LABELS slow)

  # Daemon readiness, unlock RPCs and the idle-poll loop have wall-clock deadlines.
  set_tests_properties(walletd_seed_boot_test walletd_lifecycle_test walletd_idle_lock_test
                       PROPERTIES RUN_SERIAL TRUE)

  get_property(
    _walletd_tests
    DIRECTORY
    PROPERTY TESTS)
  if(_walletd_tests)
    # Model devices choose their own identity. Live boot tests supply an isolated
    # installation shared by their daemon processes. Production resolves the OS account.
    foreach(_t IN LISTS _walletd_tests)
      if(TARGET ${_t})
        target_sources(${_t} PRIVATE $<TARGET_OBJECTS:walletd_fixture_installation>)
      endif()
    endforeach()
    set_tests_properties(${_walletd_tests}
                         PROPERTIES ENVIRONMENT "SPECIE_AT_REST_FAST_KDF=1;SPECIE_TEST_TREE_CACHE=${CMAKE_BINARY_DIR}/test-tree-cache")
    set(_walletd_live_daemon_tests
        walletd_smoke_test walletd_reemit_test walletd_mnemonic_test walletd_idle_lock_test
        walletd_sync_tick_test walletd_seed_boot_test real_chain_client_test walletd_sign_gate_test
        walletd_two_spend_test walletd_lifecycle_test walletd_mining_gate_test walletd_rebroadcast_test
        walletd_anti_rollback_test walletd_change_tracking_test walletd_owner_expansion_test
        walletd_rpc_serialization_test walletd_restore_fence_e2e_test real_e2e_test real_e2e_keygen_test
        wallet_cli_rpc_test)
    foreach(_t IN LISTS _walletd_live_daemon_tests)
      if(TARGET ${_t})
        set_tests_properties(${_t} PROPERTIES RESOURCE_LOCK live_daemon)
      endif()
    endforeach()
  endif()
endif()

if(TARGET check-fast)
  specie_register_test_targets()
endif()
