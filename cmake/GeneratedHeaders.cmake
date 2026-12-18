# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
# Configure-time drift checks for the generated consensus headers.
# Regenerates consensus_constants.h from conformance/consensus_constants.json and fold_vk.gen.h from
# the conformance fold verifying-key files, then compares each with the checked-in copy.
# A mismatch aborts configuration: both headers are generated and must never be hand-edited.

set_property(
  DIRECTORY
  APPEND
  PROPERTY CMAKE_CONFIGURE_DEPENDS
           "${PROJECT_SOURCE_DIR}/conformance/consensus_constants.json"
           "${PROJECT_SOURCE_DIR}/cmake/gen_consensus_constants.py"
           "${PROJECT_SOURCE_DIR}/node/src/consensus/consensus_constants.h"
           "${PROJECT_SOURCE_DIR}/cmake/gen_fold_vk.py"
           "${PROJECT_SOURCE_DIR}/conformance/mainnet/fold_vk.bin"
           "${PROJECT_SOURCE_DIR}/conformance/mainnet/fold_vk.json"
           "${PROJECT_SOURCE_DIR}/conformance/regtest/fold_vk.bin"
           "${PROJECT_SOURCE_DIR}/conformance/regtest/fold_vk.json"
           "${PROJECT_SOURCE_DIR}/node/src/consensus/fold/fold_vk.gen.h"
           "${PROJECT_SOURCE_DIR}/cmake/gen_release_profile_pin.py"
           "${PROJECT_SOURCE_DIR}/docs/spec/verifier-profile.json"
           "${PROJECT_SOURCE_DIR}/docs/spec/verifier-profile/release-common.bin"
           "${PROJECT_SOURCE_DIR}/node/src/consensus/fold/release_profile_pin.gen.h")

find_package(Python3 3.8 REQUIRED COMPONENTS Interpreter)
execute_process(
  COMMAND
    ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/cmake/gen_consensus_constants.py
    ${CMAKE_SOURCE_DIR}/conformance/consensus_constants.json
    ${CMAKE_BINARY_DIR}/cc-drift-check.h
  RESULT_VARIABLE _cc_gen_rc
  OUTPUT_QUIET)
if(_cc_gen_rc)
  message(FATAL_ERROR "gen_consensus_constants.py failed (rc=${_cc_gen_rc})")
endif()
execute_process(
  COMMAND
    ${CMAKE_COMMAND} -E compare_files
    ${CMAKE_SOURCE_DIR}/node/src/consensus/consensus_constants.h
    ${CMAKE_BINARY_DIR}/cc-drift-check.h
  RESULT_VARIABLE _cc_drift)
if(_cc_drift)
  message(
    FATAL_ERROR
      "consensus_constants.h DRIFTED from conformance/consensus_constants.json — it is AUTO-GENERATED, never "
      "hand-edited. Regenerate: python3 cmake/gen_consensus_constants.py conformance/consensus_constants.json "
      "node/src/consensus/consensus_constants.h")
endif()

execute_process(
  COMMAND
    ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/cmake/gen_fold_vk.py
    ${CMAKE_SOURCE_DIR}/conformance/mainnet/fold_vk.bin
    ${CMAKE_SOURCE_DIR}/conformance/mainnet/fold_vk.json
    ${CMAKE_BINARY_DIR}/fold-vk-drift-check.h
    ${CMAKE_SOURCE_DIR}/conformance/regtest/fold_vk.bin
    ${CMAKE_SOURCE_DIR}/conformance/regtest/fold_vk.json
  RESULT_VARIABLE _fvk_gen_rc
  OUTPUT_QUIET)
if(_fvk_gen_rc)
  message(FATAL_ERROR "gen_fold_vk.py failed (rc=${_fvk_gen_rc})")
endif()
execute_process(
  COMMAND
    ${CMAKE_COMMAND} -E compare_files
    ${CMAKE_SOURCE_DIR}/node/src/consensus/fold/fold_vk.gen.h
    ${CMAKE_BINARY_DIR}/fold-vk-drift-check.h
  RESULT_VARIABLE _fvk_drift)
if(_fvk_drift)
  message(
    FATAL_ERROR
      "fold_vk.gen.h DRIFTED from conformance/mainnet/fold_vk.{bin,json} — it is AUTO-GENERATED, never hand-edited. "
      "A stale embedded VK makes the node reject every valid aggregate. Regenerate: python3 "
      "cmake/gen_fold_vk.py conformance/mainnet/fold_vk.bin conformance/mainnet/fold_vk.json "
      "node/src/consensus/fold/fold_vk.gen.h conformance/regtest/fold_vk.bin conformance/regtest/fold_vk.json"
  )
endif()

execute_process(
  COMMAND
    ${Python3_EXECUTABLE} ${CMAKE_SOURCE_DIR}/cmake/gen_release_profile_pin.py
    ${CMAKE_SOURCE_DIR}/docs/spec/verifier-profile.json
    ${CMAKE_SOURCE_DIR}/docs/spec/verifier-profile/release-common.bin
    ${CMAKE_BINARY_DIR}/release-profile-pin-drift-check.h
  RESULT_VARIABLE _rpp_gen_rc
  OUTPUT_QUIET)
if(_rpp_gen_rc)
  message(FATAL_ERROR "gen_release_profile_pin.py failed (rc=${_rpp_gen_rc})")
endif()
execute_process(
  COMMAND
    ${CMAKE_COMMAND} -E compare_files
    ${CMAKE_SOURCE_DIR}/node/src/consensus/fold/release_profile_pin.gen.h
    ${CMAKE_BINARY_DIR}/release-profile-pin-drift-check.h
  RESULT_VARIABLE _rpp_drift)
if(_rpp_drift)
  message(
    FATAL_ERROR
      "release_profile_pin.gen.h DRIFTED from docs/spec/verifier-profile.json — it is AUTO-GENERATED, never "
      "hand-edited. Regenerate: python3 cmake/gen_release_profile_pin.py docs/spec/verifier-profile.json "
      "docs/spec/verifier-profile/release-common.bin node/src/consensus/fold/release_profile_pin.gen.h"
  )
endif()
