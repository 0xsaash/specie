# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
# Test-runner targets.
# Defines the check-fast target, which runs every CTest test not labelled slow, and a helper that
# makes check-fast depend on the binaries of those tests.

add_custom_target(
  check-fast
  COMMAND "${CMAKE_CTEST_COMMAND}" --test-dir "${PROJECT_BINARY_DIR}" -LE slow
          --output-on-failure -j "${SPECIE_NPROC}"
  USES_TERMINAL
  COMMENT "Running fast tests")

function(specie_register_test_targets)
  get_property(
    targets
    DIRECTORY
    PROPERTY BUILDSYSTEM_TARGETS)
  foreach(target IN LISTS targets)
    if(TEST "${target}")
      get_test_property("${target}" LABELS labels)
      if(NOT "slow" IN_LIST labels)
        add_dependencies(check-fast "${target}")
      endif()
    endif()
  endforeach()
endfunction()
