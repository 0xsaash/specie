# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
# Wires the Rust prover components into the CMake build.
# Checks that the validity prover and fold sources are the in-tree directories, then builds (or
# takes prebuilt) the validity prover static library (tests only) and the fold verifier shared
# library with the specie-proverd daemon for the chosen CPU profile, plus daemon builds for any
# further profiles in SPECIE_PROVERD_PROFILES.
# Exposes the specie_prover and specie_fold imported targets and adds the fold library to the RPATH.

set(SPECIE_PROVER_DIR
    "${CMAKE_SOURCE_DIR}/prover/validity"
    CACHE PATH "In-tree prover source")
set(SPECIE_FOLD_DIR
    "${CMAKE_SOURCE_DIR}/prover/fold"
    CACHE PATH "In-tree fold source")
file(REAL_PATH "${CMAKE_SOURCE_DIR}" _real_source_root)
foreach(_component PROVER FOLD)
  if(_component STREQUAL "PROVER")
    set(_component_dir "prover/validity")
  else()
    set(_component_dir "prover/fold")
  endif()
  file(REAL_PATH "${CMAKE_SOURCE_DIR}/${_component_dir}" _expected_source)
  file(REAL_PATH "${SPECIE_${_component}_DIR}" _selected_source)
  if(NOT _expected_source STREQUAL "${_real_source_root}/${_component_dir}")
    message(
      FATAL_ERROR
        "${_component_dir}/ must be a real in-tree directory, not a link outside this checkout")
  endif()
  if(NOT _selected_source STREQUAL _expected_source)
    message(
      FATAL_ERROR
        "SPECIE_${_component}_DIR must be this checkout's ${_component_dir}/: ${_expected_source}")
  endif()
  if(NOT EXISTS "${_expected_source}/Cargo.toml")
    message(FATAL_ERROR "In-tree ${_component_dir}/Cargo.toml is missing")
  endif()
endforeach()
set(SPECIE_PROVER_PREBUILT
    ""
    CACHE FILEPATH "Pinned prebuilt libspecie_prover.a; when set, cargo is skipped")

set(SPECIE_FOLD_PREBUILT "" CACHE FILEPATH "Prebuilt fold verifier; skip the Cargo build")
set(SPECIE_FOLD_CPU_PROFILE baseline CACHE STRING "Fold CPU profile: baseline, avx2 or avx512")
set_property(CACHE SPECIE_FOLD_CPU_PROFILE PROPERTY STRINGS baseline avx2 avx512)
if(NOT SPECIE_FOLD_CPU_PROFILE MATCHES "^(baseline|avx2|avx512)$")
  message(FATAL_ERROR "SPECIE_FOLD_CPU_PROFILE must be baseline, avx2 or avx512")
endif()
if(NOT SPECIE_FOLD_PREBUILT OR (BUILD_TESTING AND NOT SPECIE_PROVER_PREBUILT))
  find_program(SPECIE_CARGO NAMES cargo
    HINTS "$ENV{CARGO_HOME}/bin" "$ENV{HOME}/.cargo/bin" REQUIRED)
endif()

if(BUILD_TESTING)
  set(SPECIE_PROVER_TARGET_DIR
      "${SPECIE_PROVER_DIR}/target"
      CACHE PATH
            "cargo target-dir for the zk-prover staticlib build (reused crate cache by default)")
  if(NOT SPECIE_PROVER_TARGET_DIR STREQUAL "${CMAKE_SOURCE_DIR}/prover/validity/target")
    message(FATAL_ERROR "SPECIE_PROVER_TARGET_DIR must be this checkout's prover/validity/target")
  endif()
  if(SPECIE_PROVER_PREBUILT)
    set(SPECIE_PROVER_LIB "${SPECIE_PROVER_PREBUILT}")
    add_custom_target(specie_prover_build COMMENT "Using prebuilt validity prover")
  else()
    set(SPECIE_PROVER_LIB ${SPECIE_PROVER_TARGET_DIR}/release/libspecie_prover.a)
    add_custom_target(
      specie_prover_build
      BYPRODUCTS ${SPECIE_PROVER_LIB}
      COMMAND
        ${CMAKE_COMMAND} -E env MAKEFLAGS= "${SPECIE_CARGO}" build --locked --release --lib --manifest-path
        ${SPECIE_PROVER_DIR}/Cargo.toml --target-dir ${SPECIE_PROVER_TARGET_DIR}
      COMMENT "Building validity prover for differential tests"
      WORKING_DIRECTORY ${SPECIE_PROVER_DIR}
      VERBATIM)
  endif()
  add_library(specie_prover STATIC IMPORTED GLOBAL)
  set_target_properties(specie_prover PROPERTIES IMPORTED_LOCATION ${SPECIE_PROVER_LIB})
  add_dependencies(specie_prover specie_prover_build)
  if(APPLE)
    target_link_libraries(specie_prover INTERFACE "-framework CoreFoundation" "-framework Security")
  elseif(UNIX)
    target_link_libraries(specie_prover INTERFACE pthread dl m)
  endif()
endif()


set(_fold_target "${SPECIE_FOLD_DIR}/target")
set(_fold_features "")
if(SPECIE_FOLD_CPU_PROFILE STREQUAL "avx2")
  string(APPEND _fold_target "/avx2")
elseif(SPECIE_FOLD_CPU_PROFILE STREQUAL "avx512")
  string(APPEND _fold_target "/avx512")
  set(_fold_features --features simd-avx512)
endif()
set(SPECIE_FOLD_TARGET_DIR
    "${_fold_target}"
    CACHE PATH "cargo target-dir for the specie-fold cdylib build (reused crate cache by default)")
if(NOT SPECIE_FOLD_TARGET_DIR STREQUAL _fold_target)
  message(FATAL_ERROR "SPECIE_FOLD_TARGET_DIR must be ${_fold_target}; use a fresh build directory when changing profiles")
endif()
if(SPECIE_FOLD_PREBUILT)
  set(SPECIE_FOLD_LIB "${SPECIE_FOLD_PREBUILT}")
  add_custom_target(specie_fold_build COMMENT "Using prebuilt fold verifier")
else()
  find_program(SPECIE_BASH NAMES bash REQUIRED)
  get_filename_component(_cargo_bin "${SPECIE_CARGO}" DIRECTORY)
  set(SPECIE_FOLD_LIB
      ${SPECIE_FOLD_TARGET_DIR}/release/libspecie_fold${CMAKE_SHARED_LIBRARY_SUFFIX})
  add_custom_target(
    specie_fold_build
    BYPRODUCTS ${SPECIE_FOLD_LIB} "${SPECIE_FOLD_TARGET_DIR}/release/specie-proverd"
    COMMAND
      ${CMAKE_COMMAND} -E env --unset=RUSTFLAGS --unset=CARGO_ENCODED_RUSTFLAGS
      MAKEFLAGS= "PATH=${_cargo_bin}:$ENV{PATH}"
      "${SPECIE_BASH}" "${CMAKE_SOURCE_DIR}/cmake/with-cpu-profile.sh"
      "${SPECIE_FOLD_CPU_PROFILE}" "${SPECIE_CARGO}" build --locked --release -p specie-fold ${_fold_features} --lib --bin
      specie-proverd --manifest-path ${SPECIE_FOLD_DIR}/Cargo.toml --target-dir
      ${SPECIE_FOLD_TARGET_DIR}
    WORKING_DIRECTORY ${SPECIE_FOLD_DIR}
    COMMENT "Building fold verifier and prover daemon"
    VERBATIM)
endif()

# Extra specie-proverd builds for other CPU profiles; the node picks one per machine at start-up
# (node/src/consensus/fold/proverd_profile.hpp). Only the daemon is built for an extra profile; the
# linked verifier library stays on SPECIE_FOLD_CPU_PROFILE. Each profile has its own target dir.
set(SPECIE_PROVERD_PROFILES
    "${SPECIE_FOLD_CPU_PROFILE}"
    CACHE STRING "specie-proverd CPU profiles to build (list of baseline, avx2, avx512)")
set(SPECIE_PROVERD_PROFILE_TABLE "")
add_custom_target(specie_proverd_profiles)
add_dependencies(specie_proverd_profiles specie_fold_build)
if(NOT SPECIE_FOLD_PREBUILT)
  foreach(_p IN LISTS SPECIE_PROVERD_PROFILES)
    if(NOT _p MATCHES "^(baseline|avx2|avx512)$")
      message(FATAL_ERROR "SPECIE_PROVERD_PROFILES: unknown profile ${_p}")
    endif()
    set(_dir "${SPECIE_FOLD_DIR}/target")
    if(NOT _p STREQUAL "baseline")
      string(APPEND _dir "/${_p}")
    endif()
    string(APPEND SPECIE_PROVERD_PROFILE_TABLE "${_p}=${_dir}/release/specie-proverd,")
    if(_p STREQUAL SPECIE_FOLD_CPU_PROFILE)
      continue()
    endif()
    set(_features "")
    if(_p STREQUAL "avx512")
      set(_features --features simd-avx512)
    endif()
    add_custom_target(
      specie_proverd_build_${_p}
      BYPRODUCTS "${_dir}/release/specie-proverd"
      COMMAND
        ${CMAKE_COMMAND} -E env --unset=RUSTFLAGS --unset=CARGO_ENCODED_RUSTFLAGS
        MAKEFLAGS= "PATH=${_cargo_bin}:$ENV{PATH}"
        "${SPECIE_BASH}" "${CMAKE_SOURCE_DIR}/cmake/with-cpu-profile.sh"
        "${_p}" "${SPECIE_CARGO}" build --locked --release -p specie-fold ${_features} --bin
        specie-proverd --manifest-path ${SPECIE_FOLD_DIR}/Cargo.toml --target-dir ${_dir}
      WORKING_DIRECTORY ${SPECIE_FOLD_DIR}
      COMMENT "Building specie-proverd for the ${_p} CPU profile"
      VERBATIM)
    add_dependencies(specie_proverd_profiles specie_proverd_build_${_p})
  endforeach()
endif()
add_library(specie_fold SHARED IMPORTED GLOBAL)
set_target_properties(specie_fold PROPERTIES IMPORTED_LOCATION ${SPECIE_FOLD_LIB})
if(UNIX AND NOT APPLE)
  set_target_properties(specie_fold PROPERTIES IMPORTED_NO_SONAME TRUE)
endif()
add_dependencies(specie_fold specie_fold_build)
if(SPECIE_FOLD_PREBUILT)
  get_filename_component(_specie_fold_libdir "${SPECIE_FOLD_PREBUILT}" DIRECTORY)
  list(APPEND CMAKE_BUILD_RPATH "${_specie_fold_libdir}")
else()
  list(APPEND CMAKE_BUILD_RPATH "${SPECIE_FOLD_TARGET_DIR}/release")
endif()
