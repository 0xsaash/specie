# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
# Top-level CMake build for the Specie node, wallet daemon and indexer.
# Requires C++20 with std::format, keeps assertions on in every build type, and places all outputs
# in the build directory root. Options: BUILD_TESTING, SPECIE_BUILD_WALLET, SPECIE_BUILD_TOOLS.

cmake_minimum_required(VERSION 3.22)
project(
  Specie
  VERSION 0.1.0
  LANGUAGES C CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_POSITION_INDEPENDENT_CODE ON)
include(CheckCXXSourceCompiles)
check_cxx_source_compiles(
  "#include <format>\nint main() { return std::format(\"{}\", 42).empty(); }"
  SPECIE_HAVE_STD_FORMAT)
if(NOT SPECIE_HAVE_STD_FORMAT)
  message(FATAL_ERROR "A C++20 standard library with std::format is required (for example GCC 13 or newer); ci/install_deps.sh installs it.")
endif()
if(NOT CMAKE_BUILD_TYPE AND NOT CMAKE_CONFIGURATION_TYPES)
  set(CMAKE_BUILD_TYPE
      Release
      CACHE STRING "Build configuration" FORCE)
endif()

# One output directory shared by CLI users, functional tests and CI.
set(CMAKE_RUNTIME_OUTPUT_DIRECTORY "${PROJECT_BINARY_DIR}")
set(CMAKE_ARCHIVE_OUTPUT_DIRECTORY "${PROJECT_BINARY_DIR}")
set(CMAKE_LIBRARY_OUTPUT_DIRECTORY "${PROJECT_BINARY_DIR}")
option(BUILD_TESTING "Build and register tests" OFF)
option(SPECIE_BUILD_WALLET "Build the wallet daemon and indexer" ON)
option(SPECIE_BUILD_TOOLS "Build anchor maintenance tools" OFF)
if(BUILD_TESTING)
  enable_testing()
  add_compile_definitions(SPECIE_TEST_SEAMS)
endif()
include(cmake/Dependencies.cmake)

include(cmake/GeneratedHeaders.cmake)
include(cmake/BitcoinShell.cmake)
include(cmake/Libevent.cmake)
include(cmake/Secp256k1.cmake)
include(cmake/Rust.cmake)

# Assertions stay enabled in Release: the node and the vendored Bitcoin headers rely on them.
add_compile_options(-UNDEBUG)
if(CMAKE_CXX_COMPILER_ID MATCHES "Clang")
  add_compile_options(-Werror=thread-safety)
  set(SPECIE_QUIET_EXCEPT_SWITCH -Wno-everything -Werror=switch)
else()
  set(SPECIE_QUIET_EXCEPT_SWITCH -Wswitch -Werror=switch)
endif()
include_directories(BEFORE "${PROJECT_SOURCE_DIR}" "${PROJECT_SOURCE_DIR}/node"
                    "${PROJECT_SOURCE_DIR}/node/src" "${PROJECT_SOURCE_DIR}/node/consensus")

include(ProcessorCount)
ProcessorCount(SPECIE_NPROC)
if(NOT SPECIE_NPROC)
  set(SPECIE_NPROC 2)
endif()

if(BUILD_TESTING)
  include(cmake/Testing.cmake)
endif()

set(SPECIE_GEN_TEST_DIR "${PROJECT_BINARY_DIR}/gen_test")
add_subdirectory(node)
add_subdirectory(miner)
if(SPECIE_BUILD_WALLET)
  add_subdirectory(wallet/core)
  add_subdirectory(wallet/walletd)
  add_subdirectory(wallet/indexer)
endif()
