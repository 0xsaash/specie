# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
# Builds the vendored Bitcoin-derived shell: feature probes, generated build headers,
# the leveldb static library and the bitcoin_shell static library.
# Platform capabilities (entropy, fsync variants, sockets, sysctl, malloc tuning) are probed
# and written into bitcoin-build-config.h; the git revision is written into
# bitcoin-build-info.h and re-read when HEAD or the branch ref changes.

include(CheckCXXSymbolExists)
include(CheckCXXSourceCompiles)

set(BS_GEN ${CMAKE_BINARY_DIR}/bitcoin_shell_gen)
file(MAKE_DIRECTORY ${BS_GEN})

check_cxx_symbol_exists(getentropy "sys/random.h" HAVE_GETENTROPY_RAND)
check_cxx_symbol_exists(getrandom "sys/random.h" HAVE_GETRANDOM)
check_cxx_symbol_exists(fdatasync "unistd.h" HAVE_FDATASYNC)
check_cxx_symbol_exists(posix_fallocate "fcntl.h" HAVE_POSIX_FALLOCATE)
check_cxx_symbol_exists(F_FULLFSYNC "fcntl.h" HAVE_FULLFSYNC)
check_cxx_symbol_exists(O_CLOEXEC "fcntl.h" HAVE_O_CLOEXEC)
check_cxx_symbol_exists(fork "unistd.h" HAVE_DECL_FORK)
check_cxx_symbol_exists(pipe2 "unistd.h" HAVE_DECL_PIPE2)
check_cxx_symbol_exists(setsid "unistd.h" HAVE_DECL_SETSID)

check_cxx_source_compiles(
  "#include <sys/un.h>\nint main(){ struct sockaddr_un un; (void)sizeof(un); }"
  HAVE_SOCKADDR_UN)
check_cxx_source_compiles(
  "#include <ifaddrs.h>\nint main(){ struct ifaddrs* a=0; (void)a; }"
  HAVE_IFADDRS)
check_cxx_source_compiles(
  "#include <sys/types.h>\n#include <sys/sysctl.h>\nint main(){ int m[2]={0,0}; (void)m; }"
  HAVE_SYSCTL)
check_cxx_source_compiles(
  "#include <sys/types.h>\n#include <sys/sysctl.h>\nint main(){ int m=KERN_ARND; (void)m; }"
  HAVE_SYSCTL_ARND)
check_cxx_source_compiles(
  "#include <sys/auxv.h>\nint main(){ (void)getauxval(0); }"
  HAVE_STRONG_GETAUXVAL)
check_cxx_source_compiles(
  "#include <malloc.h>\nint main(){ (void)mallopt(M_ARENA_MAX,1); }"
  HAVE_MALLOPT_ARENA_MAX)
check_cxx_source_compiles(
  "#include <malloc.h>\nint main(){ (void)malloc_info(0,0); }" HAVE_MALLOC_INFO)
check_cxx_source_compiles(
  "#include <cstring>\nint main(){ char buf[16]; char* p = strerror_r(0, buf, sizeof(buf)); (void)p; }"
  STRERROR_R_CHAR_P)

set(CLIENT_VERSION_MAJOR ${PROJECT_VERSION_MAJOR})
set(CLIENT_VERSION_MINOR ${PROJECT_VERSION_MINOR})
set(CLIENT_VERSION_BUILD ${PROJECT_VERSION_PATCH})
set(CLIENT_VERSION_IS_RELEASE false)
set(CLIENT_VERSION_STRING "${PROJECT_VERSION}")
set(CLIENT_NAME "${PROJECT_NAME}")
set(CLIENT_BUGREPORT "")
set(COPYRIGHT_HOLDERS "The %s developers")
set(COPYRIGHT_HOLDERS_FINAL "The Bitcoin Core developers")
set(COPYRIGHT_YEAR 2026)

configure_file(${CMAKE_CURRENT_SOURCE_DIR}/cmake/bitcoin-build-config.h.in
               ${BS_GEN}/bitcoin-build-config.h @ONLY)

find_package(Git QUIET)
set(SPECIE_BUILD_REVISION "source-archive")
if(GIT_FOUND AND EXISTS "${PROJECT_SOURCE_DIR}/.git")
  execute_process(
    COMMAND "${GIT_EXECUTABLE}" rev-parse --short=12 HEAD
    WORKING_DIRECTORY "${PROJECT_SOURCE_DIR}"
    OUTPUT_VARIABLE _revision
    OUTPUT_STRIP_TRAILING_WHITESPACE ERROR_QUIET)
  if(_revision)
    set(SPECIE_BUILD_REVISION "${_revision}")
  endif()
  execute_process(
    COMMAND "${GIT_EXECUTABLE}" symbolic-ref -q HEAD
    WORKING_DIRECTORY "${PROJECT_SOURCE_DIR}"
    OUTPUT_VARIABLE _branch
    OUTPUT_STRIP_TRAILING_WHITESPACE ERROR_QUIET)
  foreach(ref HEAD packed-refs "${_branch}")
    if(ref)
      execute_process(
        COMMAND "${GIT_EXECUTABLE}" rev-parse --git-path "${ref}"
        WORKING_DIRECTORY "${PROJECT_SOURCE_DIR}"
        OUTPUT_VARIABLE _ref_path
        OUTPUT_STRIP_TRAILING_WHITESPACE ERROR_QUIET)
      if(_ref_path)
        get_filename_component(_ref_path "${_ref_path}" ABSOLUTE BASE_DIR
                               "${PROJECT_SOURCE_DIR}")
        if(EXISTS "${_ref_path}")
          set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${_ref_path}")
        endif()
      endif()
    endif()
  endforeach()
endif()
configure_file("${PROJECT_SOURCE_DIR}/cmake/bitcoin-build-info.h.in"
               "${BS_GEN}/bitcoin-build-info.h" @ONLY)

file(GLOB_RECURSE LEVELDB_SOURCES CONFIGURE_DEPENDS
     node/src/bitcoin_shell/leveldb/*.cc)
add_library(leveldb STATIC ${LEVELDB_SOURCES})
target_include_directories(
  leveldb
  PUBLIC node/src/bitcoin_shell/leveldb/include
  PRIVATE node/src/bitcoin_shell/leveldb)
target_compile_definitions(
  leveldb
  PRIVATE LEVELDB_PLATFORM_POSIX
          LEVELDB_IS_BIG_ENDIAN=0
          HAVE_CRC32C=0
          HAVE_SNAPPY=0
          HAVE_FDATASYNC=$<BOOL:${HAVE_FDATASYNC}>
          HAVE_FULLFSYNC=$<BOOL:${HAVE_FULLFSYNC}>
          HAVE_O_CLOEXEC=$<BOOL:${HAVE_O_CLOEXEC}>)
target_compile_options(leveldb PRIVATE -w -UNDEBUG)

set(BITCOIN_SHELL_SOURCES
    node/src/bitcoin_shell/crypto/sha256.cpp
    node/src/bitcoin_shell/util/strencodings.cpp
    node/src/bitcoin_shell/util/time.cpp
    node/src/bitcoin_shell/util/fs.cpp
    node/src/bitcoin_shell/clientversion.cpp
    node/src/bitcoin_shell/logging.cpp
    node/src/bitcoin_shell/random.cpp
    node/src/bitcoin_shell/sync.cpp
    node/src/bitcoin_shell/scheduler.cpp
    node/src/bitcoin_shell/common/args.cpp
    node/src/bitcoin_shell/netaddress.cpp
    node/src/bitcoin_shell/netbase.cpp
    node/src/bitcoin_shell/protocol.cpp
    node/src/bitcoin_shell/addrman.cpp
    node/src/bitcoin_shell/banman.cpp
    node/src/bitcoin_shell/net.cpp
    node/src/bitcoin_shell/validationinterface.cpp
    node/src/bitcoin_shell/dbwrapper.cpp
    node/src/bitcoin_shell/crypto/sha512.cpp
    node/src/bitcoin_shell/crypto/hex_base.cpp
    node/src/bitcoin_shell/crypto/chacha20.cpp
    node/src/bitcoin_shell/support/cleanse.cpp
    node/src/bitcoin_shell/support/lockedpool.cpp
    node/src/bitcoin_shell/util/string.cpp
    node/src/bitcoin_shell/util/fs_helpers.cpp
    node/src/bitcoin_shell/util/syserror.cpp
    node/src/bitcoin_shell/util/threadnames.cpp
    node/src/bitcoin_shell/util/check.cpp
    node/src/bitcoin_shell/crypto/siphash.cpp
    node/src/bitcoin_shell/randomenv.cpp
    node/src/bitcoin_shell/netgroup.cpp
    node/src/bitcoin_shell/util/asmap.cpp
    node/src/bitcoin_shell/streams.cpp
    node/src/bitcoin_shell/crypto/sha3.cpp
    node/src/bitcoin_shell/addrdb.cpp
    node/src/bitcoin_shell/common/bloom.cpp
    node/src/bitcoin_shell/util/threadinterrupt.cpp
    node/src/bitcoin_shell/util/signalinterrupt.cpp
    node/src/bitcoin_shell/util/tokenpipe.cpp
    node/src/bitcoin_shell/util/sock.cpp
    node/src/bitcoin_shell/util/chaintype.cpp
    node/src/bitcoin_shell/chainparams.cpp
    node/src/bitcoin_shell/chainparamsbase.cpp
    node/src/bitcoin_shell/kernel/chainparams.cpp
    node/src/bitcoin_shell/kernel/mempool_removal_reason.cpp
    node/src/bitcoin_shell/net_permissions.cpp
    node/src/bitcoin_shell/net_types.cpp
    node/src/bitcoin_shell/common/netif.cpp
    node/src/bitcoin_shell/common/settings.cpp
    node/src/bitcoin_shell/common/system.cpp
    node/src/bitcoin_shell/uint256.cpp
    node/src/bitcoin_shell/arith_uint256.cpp
    node/src/bitcoin_shell/node/interface_ui.cpp
    node/src/bitcoin_shell/deploymentinfo.cpp
    node/src/bitcoin_shell/univalue/lib/univalue.cpp
    node/src/bitcoin_shell/univalue/lib/univalue_get.cpp
    node/src/bitcoin_shell/univalue/lib/univalue_read.cpp
    node/src/bitcoin_shell/univalue/lib/univalue_write.cpp
    node/src/bitcoin_shell/consensus/merkle.cpp
    node/src/bitcoin_shell/primitives/block.cpp
    node/src/bitcoin_shell/primitives/transaction.cpp
    node/src/bitcoin_shell/script/script.cpp
    node/src/bitcoin_shell/script/solver.cpp
    node/src/bitcoin_shell/hash.cpp
    node/src/bitcoin_shell/node/eviction.cpp
    node/src/bitcoin_shell/node/connection_types.cpp
    node/src/bitcoin_shell/common/messages.cpp
    node/src/bitcoin_shell/i2p.cpp
    node/src/bitcoin_shell/util/thread.cpp
    node/src/bitcoin_shell/crypto/hmac_sha512.cpp
    node/src/bitcoin_shell/crypto/ripemd160.cpp
    node/src/bitcoin_shell/util/exception.cpp
    node/src/bitcoin_shell/util/readwritefile.cpp
    node/src/bitcoin_shell/httpserver.cpp
    node/src/bitcoin_shell/common/url.cpp
    node/src/bitcoin_shell/httprpc.cpp
    node/src/bitcoin_shell/rpc/server.cpp
    node/src/bitcoin_shell/rpc/request.cpp
    node/src/bitcoin_shell/rpc/util.cpp
    node/src/bitcoin_shell/rpc/client.cpp
    node/src/bitcoin_shell/common/config.cpp
    node/src/bitcoin_shell/util/moneystr.cpp
    node/src/bitcoin_shell/init/common.cpp
    node/src/bitcoin_shell/script/parsing.cpp
    node/src/bitcoin_shell/crypto/hmac_sha256.cpp
    node/src/bitcoin_shell/torcontrol.cpp
    node/src/bitcoin_shell/key.cpp
    node/src/bitcoin_shell/pubkey.cpp
    node/src/bitcoin_shell/bip324.cpp
    node/src/bitcoin_shell/crypto/chacha20poly1305.cpp
    node/src/bitcoin_shell/crypto/hkdf_sha256_32.cpp
    node/src/bitcoin_shell/crypto/poly1305.cpp)

add_library(bitcoin_shell STATIC ${BITCOIN_SHELL_SOURCES})
target_include_directories(
  bitcoin_shell
  PUBLIC node/src/bitcoin_shell node/src/bitcoin_shell/leveldb/include
         node/src/bitcoin_shell/univalue/include ${BS_GEN})
target_include_directories(bitcoin_shell
                           PRIVATE node/third_party/secp256k1/include)
target_link_libraries(bitcoin_shell PUBLIC secp256k1)
target_compile_definitions(bitcoin_shell PRIVATE DISABLE_OPTIMIZED_SHA256)
target_compile_options(bitcoin_shell PRIVATE -w -UNDEBUG)
target_link_libraries(bitcoin_shell PUBLIC leveldb specie_libevent)
