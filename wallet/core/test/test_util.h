// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Minimal hand-rolled test harness for the wallet tests: CHECK, CHECK_MSG and TU_DONE.
// Failures are counted and reported on stderr; TU_DONE returns the process exit code.
// No external test framework is used, matching the node's own test style.

#ifndef SPECIE_WALLET_TEST_UTIL_H
#define SPECIE_WALLET_TEST_UTIL_H

#include <cstdio>

namespace tu {
inline int& failures() {
  static int f = 0;
  return f;
}
}

#define CHECK(cond)                                                                                                    \
  do {                                                                                                                 \
    if (!(cond)) {                                                                                                     \
      tu::failures()++;                                                                                                \
      std::fprintf(stderr, "CHECK FAILED: %s (%s:%d)\n", #cond, __FILE__, __LINE__);                                   \
    }                                                                                                                  \
  } while (0)

#define CHECK_MSG(cond, msg)                                                                                           \
  do {                                                                                                                 \
    if (!(cond)) {                                                                                                     \
      tu::failures()++;                                                                                                \
      std::fprintf(stderr, "CHECK FAILED: %s | %s (%s:%d)\n", #cond, msg, __FILE__, __LINE__);                         \
    }                                                                                                                  \
  } while (0)

#define TU_DONE()                                                                                                      \
  do {                                                                                                                 \
    if (tu::failures()) {                                                                                              \
      std::fprintf(stderr, "%d failure(s)\n", tu::failures());                                                         \
      return 1;                                                                                                        \
    }                                                                                                                  \
    std::printf("OK\n");                                                                                               \
    return 0;                                                                                                          \
  } while (0)

#endif
