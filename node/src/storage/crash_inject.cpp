// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Definitions of the crash-injection hooks declared in crash_inject.hpp.
// The whole translation unit is guarded by SPECIE_CRASH_INJECT, so in a production build it
// compiles to an empty object. The kill code reaches a binary only through the *_inject
// build variants used by the crash-recovery tests.

#ifdef SPECIE_CRASH_INJECT

#include <storage/crash_inject.hpp>

#include <csignal>
#include <cstdlib>
#include <cstring>

namespace specie::storage {

bool CrashArmedFor(const char* point) {
  const char* want = std::getenv("SPECIE_KILL_AT");
  return want && point && std::strcmp(want, point) == 0;
}

uint64_t CrashByteParam(uint64_t fallback) {
  const char* b = std::getenv("SPECIE_KILL_AT_BYTES");
  if (!b || !*b)
    return fallback;
  return static_cast<uint64_t>(std::strtoull(b, nullptr, 10));
}

void CrashKillNow() {
  std::raise(SIGKILL);
}

void MaybeKill(const char* point) {
  if (CrashArmedFor(point))
    CrashKillNow();
}

}

#endif
