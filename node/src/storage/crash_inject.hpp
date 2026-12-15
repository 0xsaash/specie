// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test-only crash injection hooks for the storage crash-recovery matrix.
// Hooks at the commit-protocol write boundaries let a harness SIGKILL the process at a named
// point, then assert that recovery converges. SIGKILL models power loss: no destructors and no
// buffered flush, so only data already fsync'd survives.
// The hooks are compiled in only with -DSPECIE_CRASH_INJECT (the *_inject library twins used by
// the crash tests). In the shipped node every hook is an inline no-op: no kill code, no getenv.
// A hook fires when the SPECIE_KILL_AT environment variable equals its point name.

#ifndef SPECIE_STORAGE_CRASH_INJECT_HPP
#define SPECIE_STORAGE_CRASH_INJECT_HPP

#include <cstdint>

namespace specie::storage {

#ifdef SPECIE_CRASH_INJECT
// True when SPECIE_KILL_AT names this point.
bool CrashArmedFor(const char* point);
// Returns SPECIE_KILL_AT_BYTES if set, otherwise the fallback.
uint64_t CrashByteParam(uint64_t fallback);
// Raises SIGKILL immediately, with no cleanup.
void CrashKillNow();
// Kills the process if the named point is armed.
void MaybeKill(const char* point);
#else
inline bool CrashArmedFor(const char*) {
  return false;
}
inline uint64_t CrashByteParam(uint64_t fallback) {
  return fallback;
}
inline void CrashKillNow() {}
inline void MaybeKill(const char*) {}
#endif

}

#endif
