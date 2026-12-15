// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tiny leveled logger for the wallet daemon's audit trail.
// Two levels: Info (always on; wallet actions such as send, mine, consolidate) and Debug
// (enabled by --debug; per-RPC tracing, node-call latency, body scan). Lines are timestamped
// and written to stderr. Secrets are never logged; the BIP39 seed is never passed here.
// It is deliberately separate from the vendored node logger so the two initializations
// cannot collide.

#ifndef SPECIE_WALLETD_WALLET_LOG_HPP
#define SPECIE_WALLETD_WALLET_LOG_HPP

#include <string>

namespace specie::walletd {

enum class LogLevel { Info = 0, Debug = 1 };

void set_log_level(LogLevel lvl);
LogLevel log_level();

// Replaces control bytes with '?' so node-controlled text cannot inject lines or escapes.
std::string sanitize_for_log(const std::string& s);

// Logs msg under a short category tag if lvl is enabled.
void wlog(LogLevel lvl, const char* cat, const std::string& msg);

}

#endif
