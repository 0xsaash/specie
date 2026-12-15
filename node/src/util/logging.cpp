// Copyright (c) 2025 The Specie developers
// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license
// Logging shim implementation: routes std::format-produced lines into the shell's BCLog sink.
// Also implements the level gate (LogEnabled) and the per-call-site rate limiter used by the
// _RL logging macros. There is one logging system, the shell's; no spdlog.

#include "util/logging.hpp"

#include <util/log.h>

#include <chrono>
#include <mutex>
#include <string>
#include <unordered_map>

namespace {
void EmitToBCLog(int level, const std::string& msg) noexcept {
  switch (level) {
  case 0:
    LogTrace(BCLog::LogFlags::ALL, "%s", msg);
    break;
  case 1:
    LogDebug(BCLog::LogFlags::ALL, "%s", msg);
    break;
  case 2:
    LogInfo("%s", msg);
    break;
  case 3:
    LogWarning("%s", msg);
    break;
  default:
    LogError("%s", msg);
    break;
  }
}
}

void specie::util::ChainLogEmit(specie::util::ChainLogLevel level, std::string msg) noexcept {
  EmitToBCLog(static_cast<int>(level), msg);
}

// Mirrors the shell's trace/debug gate so disabled levels skip formatting.
bool specie::util::LogEnabled(specie::util::ChainLogLevel level) noexcept {
  switch (level) {
  case specie::util::ChainLogLevel::Trace:
    return ::util::log::ShouldTraceLog(static_cast<::util::log::Category>(BCLog::LogFlags::ALL));
  case specie::util::ChainLogLevel::Debug:
    return ::util::log::ShouldDebugLog(static_cast<::util::log::Category>(BCLog::LogFlags::ALL));
  default:
    return true;
  }
}

namespace {
std::mutex g_rl_mu;
std::unordered_map<const void*, std::chrono::steady_clock::time_point> g_rl_last;
constexpr auto kRlMinInterval = std::chrono::seconds(1);
}

// Token bucket per site (capacity 1); true to emit, false to suppress; fails open.
bool specie::util::RateLimitGateAt(const void* site,
                                   std::chrono::steady_clock::time_point now,
                                   std::chrono::nanoseconds min_interval) noexcept {
  try {
    std::lock_guard<std::mutex> lk(g_rl_mu);
    const auto it = g_rl_last.find(site);
    if (it != g_rl_last.end() && now - it->second < min_interval)
      return false;
    g_rl_last[site] = now;
    return true;
  } catch (...) {
    return true;
  }
}

bool specie::util::RateLimitGate(const void* site) noexcept {
  return RateLimitGateAt(site, std::chrono::steady_clock::now(), kRlMinInterval);
}
