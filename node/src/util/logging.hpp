// Copyright (c) 2025 The Specie developers
// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license
// Logging shim: routes the chain layer's LOG_*("... {} ...", args) calls, which use fmtlib-style {}
// format strings, through C++20 std::format into the shell's BCLog sink (see logging.cpp).
// There is one logging system, the shell's, and no spdlog or fmt dependency; fmt::format is aliased
// to std::format. Also provides rate-limited _RL macros and an inert LogManager for older call sites.

#pragma once

#include <chrono>
#include <format>
#include <string>

namespace specie {
namespace util {

enum class ChainLogLevel { Trace, Debug, Info, Warning, Error };

}
}

namespace fmt {
using std::format;
using std::vformat;
}

namespace specie {
namespace util {

// Emits a preformatted line into the shell's BCLog sink.
void ChainLogEmit(ChainLogLevel level, std::string msg) noexcept;

// True iff a line at level would be emitted; Info and above always are.
bool LogEnabled(ChainLogLevel level) noexcept;

// Per-site token bucket with injected time: true to emit, false to suppress; fails open.
bool RateLimitGateAt(const void* site,
                     std::chrono::steady_clock::time_point now,
                     std::chrono::nanoseconds min_interval) noexcept;
// RateLimitGateAt using steady_clock and the default one-second interval.
bool RateLimitGate(const void* site) noexcept;

// Inert lifecycle API kept for test fixtures; level and sink control belong to the shell.
struct LogManager {
  static void Initialize(const std::string& = "off", bool = false, const std::string& = "") {}
  static void Shutdown() {}
  static void SetLogLevel(const std::string&) {}
  static void SetComponentLevel(const std::string&, const std::string&) {}
};

}
}

// The level check precedes std::format so a disabled debug/trace level evaluates no arguments.
// Formats and emits a line only if the level is enabled.
#define SPECIE_LOG_(lvl, ...)                                                                                          \
  do {                                                                                                                 \
    if (::specie::util::LogEnabled(lvl))                                                                               \
      ::specie::util::ChainLogEmit(lvl, std::format(__VA_ARGS__));                                                     \
  } while (0)

#define LOG_TRACE(...) SPECIE_LOG_(::specie::util::ChainLogLevel::Trace, __VA_ARGS__)
#define LOG_DEBUG(...) SPECIE_LOG_(::specie::util::ChainLogLevel::Debug, __VA_ARGS__)
#define LOG_INFO(...) SPECIE_LOG_(::specie::util::ChainLogLevel::Info, __VA_ARGS__)
#define LOG_WARN(...) SPECIE_LOG_(::specie::util::ChainLogLevel::Warning, __VA_ARGS__)
#define LOG_ERROR(...) SPECIE_LOG_(::specie::util::ChainLogLevel::Error, __VA_ARGS__)

#define LOG_NET_TRACE(...) LOG_TRACE(__VA_ARGS__)
#define LOG_NET_DEBUG(...) LOG_DEBUG(__VA_ARGS__)
#define LOG_NET_INFO(...) LOG_INFO(__VA_ARGS__)
#define LOG_NET_WARN(...) LOG_WARN(__VA_ARGS__)
#define LOG_NET_ERROR(...) LOG_ERROR(__VA_ARGS__)

#define LOG_CHAIN_TRACE(...) LOG_TRACE(__VA_ARGS__)
#define LOG_CHAIN_DEBUG(...) LOG_DEBUG(__VA_ARGS__)
#define LOG_CHAIN_INFO(...) LOG_INFO(__VA_ARGS__)
#define LOG_CHAIN_WARN(...) LOG_WARN(__VA_ARGS__)
#define LOG_CHAIN_ERROR(...) LOG_ERROR(__VA_ARGS__)

#define LOG_CRYPTO_DEBUG(...) LOG_DEBUG(__VA_ARGS__)
#define LOG_CRYPTO_INFO(...) LOG_INFO(__VA_ARGS__)

#define SPECIE_LOG_RL_(lvl, ...)                                                                                       \
  do {                                                                                                                 \
    static const char specie_rl_site_{};                                                                               \
    if (::specie::util::RateLimitGate(&specie_rl_site_))                                                               \
      SPECIE_LOG_(lvl, __VA_ARGS__);                                                                                   \
  } while (0)

#define LOG_ERROR_RL(...) SPECIE_LOG_RL_(::specie::util::ChainLogLevel::Error, __VA_ARGS__)
#define LOG_WARN_RL(...) SPECIE_LOG_RL_(::specie::util::ChainLogLevel::Warning, __VA_ARGS__)
#define LOG_NET_ERROR_RL(...) SPECIE_LOG_RL_(::specie::util::ChainLogLevel::Error, __VA_ARGS__)
#define LOG_NET_WARN_RL(...) SPECIE_LOG_RL_(::specie::util::ChainLogLevel::Warning, __VA_ARGS__)
#define LOG_CHAIN_ERROR_RL(...) SPECIE_LOG_RL_(::specie::util::ChainLogLevel::Error, __VA_ARGS__)
#define LOG_CHAIN_WARN_RL(...) SPECIE_LOG_RL_(::specie::util::ChainLogLevel::Warning, __VA_ARGS__)
