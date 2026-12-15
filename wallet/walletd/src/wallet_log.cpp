// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Process-wide leveled logging for specie-walletd.
//
// Writes timestamped lines to stderr, filtered by an atomic log level. Message text is sanitized
// first, because node-controlled strings reach the log: control bytes become '?', so every entry
// stays on one line and cannot inject terminal escape sequences.

#include "wallet_log.hpp"

#include <atomic>
#include <chrono>
#include <cstdio>
#include <ctime>

namespace specie::walletd {

namespace {
std::atomic<int> g_level{int(LogLevel::Info)};
}

void set_log_level(LogLevel lvl) {
  g_level.store(int(lvl));
}
LogLevel log_level() {
  return LogLevel(g_level.load());
}

std::string sanitize_for_log(const std::string& s) {
  std::string out;
  out.reserve(s.size());
  for (unsigned char c : s)
    out.push_back((c < 0x20 || c == 0x7f) ? '?' : char(c));
  return out;
}

void wlog(LogLevel lvl, const char* cat, const std::string& msg) {
  if (int(lvl) > g_level.load())
    return;
  using namespace std::chrono;
  const auto now = system_clock::now();
  const std::time_t t = system_clock::to_time_t(now);
  const long long ms = duration_cast<milliseconds>(now.time_since_epoch()).count() % 1000;
  std::tm tmv{};
  localtime_r(&t, &tmv);
  char ts[16];
  std::strftime(ts, sizeof ts, "%H:%M:%S", &tmv);
  std::fprintf(stderr,
               "[specie-walletd] %s.%03lld %-5s %-5s %s\n",
               ts,
               ms,
               lvl == LogLevel::Debug ? "DEBUG" : "INFO",
               cat,
               sanitize_for_log(msg).c_str());
  std::fflush(stderr);
}

}
