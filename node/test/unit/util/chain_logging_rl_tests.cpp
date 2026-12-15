// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Unit tests for the chain logging macros and their rate limiting.
// Checks that disabled debug and trace logging does not evaluate its arguments.
// Checks that the per-site gate (RateLimitGateAt) allows one emit per interval per call site,
// keeps independent budgets per site, and refills once the interval has elapsed.
#include <util/logging.hpp>

#include <logging.h>

#include <boost/test/unit_test.hpp>

#include <chrono>

using namespace std::chrono;
using specie::util::RateLimitGateAt;

namespace {
int g_eval_count = 0;
int CountedArg() {
  ++g_eval_count;
  return 1;
}
}

BOOST_AUTO_TEST_SUITE(chain_logging_rl)

BOOST_AUTO_TEST_CASE(disabled_debug_trace_logging_does_not_evaluate_arguments) {
  const auto prev_level = LogInstance().LogLevel();
  const auto prev_mask = LogInstance().GetCategoryMask();

  LogInstance().DisableCategory(BCLog::LogFlags::ALL);
  LogInstance().SetLogLevel(BCLog::Level::Info);
  BOOST_REQUIRE(!specie::util::LogEnabled(specie::util::ChainLogLevel::Debug));
  BOOST_REQUIRE(!specie::util::LogEnabled(specie::util::ChainLogLevel::Trace));

  g_eval_count = 0;
  LOG_DEBUG("v={}", CountedArg());
  LOG_TRACE("v={}", CountedArg());
  BOOST_CHECK_MESSAGE(g_eval_count == 0,
                      "disabled LOG_DEBUG/LOG_TRACE must NOT evaluate their arguments; got " << g_eval_count);

  LOG_INFO("v={}", CountedArg());
  BOOST_CHECK_MESSAGE(g_eval_count == 1, "LOG_INFO (always enabled) evaluates its argument once; got " << g_eval_count);

  LogInstance().EnableCategory(BCLog::LogFlags::ALL);
  LogInstance().SetLogLevel(BCLog::Level::Debug);
  BOOST_REQUIRE(specie::util::LogEnabled(specie::util::ChainLogLevel::Debug));
  g_eval_count = 0;
  LOG_DEBUG("v={}", CountedArg());
  BOOST_CHECK_MESSAGE(g_eval_count == 1, "ENABLED LOG_DEBUG must evaluate its argument once; got " << g_eval_count);

  LogInstance().SetLogLevel(prev_level);
  LogInstance().DisableCategory(BCLog::LogFlags::ALL);
  LogInstance().EnableCategory(BCLog::LogFlags{prev_mask});
}

BOOST_AUTO_TEST_CASE(gate_limits_one_emit_per_interval_per_site) {
  static const char siteA{};
  static const char siteB{};
  const auto t0 = steady_clock::now();
  const auto iv = seconds(1);

  BOOST_CHECK(RateLimitGateAt(&siteA, t0, iv));
  BOOST_CHECK(!RateLimitGateAt(&siteA, t0 + milliseconds(1), iv));
  BOOST_CHECK(!RateLimitGateAt(&siteA, t0 + milliseconds(999), iv));

  BOOST_CHECK(RateLimitGateAt(&siteA, t0 + seconds(1), iv));
  BOOST_CHECK(!RateLimitGateAt(&siteA, t0 + seconds(1) + milliseconds(1), iv));

  BOOST_CHECK(RateLimitGateAt(&siteB, t0 + milliseconds(1), iv));
  BOOST_CHECK(!RateLimitGateAt(&siteB, t0 + milliseconds(2), iv));
}

BOOST_AUTO_TEST_CASE(a_flood_at_one_site_collapses_to_one_line_per_interval) {
  static const char site{};
  const auto t0 = steady_clock::now();
  const auto iv = seconds(1);

  int emits = 0;
  for (int k = 0; k < 10000; ++k) {
    const auto now = t0 + microseconds(k * 300);
    if (RateLimitGateAt(&site, now, iv))
      ++emits;
  }
  BOOST_CHECK_EQUAL(emits, 3);
}

BOOST_AUTO_TEST_SUITE_END()
