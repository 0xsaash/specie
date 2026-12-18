// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the per-IP rate gate on the public light-client serving endpoint (LightRateAllowed).
// The gate must enforce each IP's request budget and keep its bucket map bounded when an attacker
// rotates source addresses. IPv6 addresses are aggregated to their /64,
// membership requests have their own bucket, and window reset and pruning are checked with an explicit
// clock. Tests call the gate directly through the test seam in light_serve.hpp.

#include <rpc/light_serve.hpp>

#include <netbase.h>
#include <netaddress.h>

#include <boost/test/unit_test.hpp>

#include <chrono>
#include <optional>
#include <string>

BOOST_AUTO_TEST_SUITE(light_serve_rate)

BOOST_AUTO_TEST_CASE(map_stays_bounded_under_ip_rotation) {
  LightRateResetForTest();
  const std::size_t flood = kLightRateMaxBuckets * 2 + 1000;
  bool every_fresh_ip_served = true;
  for (std::size_t i = 0; i < flood; ++i) {
    every_fresh_ip_served &= LightRateAllowed("2001:db8::" + std::to_string(i));
  }
  BOOST_CHECK_MESSAGE(LightRateBucketCountForTest() <= kLightRateMaxBuckets,
                      "bucket map must stay <= " << kLightRateMaxBuckets << " under IP rotation, got "
                                                 << LightRateBucketCountForTest());
  BOOST_CHECK_MESSAGE(every_fresh_ip_served,
                      "a fresh IP's first request must be served even at the cap (fail open, not a denial)");
  LightRateResetForTest();
}

BOOST_AUTO_TEST_CASE(per_ip_budget_still_enforced) {
  LightRateResetForTest();
  const std::string ip = "203.0.113.7";
  constexpr int kBudget = 8;
  for (int i = 0; i < kBudget; ++i)
    BOOST_CHECK_MESSAGE(LightRateAllowed(ip), "request " << i << " within budget must be allowed");
  BOOST_CHECK_MESSAGE(!LightRateAllowed(ip), "the request past the per-IP budget must be denied");
  LightRateResetForTest();
}

BOOST_AUTO_TEST_CASE(rate_key_aggregates_ipv6_to_slash64) {
  const std::optional<CNetAddr> a1{LookupHost("2001:db8::1", false)};
  const std::optional<CNetAddr> a2{LookupHost("2001:db8::ffff:ffff", false)};
  const std::optional<CNetAddr> other{LookupHost("2001:db8:1::1", false)};
  const std::optional<CNetAddr> v4{LookupHost("203.0.113.7", false)};
  BOOST_REQUIRE(a1 && a2 && other && v4);
  BOOST_REQUIRE(a1->IsIPv6() && v4->IsIPv4());

  BOOST_CHECK_MESSAGE(LightRateKey(*a1) == LightRateKey(*a2),
                      "two IPv6 addresses in the same /64 must share a bucket — rotation within a /64 is ONE budget");
  BOOST_CHECK_MESSAGE(LightRateKey(*a1) != LightRateKey(*other), "a different /64 must be a different bucket");
  BOOST_CHECK_MESSAGE(LightRateKey(*v4) == v4->ToStringAddr(), "IPv4 keys on the full address (no /64 aggregation)");
}

BOOST_AUTO_TEST_CASE(membership_has_a_separate_more_generous_bucket) {
  LightRateResetForTest();
  const std::string agg = "203.0.113.9";
  const std::string mem = "m:203.0.113.9";

  for (int i = 0; i < kLightAggPerMinute; ++i)
    BOOST_CHECK(LightRateAllowed(agg, kLightAggPerMinute));
  BOOST_CHECK_MESSAGE(!LightRateAllowed(agg, kLightAggPerMinute), "aggregate budget exhausted for this peer");

  BOOST_REQUIRE(kLightMembershipPerMinute > kLightAggPerMinute);
  for (int i = 0; i < kLightMembershipPerMinute; ++i)
    BOOST_CHECK_MESSAGE(
        LightRateAllowed(mem, kLightMembershipPerMinute),
        "membership served from its own bucket while aggregate is exhausted (no cross-endpoint starvation)");
  BOOST_CHECK_MESSAGE(!LightRateAllowed(mem, kLightMembershipPerMinute),
                      "membership is now bounded (was unlimited) at its own, more generous limit");
}

BOOST_AUTO_TEST_CASE(window_reset_and_prune_are_time_driven) {
  using namespace std::chrono;
  LightRateResetForTest();
  const auto t0 = steady_clock::time_point{} + hours{1};
  const auto past_window = seconds{61};
  const std::string ip = "198.51.100.5";

  for (int i = 0; i < kLightAggPerMinute; ++i)
    BOOST_CHECK_MESSAGE(LightRateAllowedAt(ip, kLightAggPerMinute, t0), "within-budget request " << i);
  BOOST_CHECK_MESSAGE(!LightRateAllowedAt(ip, kLightAggPerMinute, t0), "budget exhausted in-window");

  BOOST_CHECK_MESSAGE(LightRateAllowedAt(ip, kLightAggPerMinute, t0 + past_window),
                      "the per-IP budget must refresh once the window elapses");

  LightRateResetForTest();
  for (int i = 0; i < 20; ++i)
    BOOST_CHECK(LightRateAllowedAt("2001:db8::" + std::to_string(i), kLightAggPerMinute, t0));
  BOOST_CHECK_MESSAGE(LightRateBucketCountForTest() == 20, "20 distinct buckets seeded at t0");
  BOOST_CHECK(LightRateAllowedAt("203.0.113.250", kLightAggPerMinute, t0 + past_window));
  BOOST_CHECK_MESSAGE(LightRateBucketCountForTest() == 1,
                      "prune must erase the 20 window-expired buckets, leaving only the just-served one, got "
                          << LightRateBucketCountForTest());
  LightRateResetForTest();
}

BOOST_AUTO_TEST_CASE(limits_and_window_edges_are_exact) {
  using namespace std::chrono;
  BOOST_CHECK_EQUAL(kLightAggPerMinute, 8);
  BOOST_CHECK_EQUAL(kLightMembershipPerMinute, 30);
  BOOST_CHECK_EQUAL(kLightRateMaxBuckets, std::size_t{65536});

  LightRateResetForTest();
  const auto t0 = steady_clock::time_point{} + hours{2};
  const std::string ip = "198.51.100.77";
  for (int i = 0; i < kLightAggPerMinute; ++i)
    BOOST_REQUIRE(LightRateAllowedAt(ip, kLightAggPerMinute, t0));
  BOOST_CHECK_MESSAGE(!LightRateAllowedAt(ip, kLightAggPerMinute, t0 + seconds{60} - milliseconds{1}),
                      "one millisecond before the window ends the budget is still spent");
  BOOST_CHECK_MESSAGE(LightRateAllowedAt(ip, kLightAggPerMinute, t0 + seconds{60}),
                      "the budget refreshes exactly when the window ends");
  for (int i = 1; i < kLightAggPerMinute; ++i)
    BOOST_CHECK(LightRateAllowedAt(ip, kLightAggPerMinute, t0 + seconds{60}));
  BOOST_CHECK_MESSAGE(!LightRateAllowedAt(ip, kLightAggPerMinute, t0 + seconds{60}),
                      "the refreshed window grants the full budget and no more");

  // Above, the prune at t0+60s erases the bucket before its own reset is consulted. Here a prune
  // runs at t1+30s, so at t1+60s no prune is due and the bucket's own window reset decides.
  LightRateResetForTest();
  const auto t1 = steady_clock::time_point{} + hours{4};
  BOOST_REQUIRE(LightRateAllowedAt("198.51.100.78", kLightAggPerMinute, t1 - seconds{30}));
  for (int i = 0; i < kLightAggPerMinute; ++i)
    BOOST_REQUIRE(LightRateAllowedAt(ip, kLightAggPerMinute, t1));
  BOOST_REQUIRE(LightRateAllowedAt("198.51.100.79", kLightAggPerMinute, t1 + seconds{30}));
  BOOST_CHECK(!LightRateAllowedAt(ip, kLightAggPerMinute, t1 + seconds{60} - milliseconds{1}));
  BOOST_CHECK_MESSAGE(LightRateAllowedAt(ip, kLightAggPerMinute, t1 + seconds{60}),
                      "the bucket's own window resets exactly at 60 s");
  LightRateResetForTest();
}

BOOST_AUTO_TEST_CASE(prune_keeps_buckets_still_inside_their_window) {
  using namespace std::chrono;
  LightRateResetForTest();
  const auto t0 = steady_clock::time_point{} + hours{3};
  const std::string old_ip = "198.51.100.10";
  const std::string young_ip = "198.51.100.11";
  for (int i = 0; i < kLightAggPerMinute; ++i)
    BOOST_REQUIRE(LightRateAllowedAt(old_ip, kLightAggPerMinute, t0));
  for (int i = 0; i < kLightAggPerMinute; ++i)
    BOOST_REQUIRE(LightRateAllowedAt(young_ip, kLightAggPerMinute, t0 + seconds{30}));
  BOOST_REQUIRE(LightRateAllowedAt("198.51.100.12", kLightAggPerMinute, t0 + seconds{61}));
  BOOST_CHECK_MESSAGE(LightRateBucketCountForTest() == 2u, "only the bucket whose window ended is pruned");
  BOOST_CHECK_MESSAGE(!LightRateAllowedAt(young_ip, kLightAggPerMinute, t0 + seconds{61}),
                      "a bucket still inside its window keeps its spent budget across a prune");
  LightRateResetForTest();
}

BOOST_AUTO_TEST_CASE(light_query_strict_rejects_duplicates_and_lenient_ints) {
  std::map<std::string, std::string> q;
  std::string err;

  BOOST_CHECK(LightParseQueryStrict("/light/headers?start=0&count=10", q, err));
  BOOST_CHECK_EQUAL(q["start"], "0");
  BOOST_CHECK_EQUAL(q["count"], "10");

  BOOST_CHECK(!LightParseQueryStrict("/light/headers?start=0&start=1", q, err));
  BOOST_CHECK(!LightParseQueryStrict("/light/header?hash=%61", q, err));
  BOOST_CHECK(!LightParseQueryStrict("/light/blockhash?height=1&", q, err));
  BOOST_CHECK(!LightParseQueryStrict("/light/blockhash?height", q, err));
  BOOST_CHECK(!LightParseQueryStrict("/light/blockhash?=1", q, err));

  BOOST_CHECK(LightParseNonNegInt("0") == 0);
  BOOST_CHECK(LightParseNonNegInt("12345") == 12345);
  BOOST_CHECK(!LightParseNonNegInt("5abc").has_value());
  BOOST_CHECK(!LightParseNonNegInt(" 5").has_value());
  BOOST_CHECK(!LightParseNonNegInt("+5").has_value());
  BOOST_CHECK(!LightParseNonNegInt("-1").has_value());
  BOOST_CHECK(!LightParseNonNegInt("05").has_value());
  BOOST_CHECK(!LightParseNonNegInt("").has_value());
}

BOOST_AUTO_TEST_SUITE_END()
