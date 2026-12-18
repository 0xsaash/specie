// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Public light-client HTTP endpoints (/light/...) served by the node, plus their rate limiter.
// The endpoints have no authentication and may be exposed publicly, so the per-peer limiter is
// bounded in memory and keys IPv6 peers by /64 prefix. The limiter helpers are exposed so unit
// tests can drive it with an injected clock.
#ifndef SPECIE_RPC_LIGHT_SERVE_HPP
#define SPECIE_RPC_LIGHT_SERVE_HPP

#include <any>
#include <chrono>
#include <cstddef>
#include <map>
#include <optional>
#include <string>

// Registers the "/light/" handler on the HTTP server; used only when -lightserve is set.
void RegisterLightServe(const std::any& context);

// Hard cap on per-key rate-limit buckets, bounding limiter memory under an address-rotating flood.
constexpr std::size_t kLightRateMaxBuckets = 1u << 16;
// Per-/64 requests per minute for aggregate and header downloads.
constexpr int kLightAggPerMinute = 8;
// Per-/64 requests per minute for membership proofs, which contend with block connect.
constexpr int kLightMembershipPerMinute = 30;
// Maximum concurrent /light/ requests so cookie-authenticated admin RPCs always keep worker slots.
constexpr int kLightMaxConcurrent = 8;
class CNetAddr;
// Rate-limit key for a peer: the /64 prefix for IPv6, the full address otherwise.
std::string LightRateKey(const CNetAddr& peer);
// Returns whether the key still has budget in the current one-minute window, and consumes one.
bool LightRateAllowed(const std::string& key, int per_minute = kLightAggPerMinute);
// Clock-injecting form of LightRateAllowed, so tests can exercise window reset and pruning.
bool LightRateAllowedAt(const std::string& key, int per_minute, std::chrono::steady_clock::time_point now);
// Strict query parser: rejects duplicate keys, percent-encoding, and malformed segments.
bool LightParseQueryStrict(const std::string& uri, std::map<std::string, std::string>& out, std::string& err);
// Strict non-negative base-10 integer parser (digits only, no sign, whitespace, or trailing text).
std::optional<int> LightParseNonNegInt(const std::string& s);
// Test seam: number of live rate-limit buckets.
std::size_t LightRateBucketCountForTest();
// Test seam: clears all rate-limit state.
void LightRateResetForTest();

#endif
