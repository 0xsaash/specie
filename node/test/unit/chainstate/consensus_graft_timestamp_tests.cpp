// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the two future-time bounds in ContextualCheckBlockHeader (chainstate/consensus_graft.cpp).
// The check rejects a header whose nTime exceeds adjusted_time + MAX_FUTURE_BLOCK_TIME
// ("time-too-new") and one whose nTime exceeds the system clock + MAX_FUTURE_BLOCK_TIME
// ("time-too-new-absolute").
// Production passes the system clock as adjusted_time, so the second bound looks redundant. It is the
// anti-eclipse clamp: a caller-supplied network time cannot buy acceptance of a far-future header.
// The tests call the function directly so adjusted_time is controlled. One case satisfies the first
// bound and requires the absolute bound to reject; the other uses an honest time and requires the
// network bound to reject. Deleting either check makes a test fail.
// On mainnet params it also checks the exact edges: nTime equal to the median of the last 11 parent
// times is "time-too-old" and one second later passes, and nTime equal to adjusted_time +
// MAX_FUTURE_BLOCK_TIME passes while one second later is "time-too-new".

#include "chainstate/consensus_graft.hpp"
#include "chainstate/block_manager.hpp"
#include "chainstate/chainparams.hpp"
#include "chainstate/validation.hpp"

#include <chain.h>
#include <arith_uint256.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <memory>

using specie::chainstate::BlockManager;
using specie::chainstate::ContextualCheckBlockHeader;

namespace {
uint256 Fill(uint8_t s) {
  uint256 w;
  for (int i = 0; i < 32; ++i)
    w.begin()[i] = static_cast<uint8_t>(s + i);
  return w;
}
uint384 Fill384(uint8_t s) {
  uint384 w;
  for (int i = 0; i < 48; ++i)
    w.begin()[i] = static_cast<uint8_t>(s + i);
  return w;
}

CBlockHeader Hdr(const uint256& prev, uint32_t time, uint32_t bits, int k) {
  CBlockHeader h;
  h.nVersion = 1;
  h.hashPrevBlock = prev;
  h.payloadRoot = Fill(static_cast<uint8_t>(0x20 + k));
  h.nTime = time;
  h.nBits = bits;
  h.nNonce = static_cast<uint32_t>(k);
  h.stateRoot = Fill384(static_cast<uint8_t>(0x30 + k));
  h.rulesVersion = 1;
  h.extraNonce = k;
  return h;
}
}

BOOST_AUTO_TEST_SUITE(consensus_graft_timestamp)

BOOST_AUTO_TEST_CASE(absolute_clamp_survives_a_hostile_adjusted_time) {
  const auto params = specie::chainstate::ChainParams::CreateRegTest();
  const uint32_t pow_bits = UintToArith256(params->GetConsensus().powLimit).GetCompact();

  BlockManager bm;
  const uint32_t t0 = 1'700'000'000u;
  const CBlockHeader genesis = Hdr(uint256(), t0, pow_bits, 0);
  BOOST_REQUIRE_MESSAGE(bm.Initialize(genesis), "BlockManager initializes from genesis");

  uint256 prev = genesis.GetHash();
  uint32_t t = t0;
  CBlockIndex* tip = nullptr;
  for (int k = 1; k <= 14; ++k) {
    t += 600;
    const CBlockHeader h = Hdr(prev, t, pow_bits, k);
    tip = bm.AddToBlockIndex(h);
    BOOST_REQUIRE_MESSAGE(tip != nullptr, "AddToBlockIndex links block");
    bm.SetActiveTip(*tip);
    prev = h.GetHash();
  }
  BOOST_REQUIRE(tip != nullptr);

  const uint32_t absurd = static_cast<uint32_t>(t0 + 10 * 365 * 24 * 60 * 60);
  const CBlockHeader far_future = Hdr(prev, absurd, pow_bits, 15);

  specie::validation::ValidationState state;
  const bool ok = ContextualCheckBlockHeader(far_future, tip, *params, static_cast<int64_t>(absurd), state);
  BOOST_CHECK_MESSAGE(!ok, "a hostile adjusted_time must not buy acceptance of a far-future header");
  BOOST_CHECK_MESSAGE(
      state.GetRejectReason() == "time-too-new-absolute",
      "must be rejected by the ABSOLUTE system-clock clamp specifically (got: '" + state.GetRejectReason() +
          "') — if this reads 'time-too-new' the two bounds are no longer distinguishable, and if it passes "
          "the anti-eclipse clamp has been deleted");
}

BOOST_AUTO_TEST_CASE(network_bound_rejects_far_future_under_honest_adjusted_time) {
  const auto params = specie::chainstate::ChainParams::CreateRegTest();
  const uint32_t pow_bits = UintToArith256(params->GetConsensus().powLimit).GetCompact();

  BlockManager bm;
  const uint32_t t0 = 1'700'000'000u;
  const CBlockHeader genesis = Hdr(uint256(), t0, pow_bits, 0);
  BOOST_REQUIRE(bm.Initialize(genesis));

  uint256 prev = genesis.GetHash();
  uint32_t t = t0;
  CBlockIndex* tip = nullptr;
  for (int k = 1; k <= 14; ++k) {
    t += 600;
    const CBlockHeader h = Hdr(prev, t, pow_bits, k);
    tip = bm.AddToBlockIndex(h);
    BOOST_REQUIRE(tip != nullptr);
    bm.SetActiveTip(*tip);
    prev = h.GetHash();
  }

  const uint32_t absurd = static_cast<uint32_t>(t0 + 10 * 365 * 24 * 60 * 60);
  const CBlockHeader far_future = Hdr(prev, absurd, pow_bits, 15);

  specie::validation::ValidationState state;
  const bool ok = ContextualCheckBlockHeader(far_future, tip, *params, static_cast<int64_t>(t0), state);
  BOOST_CHECK_MESSAGE(!ok, "far-future header rejected under an honest adjusted_time");
  BOOST_CHECK_MESSAGE(state.GetRejectReason() == "time-too-new",
                      "the NETWORK bound is what fires here (got: '" + state.GetRejectReason() + "')");
}

namespace {
struct MainnetChain {
  std::unique_ptr<specie::chainstate::ChainParams> params = specie::chainstate::ChainParams::CreateMainNet();
  BlockManager bm;
  CBlockIndex* tip = nullptr;
  uint256 prev;
};

// Heights 1..14 with out-of-order times. The last 11 (heights 4..14) are, in seconds after t0:
// 2400 9000 3000 5100 1200 6600 4200 3600 7800 1800 9600. Sorted, the median (6th) is 4200, which
// is neither the parent's time, the oldest, nor the mean.
constexpr uint32_t kT0 = 1'700'000'000u;
constexpr uint32_t kOffsets[14] = {600, 1500, 900, 2400, 9000, 3000, 5100, 1200, 6600, 4200, 3600, 7800, 1800, 9600};
constexpr uint32_t kExpectedMtp = kT0 + 4200;

void BuildMainnet(MainnetChain& c) {
  const uint32_t pow_bits = UintToArith256(c.params->GetConsensus().powLimit).GetCompact();
  const CBlockHeader genesis = Hdr(uint256(), kT0, pow_bits, 0);
  BOOST_REQUIRE(c.bm.Initialize(genesis));
  c.prev = genesis.GetHash();
  c.tip = c.bm.LookupBlockIndex(c.prev);
  for (int k = 1; k <= 14; ++k) {
    const uint32_t bits = specie::chainstate::GetNextWorkRequired(c.tip, *c.params);
    const CBlockHeader h = Hdr(c.prev, kT0 + kOffsets[k - 1], bits, k);
    c.tip = c.bm.AddToBlockIndex(h);
    BOOST_REQUIRE(c.tip != nullptr);
    c.bm.SetActiveTip(*c.tip);
    c.prev = h.GetHash();
  }
  BOOST_REQUIRE_EQUAL(c.tip->nHeight, 14);
}
}

BOOST_AUTO_TEST_CASE(median_time_past_edge_on_mainnet) {
  MainnetChain c;
  BuildMainnet(c);
  BOOST_REQUIRE_EQUAL(c.tip->GetMedianTimePast(), static_cast<int64_t>(kExpectedMtp));

  const uint32_t bits = specie::chainstate::GetNextWorkRequired(c.tip, *c.params);
  const int64_t adjusted = static_cast<int64_t>(kT0) + 20000;

  {
    specie::validation::ValidationState state;
    const CBlockHeader at_mtp = Hdr(c.prev, kExpectedMtp, bits, 15);
    BOOST_CHECK_MESSAGE(!ContextualCheckBlockHeader(at_mtp, c.tip, *c.params, adjusted, state),
                        "nTime equal to the median time past is rejected");
    BOOST_CHECK_EQUAL(state.GetRejectReason(), "time-too-old");
  }
  {
    specie::validation::ValidationState state;
    const CBlockHeader below_parent = Hdr(c.prev, kExpectedMtp + 1, bits, 16);
    BOOST_REQUIRE_MESSAGE(kExpectedMtp + 1 < c.tip->nTime, "the edge case sits below the parent's own time");
    BOOST_CHECK_MESSAGE(ContextualCheckBlockHeader(below_parent, c.tip, *c.params, adjusted, state),
                        "one second past the median time past is accepted, even below the parent's time (got '"
                            << state.GetRejectReason() << "')");
  }
  {
    specie::validation::ValidationState state;
    const CBlockHeader wrong_bits = Hdr(c.prev, kExpectedMtp + 1, bits + 1, 17);
    BOOST_CHECK(!ContextualCheckBlockHeader(wrong_bits, c.tip, *c.params, adjusted, state));
    BOOST_CHECK_EQUAL(state.GetRejectReason(), "bad-diffbits");
  }
}

BOOST_AUTO_TEST_CASE(future_time_edge_on_mainnet) {
  MainnetChain c;
  BuildMainnet(c);
  const uint32_t bits = specie::chainstate::GetNextWorkRequired(c.tip, *c.params);
  const uint32_t t = kT0 + 30000;
  const int64_t adjusted = static_cast<int64_t>(t) - specie::validation::MAX_FUTURE_BLOCK_TIME;
  BOOST_REQUIRE_EQUAL(specie::validation::MAX_FUTURE_BLOCK_TIME, 7200);

  {
    specie::validation::ValidationState state;
    const CBlockHeader at_edge = Hdr(c.prev, t, bits, 15);
    BOOST_CHECK_MESSAGE(ContextualCheckBlockHeader(at_edge, c.tip, *c.params, adjusted, state),
                        "nTime exactly adjusted_time + MAX_FUTURE_BLOCK_TIME is accepted (got '"
                            << state.GetRejectReason() << "')");
  }
  {
    specie::validation::ValidationState state;
    const CBlockHeader past_edge = Hdr(c.prev, t + 1, bits, 16);
    BOOST_CHECK(!ContextualCheckBlockHeader(past_edge, c.tip, *c.params, adjusted, state));
    BOOST_CHECK_EQUAL(state.GetRejectReason(), "time-too-new");
  }
}

BOOST_AUTO_TEST_SUITE_END()
