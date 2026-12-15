// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the ASERT difficulty code in chainstate/consensus_graft.cpp.
// RequiredBitsForHeader is the index-free kernel used by the headers-sync presync anti-DoS gate;
// GetNextWorkRequired is the index-based wrapper that must give the same answer.
// Regtest short-circuits to powLimit before ASERT, so these tests use mainnet params to cover the
// powLimit short-circuits and header-level versus index-level equivalence across real difficulty
// moves. Also checks that the presync gate accepts a valid chain and rejects wrong bits.
// The kernel is also checked against values computed here without ASERT: on schedule the target
// equals the anchor's, one half-life late it doubles, and one half-life early it halves.

#include "chainstate/consensus_graft.hpp"
#include "chainstate/block_manager.hpp"

#include "chainstate/chainparams.hpp"
#include <arith_uint256.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>

using specie::chainstate::BlockManager;
using specie::chainstate::GetNextWorkRequired;
using specie::chainstate::RequiredBitsForHeader;
using specie::chainstate::CheckAsertPresyncDifficulty;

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

BOOST_AUTO_TEST_SUITE(consensus_graft_difficulty)

BOOST_AUTO_TEST_CASE(requiredbits_short_circuits) {
  const auto main = specie::chainstate::ChainParams::CreateMainNet();
  const auto reg = specie::chainstate::ChainParams::CreateRegTest();
  const auto& mc = main->GetConsensus();
  const uint32_t main_pow = UintToArith256(mc.powLimit).GetCompact();
  const uint32_t reg_pow = UintToArith256(reg->GetConsensus().powLimit).GetCompact();

  BOOST_CHECK_EQUAL(RequiredBitsForHeader(*main, -1, 0, mc.nASERTAnchorHeight, main_pow, 0), main_pow);
  BOOST_CHECK_EQUAL(
      RequiredBitsForHeader(*reg, 100, 1700000000, reg->GetConsensus().nASERTAnchorHeight, reg_pow, 1700000000),
      reg_pow);
  BOOST_CHECK_EQUAL(
      RequiredBitsForHeader(*main, mc.nASERTAnchorHeight - 1, 1700000000, mc.nASERTAnchorHeight, main_pow, 1700000000),
      main_pow);
}

BOOST_AUTO_TEST_CASE(getnextwork_regtest_and_genesis_powlimit) {
  const auto reg = specie::chainstate::ChainParams::CreateRegTest();
  const uint32_t reg_pow = UintToArith256(reg->GetConsensus().powLimit).GetCompact();

  BOOST_CHECK_EQUAL(GetNextWorkRequired(nullptr, *reg), reg_pow);

  BlockManager bm;
  BOOST_REQUIRE(bm.Initialize(Hdr(uint256(), 1700000000u, reg_pow, 0)));
  uint256 prev = bm.GetTip()->GetBlockHash();
  uint32_t t = 1700000000u;
  for (int k = 1; k <= 5; ++k) {
    t += 600;
    CBlockIndex* pi = bm.AddToBlockIndex(Hdr(prev, t, reg_pow, k));
    BOOST_REQUIRE(pi);
    bm.SetActiveTip(*pi);
    prev = pi->GetBlockHash();
  }
  BOOST_CHECK_EQUAL(GetNextWorkRequired(bm.GetTip(), *reg), reg_pow);
}

BOOST_AUTO_TEST_CASE(asert_header_level_equals_index_level) {
  const auto mp = specie::chainstate::ChainParams::CreateMainNet();
  const auto& mc = mp->GetConsensus();
  const uint32_t mp_pow = UintToArith256(mc.powLimit).GetCompact();

  BlockManager bm;
  const uint32_t t0 = 1700000000u;
  BOOST_REQUIRE(bm.Initialize(Hdr(uint256(), t0, mp_pow, 0)));

  const int kTimes[] = {300, 150, 450, 60, 600, 200, 90, 600, 300, 120, 600, 240, 75, 600};
  uint256 prev = bm.GetTip()->GetBlockHash();
  uint32_t t = t0;
  const CBlockIndex* anchor = nullptr;

  for (int k = 1; k <= 14; ++k) {
    const CBlockIndex* parent = bm.GetTip();
    const uint32_t index_bits = GetNextWorkRequired(parent, *mp);

    const uint32_t header_bits = RequiredBitsForHeader(*mp,
                                                       static_cast<int64_t>(parent->nHeight),
                                                       static_cast<int64_t>(parent->nTime),
                                                       mc.nASERTAnchorHeight,
                                                       anchor ? anchor->nBits : mp_pow,
                                                       anchor ? static_cast<int64_t>(anchor->nTime) : 0);
    BOOST_CHECK_MESSAGE(header_bits == index_bits,
                        "RequiredBitsForHeader == GetNextWorkRequired at height "
                            << k << " (index=" << std::hex << index_bits << " header=" << header_bits << ")");

    t += static_cast<uint32_t>(kTimes[k - 1]);
    CBlockIndex* pi = bm.AddToBlockIndex(Hdr(prev, t, index_bits, k));
    BOOST_REQUIRE(pi);
    bm.SetActiveTip(*pi);
    prev = pi->GetBlockHash();
    if (pi->nHeight == mc.nASERTAnchorHeight)
      anchor = pi;
  }

  BOOST_CHECK_MESSAGE(GetNextWorkRequired(bm.GetTip(), *mp) != mp_pow,
                      "ASERT exercised: tip difficulty tightened below powLimit");
}

BOOST_AUTO_TEST_CASE(asert_eases_on_slow_blocks_above_powlimit) {
  const auto mp = specie::chainstate::ChainParams::CreateMainNet();
  const auto& mc = mp->GetConsensus();
  const uint32_t mp_pow = UintToArith256(mc.powLimit).GetCompact();
  const arith_uint256 pow_target = UintToArith256(mc.powLimit);

  BlockManager bm;
  const uint32_t t0 = 1700000000u;
  BOOST_REQUIRE(bm.Initialize(Hdr(uint256(), t0, mp_pow, 0)));
  uint256 prev = bm.GetTip()->GetBlockHash();
  uint32_t t = t0;
  const CBlockIndex* anchor = nullptr;
  int k = 0;

  auto add_block = [&](int dt) -> uint32_t {
    const CBlockIndex* parent = bm.GetTip();
    const uint32_t index_bits = GetNextWorkRequired(parent, *mp);
    const uint32_t header_bits = RequiredBitsForHeader(*mp,
                                                       static_cast<int64_t>(parent->nHeight),
                                                       static_cast<int64_t>(parent->nTime),
                                                       mc.nASERTAnchorHeight,
                                                       anchor ? anchor->nBits : mp_pow,
                                                       anchor ? static_cast<int64_t>(anchor->nTime) : 0);
    BOOST_CHECK_MESSAGE(header_bits == index_bits,
                        "RequiredBitsForHeader == GetNextWorkRequired at height "
                            << (k + 1) << " (index=" << std::hex << index_bits << " header=" << header_bits << ")");
    ++k;
    t += static_cast<uint32_t>(dt);
    CBlockIndex* pi = bm.AddToBlockIndex(Hdr(prev, t, index_bits, k));
    BOOST_REQUIRE(pi);
    bm.SetActiveTip(*pi);
    prev = pi->GetBlockHash();
    if (pi->nHeight == mc.nASERTAnchorHeight)
      anchor = pi;
    BOOST_TEST_MESSAGE("  h=" << k << " dt=" << dt << "s nBits=0x" << std::hex << index_bits << std::dec
                              << (index_bits == mp_pow ? " [== powLimit floor]" : ""));
    return index_bits;
  };

  uint32_t tight_bits = mp_pow;
  for (int i = 0; i < 12; ++i)
    tight_bits = add_block(150);
  arith_uint256 tight_target;
  bool neg = false, over = false;
  tight_target.SetCompact(tight_bits, &neg, &over);
  BOOST_REQUIRE_MESSAGE(tight_target < pow_target,
                        "setup: fast blocks tightened difficulty below powLimit (bits=" << std::hex << tight_bits
                                                                                        << ")");

  uint32_t eased_bits = tight_bits;
  for (int i = 0; i < 12; ++i)
    eased_bits = add_block(2400);
  arith_uint256 eased_target;
  eased_target.SetCompact(eased_bits, &neg, &over);

  BOOST_CHECK_MESSAGE(eased_target > tight_target,
                      "ASERT EASED on slow blocks: target rose (difficulty fell) from " << std::hex << tight_bits
                                                                                        << " to " << eased_bits);
  BOOST_CHECK_MESSAGE(eased_target <= pow_target,
                      "eased target stays clamped at powLimit — ASERT never eases below the floor");
  BOOST_TEST_MESSAGE(
      "ASERT easing recorded: nBits "
      << std::hex << tight_bits << " -> " << eased_bits
      << " (difficulty fell toward powLimit on slower-than-target blocks; header==index held throughout)");
}

BOOST_AUTO_TEST_CASE(presync_gate_accepts_valid_chain_rejects_wrong_bits) {
  const auto mp = specie::chainstate::ChainParams::CreateMainNet();
  const auto& mc = mp->GetConsensus();
  const uint32_t mp_pow = UintToArith256(mc.powLimit).GetCompact();

  BlockManager bm;
  const uint32_t t0 = 1700000000u;
  BOOST_REQUIRE(bm.Initialize(Hdr(uint256(), t0, mp_pow, 0)));

  const int kTimes[] = {300, 150, 450, 60, 600, 200, 90, 600, 300, 120, 600, 240, 75, 600};
  uint256 prev = bm.GetTip()->GetBlockHash();
  uint32_t t = t0;
  const CBlockIndex* anchor = nullptr;

  for (int k = 1; k <= 14; ++k) {
    const CBlockIndex* parent = bm.GetTip();
    const uint32_t index_bits = GetNextWorkRequired(parent, *mp);
    const int64_t a_nbits = anchor ? anchor->nBits : mp_pow;
    const int64_t a_time = anchor ? static_cast<int64_t>(anchor->nTime) : 0;

    BOOST_CHECK_MESSAGE(CheckAsertPresyncDifficulty(*mp,
                                                    k,
                                                    index_bits,
                                                    static_cast<int64_t>(parent->nTime),
                                                    mc.nASERTAnchorHeight,
                                                    static_cast<uint32_t>(a_nbits),
                                                    a_time),
                        "presync gate ACCEPTS the valid nBits at height " << k);

    BOOST_CHECK_MESSAGE(!CheckAsertPresyncDifficulty(*mp,
                                                     k,
                                                     index_bits + 1,
                                                     static_cast<int64_t>(parent->nTime),
                                                     mc.nASERTAnchorHeight,
                                                     static_cast<uint32_t>(a_nbits),
                                                     a_time),
                        "presync gate REJECTS a wrong nBits at height " << k);

    t += static_cast<uint32_t>(kTimes[k - 1]);
    CBlockIndex* pi = bm.AddToBlockIndex(Hdr(prev, t, index_bits, k));
    BOOST_REQUIRE(pi);
    bm.SetActiveTip(*pi);
    prev = pi->GetBlockHash();
    if (pi->nHeight == mc.nASERTAnchorHeight)
      anchor = pi;
  }

  BOOST_CHECK_MESSAGE(
      GetNextWorkRequired(bm.GetTip(), *mp) != mp_pow,
      "ASERT exercised: the gate's accept/reject were tested where difficulty tightened below powLimit");
}

BOOST_AUTO_TEST_CASE(mainnet_asert_parameters_are_pinned) {
  const auto mp = specie::chainstate::ChainParams::CreateMainNet();
  const auto& mc = mp->GetConsensus();
  BOOST_CHECK_EQUAL(mc.nPowTargetSpacing, 600);
  BOOST_CHECK_EQUAL(mc.nASERTHalfLife, 172800);
  BOOST_CHECK_EQUAL(mc.nASERTAnchorHeight, 1);
  BOOST_CHECK_EQUAL(UintToArith256(mc.powLimit).GetCompact(), 0x1e010000u);
}

BOOST_AUTO_TEST_CASE(asert_kernel_exact_halflife_points_on_mainnet) {
  const auto mp = specie::chainstate::ChainParams::CreateMainNet();
  const auto& mc = mp->GetConsensus();
  const int64_t spacing = mc.nPowTargetSpacing;
  const int64_t half = mc.nASERTHalfLife;
  const int64_t a_h = mc.nASERTAnchorHeight;
  const int64_t a_t = 1'700'000'000;

  const uint32_t anchor_bits = 0x1d00ffffu;
  arith_uint256 ref;
  ref.SetCompact(anchor_bits);
  BOOST_REQUIRE(ref < UintToArith256(mc.powLimit) / 4);
  const uint32_t doubled = arith_uint256(ref * 2).GetCompact();
  const uint32_t halved = arith_uint256(ref / 2).GetCompact();
  BOOST_REQUIRE(doubled != anchor_bits && halved != anchor_bits);

  for (int64_t n : {int64_t{0}, int64_t{1}, int64_t{7}, int64_t{500}}) {
    const int64_t parent_h = a_h + n;
    const int64_t on_time = a_t + n * spacing;
    BOOST_CHECK_MESSAGE(RequiredBitsForHeader(*mp, parent_h, on_time, a_h, anchor_bits, a_t) == anchor_bits,
                        "on schedule the target equals the anchor's (n=" << n << ")");
    BOOST_CHECK_MESSAGE(RequiredBitsForHeader(*mp, parent_h, on_time + half, a_h, anchor_bits, a_t) == doubled,
                        "one half-life late the target doubles (n=" << n << ")");
    BOOST_CHECK_MESSAGE(RequiredBitsForHeader(*mp, parent_h, on_time - half, a_h, anchor_bits, a_t) == halved,
                        "one half-life early the target halves (n=" << n << ")");
  }

  const uint32_t at_limit = RequiredBitsForHeader(*mp, a_h, a_t + 40 * half, a_h, anchor_bits, a_t);
  BOOST_CHECK_EQUAL(at_limit, UintToArith256(mc.powLimit).GetCompact());
}

BOOST_AUTO_TEST_SUITE_END()
