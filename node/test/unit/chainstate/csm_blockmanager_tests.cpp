// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the defensive in-memory cases of chainstate::BlockManager.
// BlockManager keeps an in-memory CBlockIndex with durability in BlockDB. Chain building, heights,
// links, chainwork and durability are covered elsewhere. This file covers the empty state, lookup
// miss, rejection of a header with an unknown parent, idempotent duplicate insertion, and that
// nTimeMax is the running maximum of ancestor times.

#include "chainstate/block_manager.hpp"

#include <boost/test/unit_test.hpp>

#include <cstdint>

using specie::chainstate::BlockManager;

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

CBlockHeader Hdr(const uint256& prev, int k) {
  CBlockHeader h;
  h.nVersion = 1;
  h.hashPrevBlock = prev;
  h.payloadRoot = Fill(static_cast<uint8_t>(0x20 + k));
  h.nTime = 1700000000u + static_cast<uint32_t>(k);
  h.nBits = 0x207fffffu;
  h.nNonce = static_cast<uint32_t>(k);
  h.stateRoot = Fill384(static_cast<uint8_t>(0x30 + k));
  h.rulesVersion = 1;
  h.extraNonce = k;
  return h;
}
}

BOOST_AUTO_TEST_SUITE(csm_blockmanager)

BOOST_AUTO_TEST_CASE(empty_state) {
  BlockManager bm;
  BOOST_CHECK_EQUAL(bm.GetBlockCount(), 0u);
  BOOST_CHECK(bm.GetTip() == nullptr);
}

BOOST_AUTO_TEST_CASE(initialize_genesis) {
  BlockManager bm;
  BOOST_REQUIRE(bm.Initialize(Hdr(uint256(), 0)));
  BOOST_CHECK_EQUAL(bm.GetBlockCount(), 1u);
  BOOST_REQUIRE(bm.GetTip());
  BOOST_CHECK_EQUAL(bm.GetTip()->nHeight, 0);
}

BOOST_AUTO_TEST_CASE(lookup_miss) {
  BlockManager bm;
  bm.Initialize(Hdr(uint256(), 0));
  BOOST_CHECK(bm.LookupBlockIndex(Fill(0xee)) == nullptr);
}

BOOST_AUTO_TEST_CASE(unknown_parent_rejected) {
  BlockManager bm;
  bm.Initialize(Hdr(uint256(), 0));
  BOOST_REQUIRE_EQUAL(bm.GetBlockCount(), 1u);

  CBlockHeader orphan = Hdr(Fill(0xab), 7);
  BOOST_CHECK(bm.AddToBlockIndex(orphan) == nullptr);
  BOOST_CHECK_EQUAL(bm.GetBlockCount(), 1u);
}

BOOST_AUTO_TEST_CASE(duplicate_is_idempotent) {
  BlockManager bm;
  const CBlockHeader g = Hdr(uint256(), 0);
  bm.Initialize(g);
  const CBlockHeader h1 = Hdr(g.GetHash(), 1);

  CBlockIndex* first = bm.AddToBlockIndex(h1);
  BOOST_REQUIRE(first);
  BOOST_CHECK_EQUAL(bm.GetBlockCount(), 2u);

  CBlockIndex* again = bm.AddToBlockIndex(h1);
  BOOST_CHECK(again == first);
  BOOST_CHECK_EQUAL(bm.GetBlockCount(), 2u);
}

BOOST_AUTO_TEST_CASE(ntimemax_is_running_max_of_ancestor_times) {
  BlockManager bm;
  const CBlockHeader g = Hdr(uint256(), 0);
  bm.Initialize(g);
  BOOST_CHECK_EQUAL(bm.GetTip()->GetBlockTimeMax(), bm.GetTip()->GetBlockTime());

  const CBlockHeader h1 = Hdr(g.GetHash(), 5);
  CBlockIndex* p1 = bm.AddToBlockIndex(h1);
  BOOST_REQUIRE(p1);
  BOOST_CHECK_EQUAL(p1->GetBlockTimeMax(), p1->GetBlockTime());

  const CBlockHeader h2 = Hdr(h1.GetHash(), 2);
  CBlockIndex* p2 = bm.AddToBlockIndex(h2);
  BOOST_REQUIRE(p2);
  BOOST_CHECK_EQUAL(p2->GetBlockTimeMax(), p1->GetBlockTime());
  BOOST_CHECK(p2->GetBlockTimeMax() > p2->GetBlockTime());
}

BOOST_AUTO_TEST_SUITE_END()
