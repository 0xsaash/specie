// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the built-in miner's coinbase recipient (NodeContext::CoinbaseOwnerForHeight).
// A coin's `owner` is an XMSS root over 2^16 one-time WOTS leaves, so one address can receive
// forever. What must never repeat is the leaf index used to spend, which the wallet's leaf
// high-water mark guards. Distinct owners matter for attribution: a constant owner makes blocks
// unattributable on a multi-node chain and puts every reward under one key.
// The tests drive the production function and pin that owners differ per height, that limb0
// carries the node id, that limbs 1 and 2 carry the height split at the field modulus, that the
// remaining limbs come from the mining owner unchanged, and that every owner is a canonical Word
// (a non-canonical one halts the connect-time signature gate).

#include <node/node_context.hpp>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <filesystem>
#include <memory>
#include <set>
#include <string>
#include <vector>

using specie::tx::Word;

BOOST_AUTO_TEST_SUITE(coinbase_owner_tests)

namespace {
Word ExpectedOwner(uint32_t node_id, uint32_t height) {
  Word w{};
  const uint32_t lo = height % specie::tx::FIELD_MODULUS;
  const uint32_t hi = height / specie::tx::FIELD_MODULUS;
  for (int i = 0; i < 4; ++i)
    w[i] = static_cast<uint8_t>((node_id >> (8 * i)) & 0xff);
  for (int i = 0; i < 4; ++i)
    w[4 + i] = static_cast<uint8_t>((lo >> (8 * i)) & 0xff);
  for (int i = 0; i < 4; ++i)
    w[8 + i] = static_cast<uint8_t>((hi >> (8 * i)) & 0xff);
  return w;
}

uint32_t Limb(const Word& w, int limb) {
  uint32_t v = 0;
  for (int i = 0; i < 4; ++i)
    v |= static_cast<uint32_t>(w[limb * 4 + i]) << (8 * i);
  return v;
}

Word NodeIdOwner(uint32_t node_id) {
  Word w{};
  for (int i = 0; i < 4; ++i)
    w[i] = static_cast<uint8_t>((node_id >> (8 * i)) & 0xff);
  return w;
}

// A NodeContext for calling CoinbaseOwnerForHeight; it needs no startup.
struct OwnerNode {
  std::filesystem::path dir;
  std::unique_ptr<specie::node::NodeContext> node;
  OwnerNode(const std::string& tag, uint32_t node_id)
      : dir(std::filesystem::temp_directory_path() / ("specie-coinbase-owner-" + tag)) {
    std::filesystem::remove_all(dir);
    node = specie::node::NodeContext::Create("regtest", dir);
    node->SetMiningOwner(NodeIdOwner(node_id));
  }
  Word At(int64_t h) const { return node->CoinbaseOwnerForHeight(static_cast<int>(h)); }
  ~OwnerNode() {
    node.reset();
    std::filesystem::remove_all(dir);
  }
};
}

BOOST_AUTO_TEST_CASE(owner_is_unique_per_height) {
  OwnerNode n("unique", 7);
  std::set<Word> seen;
  for (uint32_t h = 0; h < 512; ++h) {
    const Word o = n.At(h);
    BOOST_CHECK_MESSAGE(o == ExpectedOwner(7, h), "owner layout differs from the spec at height " << h);
    BOOST_CHECK_MESSAGE(seen.insert(o).second,
                        "coinbase owner REPEATED at height " << h << " — one-time WOTS+ key reuse");
  }
  BOOST_CHECK_EQUAL(seen.size(), 512u);
}

BOOST_AUTO_TEST_CASE(owner_canonical_and_unique_across_modulus_boundary) {
  OwnerNode n("modulus", 1);
  const uint32_t p = specie::tx::FIELD_MODULUS;
  std::set<Word> seen;
  for (uint32_t h : {p - 2, p - 1, p, p + 1, p + 2, static_cast<uint32_t>(INT32_MAX)}) {
    const Word o = n.At(h);
    BOOST_CHECK_MESSAGE(o == ExpectedOwner(1, h), "owner layout differs from the spec at height " << h);
    BOOST_CHECK_MESSAGE(specie::tx::IsCanonicalWord(o), "non-canonical owner at height " << h);
    BOOST_CHECK_MESSAGE(seen.insert(o).second, "owner COLLISION at height " << h << " — key reuse");
  }
  BOOST_CHECK(n.At(7) != n.At(7 + p));
  BOOST_CHECK_EQUAL(Limb(n.At(p - 1), 1), p - 1);
  BOOST_CHECK_EQUAL(Limb(n.At(p - 1), 2), 0u);
  BOOST_CHECK_EQUAL(Limb(n.At(p), 1), 0u);
  BOOST_CHECK_EQUAL(Limb(n.At(p), 2), 1u);
  BOOST_CHECK_EQUAL(Limb(n.At(p + 2), 1), 2u);
  BOOST_CHECK_EQUAL(Limb(n.At(p + 2), 2), 1u);
}

BOOST_AUTO_TEST_CASE(owner_encodes_node_id_and_height) {
  OwnerNode n("encode", 2);
  const Word o = n.At(41);
  BOOST_CHECK_EQUAL(Limb(o, 0), 2u);
  BOOST_CHECK_EQUAL(Limb(o, 1), 41u);
  for (int limb = 2; limb < 12; ++limb)
    BOOST_CHECK_EQUAL(Limb(o, limb), 0u);
}

BOOST_AUTO_TEST_CASE(distinct_nodes_never_collide_at_same_height) {
  OwnerNode n1("node1", 1), n2("node2", 2), n5("node5", 5);
  for (uint32_t h = 0; h < 64; ++h) {
    const Word a = n1.At(h), b = n2.At(h), c = n5.At(h);
    BOOST_CHECK_EQUAL(Limb(a, 0), 1u);
    BOOST_CHECK_EQUAL(Limb(b, 0), 2u);
    BOOST_CHECK_EQUAL(Limb(c, 0), 5u);
    BOOST_CHECK(a != b);
    BOOST_CHECK(b != c);
    BOOST_CHECK(a != c);
  }
}

BOOST_AUTO_TEST_CASE(owner_is_always_canonical) {
  const uint32_t max_id = specie::tx::FIELD_MODULUS - 1;
  const std::vector<uint32_t> ids{1, 2, 5, max_id};
  const std::vector<uint32_t> heights{0, 1, 41, 2000000000u, static_cast<uint32_t>(INT32_MAX)};
  for (uint32_t id : ids) {
    OwnerNode n("canon-" + std::to_string(id), id);
    for (uint32_t h : heights) {
      BOOST_CHECK_MESSAGE(n.At(h) == ExpectedOwner(id, h), "owner layout differs for node=" << id << " height=" << h);
      BOOST_CHECK_MESSAGE(specie::tx::IsCanonicalWord(n.At(h)),
                          "non-canonical owner for node=" << id << " height=" << h);
    }
  }
}

BOOST_AUTO_TEST_CASE(owner_keeps_the_mining_owner_tail_and_clamps_negative_heights) {
  OwnerNode n("tail", 3);
  Word base = NodeIdOwner(3);
  for (int limb = 3; limb < 12; ++limb)
    base[limb * 4] = static_cast<uint8_t>(0x10 + limb);
  base[4] = 0x7F;
  base[8] = 0x7E;
  n.node->SetMiningOwner(base);
  const Word o = n.At(41);
  BOOST_CHECK_EQUAL(Limb(o, 0), 3u);
  BOOST_CHECK_EQUAL(Limb(o, 1), 41u);
  BOOST_CHECK_EQUAL(Limb(o, 2), 0u);
  for (int limb = 3; limb < 12; ++limb)
    BOOST_CHECK_EQUAL(Limb(o, limb), static_cast<uint32_t>(0x10 + limb));
  BOOST_CHECK(n.At(-1) == n.At(0));
  BOOST_CHECK_EQUAL(Limb(n.At(-5), 1), 0u);
  BOOST_CHECK_EQUAL(Limb(n.At(-5), 2), 0u);
}

BOOST_AUTO_TEST_CASE(a_fixed_owner_is_returned_unchanged_at_every_height) {
  OwnerNode n("fixed", 4);
  Word fixed = NodeIdOwner(4);
  fixed[4] = 0x55;
  fixed[8] = 0x66;
  n.node->SetMiningOwnerFixed(fixed);
  for (int h : {0, 1, 41, 100000})
    BOOST_CHECK(n.At(h) == fixed);
}

BOOST_AUTO_TEST_CASE(mined_blocks_pay_the_owner_for_their_own_height) {
  OwnerNode n("mined", 9);
  BOOST_REQUIRE(n.node->Startup());
  BOOST_REQUIRE(n.node->MineTo(3));
  for (int h = 1; h <= 3; ++h) {
    const auto hex = n.node->BlockHashAtHeightHex(h);
    BOOST_REQUIRE(hex);
    specie::tx::BlockBody bb;
    int got = 0;
    BOOST_REQUIRE(n.node->GetBlockBody(*hex, bb, got));
    BOOST_CHECK_EQUAL(got, h);
    BOOST_REQUIRE_EQUAL(bb.coinbase.size(), 1u);
    BOOST_CHECK_MESSAGE(bb.coinbase[0].owner == ExpectedOwner(9, static_cast<uint32_t>(h)),
                        "block " << h << " pays a coinbase owner that is not the one for its height");
  }
}

BOOST_AUTO_TEST_SUITE_END()
