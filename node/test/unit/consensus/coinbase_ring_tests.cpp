// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the node's CoinbaseMaturityRing against the vendored conformance ring. At N=128
// (mainnet) the node ring must fold and root exactly as the prover's ring, or header.ringRoot
// would never match a real block. Also checks the degenerate 1-slot ring (not a network
// configuration), WordToW12 on all 12 limbs of a 48-byte Word, and that the node's Word codec
// equals the vendored conversion authority. A bytes-to-ring-root test separates conversion
// bugs from fold bugs.

#include <chainstate/coinbase_ring.hpp>
#include <consensus/ring.hpp>
#include <consensus/wallet_abi.hpp>
#include <ledger/word_codec.h>

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <vector>

using specie::chainstate::CoinbaseMaturityRing;
using specie::chainstate::WordToW12;
using W12 = specie_core::W12;

namespace {
W12 Mk(uint32_t s) {
  W12 w{};
  for (int i = 0; i < 12; ++i)
    w[i] = (s * 0x9e3779b1u + (uint32_t)i) % specie_core::KB::P;
  return w;
}

constexpr uint32_t KB_P = specie_core::KB::P;
uint64_t g_rng = 0x9E3779B97F4A7C15ull;
uint32_t NextLimb() {
  g_rng = g_rng * 6364136223846793005ull + 1442695040888963407ull;
  return (uint32_t)(g_rng >> 32) % KB_P;
}
std::array<uint8_t, 48> RandWordBytes() {
  std::array<uint8_t, 48> b{};
  for (int i = 0; i < 12; ++i) {
    const uint32_t v = NextLimb();
    b[4 * i] = v & 0xff;
    b[4 * i + 1] = (v >> 8) & 0xff;
    b[4 * i + 2] = (v >> 16) & 0xff;
    b[4 * i + 3] = (v >> 24) & 0xff;
  }
  return b;
}
}

BOOST_AUTO_TEST_SUITE(coinbase_ring)

BOOST_AUTO_TEST_CASE(genesis_root_matches_vendored) {
  BOOST_CHECK(specie::chainstate::RingGenesisRoot(128) == specie_core::q_genesis());
}

BOOST_AUTO_TEST_CASE(lockstep_300_blocks_n128) {
  CoinbaseMaturityRing node(128);
  specie_core::CoinbaseRing ref;
  bool roots_eq = true, matured_eq = true;
  for (uint64_t h = 1; h <= 300; ++h) {
    const size_t ns = node.slot_of(h), rs = ref.slot_of(h);
    const std::vector<W12> nm = node.pop(ns);
    const std::vector<W12> rm = ref.pop(rs);
    if (nm != rm)
      matured_eq = false;
    std::vector<W12> coins;
    for (uint32_t k = 0; k < (h % 2) + 1; ++k)
      coins.push_back(Mk((uint32_t)(h * 7 + k)));
    node.push(ns, coins);
    ref.push(rs, coins);
    if (!(node.root() == ref.root()))
      roots_eq = false;
  }
  BOOST_CHECK_MESSAGE(roots_eq, "node root() == vendored root() across 300 blocks (wrap x2)");
  BOOST_CHECK_MESSAGE(matured_eq, "node pop() (matured set) == vendored pop() across 300 blocks");
}

BOOST_AUTO_TEST_CASE(regtest_n1_semantics) {
  CoinbaseMaturityRing r(1);
  BOOST_CHECK_MESSAGE(r.root() == CoinbaseMaturityRing::leaf_of({}), "N=1 empty root == leaf_of({})");
  std::vector<W12> cb1{Mk(11), Mk(12)};
  BOOST_CHECK_MESSAGE(r.pop(r.slot_of(1)).empty(), "N=1 height 1 matures nothing (genesis pushed nothing)");
  r.push(r.slot_of(1), cb1);
  BOOST_CHECK_MESSAGE(r.root() == CoinbaseMaturityRing::leaf_of(cb1), "N=1 root == leaf(block-1 coinbase)");
  BOOST_CHECK_MESSAGE(r.pop(r.slot_of(2)) == cb1, "N=1 height 2 matures block-1 coinbase (maturity == 1)");
}

BOOST_AUTO_TEST_CASE(word_to_w12_all_12_limbs) {
  std::array<uint8_t, 48> w{};
  for (int i = 0; i < 48; ++i)
    w[i] = (uint8_t)(i + 1);
  const W12 got = WordToW12(w.data());
  for (int i = 0; i < 12; ++i) {
    const uint32_t expect = (uint32_t)(4 * i + 1) | ((uint32_t)(4 * i + 2) << 8) | ((uint32_t)(4 * i + 3) << 16) |
                            ((uint32_t)(4 * i + 4) << 24);
    BOOST_CHECK_MESSAGE(got[i] == expect,
                        "WordToW12 limb " << i << " (top 4 limbs would be 0 under the i<8 truncation)");
  }
}

BOOST_AUTO_TEST_CASE(word_codec_equals_vendored_authority) {
  std::vector<std::array<uint8_t, 48>> cases;
  {
    std::array<uint8_t, 48> z{};
    cases.push_back(z);
  }
  {
    std::array<uint8_t, 48> m{};
    for (int i = 0; i < 12; ++i) {
      uint32_t v = KB_P - 1;
      m[4 * i] = v & 0xff;
      m[4 * i + 1] = (v >> 8) & 0xff;
      m[4 * i + 2] = (v >> 16) & 0xff;
      m[4 * i + 3] = (v >> 24) & 0xff;
    }
    cases.push_back(m);
  }
  for (int limb = 0; limb < 12; ++limb) {
    std::array<uint8_t, 48> e{};
    uint32_t v = KB_P - 1;
    e[4 * limb] = v & 0xff;
    e[4 * limb + 1] = (v >> 8) & 0xff;
    e[4 * limb + 2] = (v >> 16) & 0xff;
    e[4 * limb + 3] = (v >> 24) & 0xff;
    cases.push_back(e);
  }
  for (int r = 0; r < 512; ++r)
    cases.push_back(RandWordBytes());

  bool bytes_to_limbs_ok = true, limbs_to_bytes_ok = true;
  for (const auto& c : cases) {
    const auto node_limbs = specie::ledger::WordFromBytes(c.data());
    const specie_core::W12 auth_limbs = specie_wallet_abi::word_from_bytes(c.data());
    if (!std::equal(node_limbs.begin(), node_limbs.end(), auth_limbs.begin()))
      bytes_to_limbs_ok = false;
    const auto node_bytes = specie::ledger::WordToBytes(node_limbs);
    uint8_t auth_bytes[48];
    specie_wallet_abi::word_to_bytes(auth_limbs, auth_bytes);
    if (!std::equal(node_bytes.begin(), node_bytes.end(), auth_bytes))
      limbs_to_bytes_ok = false;
  }
  BOOST_CHECK_MESSAGE(bytes_to_limbs_ok,
                      "WordFromBytes == vendored word_from_bytes over all 12 limbs (random + edges)");
  BOOST_CHECK_MESSAGE(limbs_to_bytes_ok, "WordToBytes == vendored word_to_bytes over all 12 limbs (random + edges)");
}

BOOST_AUTO_TEST_CASE(ring_root_from_bytes_matches_vendored_authority) {
  CoinbaseMaturityRing node(128);
  specie_core::CoinbaseRing ref;
  bool eq = true;
  for (uint64_t h = 1; h <= 300 && eq; ++h) {
    const size_t ns = node.slot_of(h), rs = ref.slot_of(h);
    node.pop(ns);
    ref.pop(rs);
    std::vector<W12> node_coins, ref_coins;
    for (uint32_t k = 0; k < (h % 2) + 1; ++k) {
      const auto bytes = RandWordBytes();
      node_coins.push_back(WordToW12(bytes.data()));
      ref_coins.push_back(specie_wallet_abi::word_from_bytes(bytes.data()));
    }
    node.push(ns, node_coins);
    ref.push(rs, ref_coins);
    if (!(node.root() == ref.root()))
      eq = false;
  }
  BOOST_CHECK_MESSAGE(eq, "node ringRoot (bytes->WordToW12->fold) == vendored ringRoot (bytes->word_from_bytes->fold)");
}

BOOST_AUTO_TEST_SUITE_END()
