// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks that submitanchor derives an anchor's Bitcoin confirmation depth from the node's own chain.
// When the node tracks a Bitcoin header chain verified for proof of work and difficulty,
// NodeContext::BtcAnchorDepth computes the depth from that chain and never reads the caller's
// `btc_depth`. A block that has not been fed in has no derivable depth, so submitanchor rejects it
// instead of trusting a claim. A fed block gets its true depth, so an inflated depth from a
// compromised sidecar is ignored once the chain is configured.
#include <node/node_context.hpp>

#include <anchor/bitcoin_spv.h>
#include <anchor/spv_chain.h>

#include <arith_uint256.h>
#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <filesystem>
#include <string>

using namespace specie::spv;

namespace {
const uint32_t kEasyBits = 0x2000ffff;
uint256 PowLimitFor(uint32_t bits) {
  arith_uint256 t;
  t.SetCompact(bits);
  return ArithToUint256(t);
}
uint256 Val(uint64_t v) {
  return ArithToUint256(arith_uint256{v});
}
BtcHeader MineRoot(const uint256& prev, const uint256& root, uint32_t time, const uint256& pl) {
  BtcHeader h;
  h.version = 0x20000000;
  h.hashPrev = prev;
  h.merkleRoot = root;
  h.time = time;
  h.bits = kEasyBits;
  h.nonce = 0;
  while (!CheckHeaderPoW(h, pl))
    ++h.nonce;
  return h;
}
}

BOOST_AUTO_TEST_SUITE(btc_anchor_depth)

BOOST_AUTO_TEST_CASE(depth_is_derived_from_the_nodes_own_chain_not_the_caller) {
  namespace fs = std::filesystem;
  const fs::path dir = fs::temp_directory_path() / "specie-btc-anchor-depth";
  fs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);

  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  node->ConfigureBtcAnchorChain(cp, 0, SpvChainParams{pl, 2016});
  BOOST_REQUIRE(node->BtcAnchorChainConfigured());

  const BtcHeader a = MineRoot(cp.Hash(), Val(0xA1), 1000600, pl);
  BOOST_CHECK_MESSAGE(!node->BtcAnchorDepth(a.Hash()).has_value(),
                      "an un-fed anchor block has no derivable depth (no caller-attested fallback once configured)");

  const BtcHeader b2 = MineRoot(a.Hash(), Val(0xB2), 1001200, pl);
  const BtcHeader b3 = MineRoot(b2.Hash(), Val(0xB3), 1001800, pl);
  const BtcHeader b4 = MineRoot(b3.Hash(), Val(0xB4), 1002400, pl);
  BOOST_CHECK_EQUAL(node->SubmitBtcHeaders({a, b2, b3, b4}), 4);

  const auto d = node->BtcAnchorDepth(a.Hash());
  BOOST_REQUIRE(d.has_value());
  BOOST_CHECK_EQUAL(*d, 4);

  BOOST_CHECK_EQUAL(node->BtcAnchorDepth(b2.Hash()).value_or(-1), 3);
  BOOST_CHECK_EQUAL(node->BtcAnchorDepth(b3.Hash()).value_or(-1), 2);
  BOOST_CHECK_EQUAL(node->BtcAnchorDepth(b4.Hash()).value_or(-1), 1);
  BOOST_CHECK_EQUAL(node->BtcAnchorDepth(cp.Hash()).value_or(-1), 5);
  BOOST_CHECK_EQUAL(node->BtcAnchorTipHeight(), 4);

  const BtcHeader ghost = MineRoot(cp.Hash(), Val(0x6057), 1000600, pl);
  BOOST_CHECK(!node->BtcAnchorDepth(ghost.Hash()).has_value());

  // Resubmitting held headers counts them and leaves every depth unchanged.
  BOOST_CHECK_EQUAL(node->SubmitBtcHeaders({b3, b4}), 2);
  BOOST_CHECK_EQUAL(node->BtcAnchorDepth(a.Hash()).value_or(-1), 4);

  // Intake stops at the first header that does not connect; the headers after it are not taken.
  const BtcHeader b5 = MineRoot(b4.Hash(), Val(0xB5), 1003000, pl);
  const BtcHeader b6 = MineRoot(b5.Hash(), Val(0xB6), 1003600, pl);
  const BtcHeader stray = MineRoot(ghost.Hash(), Val(0x5A), 1003000, pl);
  BOOST_CHECK_EQUAL(node->SubmitBtcHeaders({stray, b5, b6}), 0);
  BOOST_CHECK_EQUAL(node->BtcAnchorDepth(a.Hash()).value_or(-1), 4);
  BOOST_CHECK(!node->BtcAnchorDepth(b5.Hash()).has_value());
  BOOST_CHECK_EQUAL(node->SubmitBtcHeaders({b5, stray, b6}), 1);
  BOOST_CHECK_EQUAL(node->BtcAnchorDepth(a.Hash()).value_or(-1), 5);
  BOOST_CHECK_EQUAL(node->BtcAnchorDepth(b5.Hash()).value_or(-1), 1);
  BOOST_CHECK(!node->BtcAnchorDepth(b6.Hash()).has_value());

  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(an_unconfigured_node_derives_no_depth_and_takes_no_headers) {
  namespace fs = std::filesystem;
  const fs::path dir = fs::temp_directory_path() / "specie-btc-anchor-depth-unconfigured";
  fs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_CHECK(!node->BtcAnchorChainConfigured());
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  const BtcHeader a = MineRoot(cp.Hash(), Val(0xA1), 1000600, pl);
  BOOST_CHECK_EQUAL(node->SubmitBtcHeaders({a}), -1);
  BOOST_CHECK(!node->BtcAnchorDepth(a.Hash()).has_value());
  BOOST_CHECK(!node->BtcAnchorDepth(cp.Hash()).has_value());
  BOOST_CHECK_EQUAL(node->BtcAnchorTipHeight(), -1);
  node.reset();
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
