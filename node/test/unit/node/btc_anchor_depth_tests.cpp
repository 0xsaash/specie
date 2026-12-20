// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks that submitanchor derives an anchor's Bitcoin confirmation depth from the node's own chain.
// When the node tracks a Bitcoin header chain verified for proof of work and difficulty,
// NodeContext::BtcAnchorDepth computes the depth from that chain and never reads the caller's
// `btc_depth`. A block that has not been fed in has no derivable depth, so submitanchor rejects it
// instead of trusting a claim. A fed block gets its true depth, so an inflated depth from a
// compromised sidecar is ignored once the chain is configured.
#include <node/node_context.hpp>

#include <anchor/anchor_watcher.h>
#include <anchor/bitcoin_spv.h>
#include <anchor/spv_chain.h>
#include <storage/block_db.hpp>
#include <test/util/rpc_setup.h>

#include <arith_uint256.h>
#include <crypto/hex_base.h>
#include <dbwrapper.h>
#include <rpc/protocol.h>
#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <filesystem>
#include <limits>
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

BOOST_AUTO_TEST_CASE(startup_preserves_an_unreadable_anchor_conflict) {
  namespace fs = std::filesystem;
  const fs::path dir = fs::temp_directory_path() / "specie-btc-anchor-conflict-corrupt";
  fs::remove_all(dir);
  {
    auto node = specie::node::NodeContext::Create("regtest", dir);
    BOOST_REQUIRE(node->Startup());
    BOOST_CHECK(node->GetAnchorConflicts().empty());
  }
  const DBParams params{.path = dir / "blockdb", .cache_bytes = size_t{1} << 20};
  const std::string key{"AC"};
  const std::vector<uint8_t> truncated{1, 0, 0, 0};
  {
    CDBWrapper db(params);
    db.Write(key, truncated, true);
  }
  {
    auto node = specie::node::NodeContext::Create("regtest", dir);
    BOOST_CHECK(!node->Startup());
  }
  {
    CDBWrapper db(params);
    std::vector<uint8_t> stored;
    BOOST_REQUIRE(db.Read(key, stored));
    BOOST_CHECK(stored == truncated);
  }
  fs::remove_all(dir);
}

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

BOOST_AUTO_TEST_CASE(out_of_range_anchor_height_does_not_truncate_or_trigger_conflict) {
  namespace fs = std::filesystem;
  const fs::path dir = fs::temp_directory_path() / "specie-btc-anchor-height-bounds";
  fs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  node->SetAggproofEnforce(false);
  BOOST_REQUIRE(node->MineTo(20));
  BOOST_REQUIRE_EQUAL(node->Height(), 20);

  const auto id5 = node->HeaderIdAtHeight(5);
  BOOST_REQUIRE(id5.has_value());
  BOOST_CHECK(node->AnchorIdHexAt(5).has_value());

  const uint64_t wrapped_heights[] = {
      (uint64_t{1} << 32) + 5,
      uint64_t{1} << 32,
      (uint64_t{1} << 63) + 5,
      static_cast<uint64_t>(std::numeric_limits<int>::max()) + 1,
      std::numeric_limits<uint64_t>::max(),
  };
  for (uint64_t h : wrapped_heights) {
    BOOST_CHECK_MESSAGE(!node->HeaderIdAtHeight(h).has_value(),
                        "HeaderIdAtHeight must reject out-of-range height " << h << " without truncating to int");
    BOOST_CHECK_MESSAGE(!node->AnchorIdHexAt(h).has_value(), "AnchorIdHexAt must reject out-of-range height " << h);
    BOOST_CHECK_MESSAGE(!node->RaiseFinalityFloor(h, *id5), "RaiseFinalityFloor must reject out-of-range height " << h);
  }
  BOOST_CHECK_EQUAL(node->FinalityFloor(), 0u);

  // AnchorState::Observe wired to NodeContext::HeaderIdAtHeight must treat 2^32 + 5 as
  // NotYetValidated, never as a Conflict against block 5.
  specie::anchor::AnchorId bogus_id{};
  bogus_id.fill(0xAB);
  specie::anchor::AnchorState watcher(0, 6);
  auto id_at = [&node](uint64_t h) { return node->HeaderIdAtHeight(h); };
  for (uint64_t h : wrapped_heights) {
    const specie::anchor::ObservedAnchor obs{specie::anchor::Anchor{h, bogus_id}, uint256{}, 100, 6};
    const auto verdict = watcher.Observe(obs, id_at, 20);
    BOOST_CHECK_MESSAGE(verdict == specie::anchor::Ingest::NotYetValidated,
                        "out-of-range anchor height " << h << " must yield NotYetValidated, not Conflict");
  }
  BOOST_CHECK_EQUAL(watcher.FinalityFloor(), 0u);

  // Configure a 6-deep Bitcoin SPV chain and check RaiseFinalityFloorForBtcAnchor rejects
  // wrapped/high-bit heights while accepting the genuine height 5.
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  node->ConfigureBtcAnchorChain(cp, 0, SpvChainParams{pl, 2016});
  BtcHeader prev = cp;
  BtcHeader anchor_hdr{};
  for (int i = 0; i < 6; ++i) {
    prev = MineRoot(prev.Hash(), Val(0xC0 + i), 1000600 + 600 * i, pl);
    if (i == 0)
      anchor_hdr = prev;
    BOOST_REQUIRE_EQUAL(node->SubmitBtcHeaders({prev}), 1);
  }
  for (uint64_t h : wrapped_heights) {
    BOOST_CHECK(!node->RaiseFinalityFloorForBtcAnchor(h, *id5, anchor_hdr.Hash(), 6));
  }
  BOOST_CHECK_EQUAL(node->FinalityFloor(), 0u);
  BOOST_CHECK(node->RaiseFinalityFloorForBtcAnchor(5, *id5, anchor_hdr.Hash(), 6));
  BOOST_CHECK_EQUAL(node->FinalityFloor(), 5u);

  node.reset();
  fs::remove_all(dir);
}

BOOST_FIXTURE_TEST_CASE(failed_header_batch_can_be_retried_and_survives_restart, RPCTestingSetup) {
  const auto dir = m_path_root / "header-batch";
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot({}, Val(1), 1000000, pl);
  const BtcHeader original = MineRoot(cp.Hash(), Val(2), 1000600, pl);
  const BtcHeader fork = MineRoot(cp.Hash(), Val(3), 1000600, pl);
  const BtcHeader fork_tip = MineRoot(fork.Hash(), Val(4), 1001200, pl);
  const BtcHeader side = MineRoot(cp.Hash(), Val(5), 1000600, pl);
  const BtcHeader side_child = MineRoot(side.Hash(), Val(6), 1001200, pl);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  node->ConfigureBtcAnchorChain(cp, 0, SpvChainParams{pl, 2016});
  BOOST_REQUIRE(node->Startup());
  BOOST_REQUIRE_EQUAL(node->SubmitBtcHeaders({original}), 1);
  node->SetAggproofEnforce(false);
  BOOST_REQUIRE(node->MineTo(20));
  const auto floor_id = node->HeaderIdAtHeight(5);
  BOOST_REQUIRE(floor_id);
  BOOST_REQUIRE(node->RaiseFinalityFloorForBtcAnchor(5, *floor_id, original.Hash(), 1));

  JSONRPCRequest request;
  request.context = node.get();
  request.strMethod = "submitbtcheaders";
  UniValue headers(UniValue::VARR);
  for (const auto& h : {original, fork, fork_tip, side, side})
    headers.push_back(HexStr(BtcHeaderToBytes(h)));
  request.params = UniValue(UniValue::VARR);
  request.params.push_back(headers);
  if (RPCIsInWarmup(nullptr))
    SetRPCWarmupFinished();

  node->Db().TestSetFailWrites(true);
  BOOST_CHECK_EXCEPTION(tableRPC.execute(request), UniValue, [](const UniValue& error) {
    return error.find_value("code").getInt<int>() == RPC_DATABASE_ERROR;
  });
  BOOST_CHECK(node->BtcAnchorTipHash() == original.Hash());
  BOOST_CHECK_EQUAL(node->BtcAnchorDepth(original.Hash()).value_or(-1), 1);
  BOOST_CHECK(!node->BtcAnchorDepth(fork_tip.Hash()));
  BOOST_CHECK_EQUAL(node->BtcFloorBackingStatus(), "backed");
  BOOST_CHECK_EQUAL(node->SubmitBtcHeaders({original}), 1);

  node->Db().TestSetFailWrites(false);
  BOOST_CHECK_EQUAL(node->SubmitBtcHeaders({fork_tip}), 0);
  BOOST_CHECK_EQUAL(node->SubmitBtcHeaders({side_child}), 0);
  const auto reply = tableRPC.execute(request);
  BOOST_CHECK_EQUAL(reply.find_value("accepted").getInt<int>(), 5);
  BOOST_CHECK_EQUAL(reply.find_value("tip_hash").get_str(), fork_tip.Hash().GetHex());
  BOOST_CHECK_EQUAL(node->BtcFloorBackingStatus(), "unbacked");

  node.reset();
  node = specie::node::NodeContext::Create("regtest", dir);
  node->ConfigureBtcAnchorChain(cp, 0, SpvChainParams{pl, 2016});
  BOOST_REQUIRE(node->Startup());
  BOOST_CHECK(node->BtcAnchorTipHash() == fork_tip.Hash());
  BOOST_CHECK_EQUAL(node->BtcAnchorDepth(fork.Hash()).value_or(-1), 2);
  BOOST_CHECK_EQUAL(node->BtcFloorBackingStatus(), "unbacked");
  BOOST_CHECK_EQUAL(node->SubmitBtcHeaders({side_child}), 1);
}

BOOST_AUTO_TEST_CASE(spv_headers_persist_across_node_restart) {
  namespace fs = std::filesystem;
  const fs::path dir = fs::temp_directory_path() / "specie-btc-anchor-spv-persist";
  fs::remove_all(dir);

  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  const BtcHeader h1 = MineRoot(cp.Hash(), Val(0xA1), 1000600, pl);
  const BtcHeader h2 = MineRoot(h1.Hash(), Val(0xA2), 1001200, pl);
  const BtcHeader h3 = MineRoot(h2.Hash(), Val(0xA3), 1001800, pl);

  {
    auto node = specie::node::NodeContext::Create("regtest", dir);
    node->ConfigureBtcAnchorChain(cp, 0, SpvChainParams{pl, 2016});
    BOOST_REQUIRE(node->Startup());
    BOOST_REQUIRE_EQUAL(node->SubmitBtcHeaders({h1, h2, h3}), 3);
    BOOST_CHECK_EQUAL(node->BtcAnchorTipHeight(), 3);
    BOOST_CHECK(node->BtcAnchorTipHash() == h3.Hash());
  }

  // Reopen on the same datadir (init.cpp order: ConfigureBtcAnchorChain before Startup).
  {
    auto node = specie::node::NodeContext::Create("regtest", dir);
    node->ConfigureBtcAnchorChain(cp, 0, SpvChainParams{pl, 2016});
    BOOST_REQUIRE(node->Startup());
    BOOST_CHECK_EQUAL(node->BtcAnchorTipHeight(), 3);
    BOOST_CHECK(node->BtcAnchorTipHash() == h3.Hash());
    BOOST_CHECK_EQUAL(node->BtcAnchorTipTime(), h3.time);
    BOOST_CHECK_EQUAL(node->BtcAnchorDepth(h1.Hash()).value_or(-1), 3);
  }

  // Reopen with Startup before ConfigureBtcAnchorChain as well.
  {
    auto node = specie::node::NodeContext::Create("regtest", dir);
    BOOST_REQUIRE(node->Startup());
    node->ConfigureBtcAnchorChain(cp, 0, SpvChainParams{pl, 2016});
    BOOST_CHECK_EQUAL(node->BtcAnchorTipHeight(), 3);
    BOOST_CHECK(node->BtcAnchorTipHash() == h3.Hash());
    BOOST_CHECK_EQUAL(node->BtcAnchorDepth(h1.Hash()).value_or(-1), 3);
  }

  fs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
