// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks that a reorg across a restart does not halt the node.
// Bridge rollback normally restores an in-memory snapshot, which is empty after a restart.
// Disconnecting a block connected before the restart must therefore rebuild the bridge state from the
// chain, targeting the parent of the removed block (the tip still names the block being removed).
// The bridge is a pure function of the connected chain, so the rebuild has a correct answer.

#include <chainstate/block.hpp>
#include <chainstate/bridge_state.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/chainstate_manager.hpp>
#include <consensus/consensus_constants.h>
#include <kernel/cs_main.h>
#include <node/node_context.hpp>
#include <sync.h>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <filesystem>
#include <memory>
#include <string>

namespace sfs = std::filesystem;
using specie::tx::Word;

namespace {

Word W(uint8_t seed) {
  Word w{};
  for (size_t i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(seed + i);
  return w;
}

}

BOOST_AUTO_TEST_SUITE(bridge_reorg_restart)

BOOST_AUTO_TEST_CASE(a_disconnect_across_a_restart_rebuilds_instead_of_halting) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-reorg-restart";
  sfs::remove_all(dir);

  std::string tip_hex;
  Word bridge_at_2{};
  Word bridge_at_3_before_restart{};

  {
    auto node = specie::node::NodeContext::Create("regtest", dir);
    BOOST_REQUIRE(node->Startup());
    node->SetMiningOwner(W(0x11));
    BOOST_REQUIRE_MESSAGE(node->MineTo(3), "mine a short chain");
    tip_hex = node->BestBlockHashHex();
    bridge_at_3_before_restart = node->BridgeRoot();
  }

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE_MESSAGE(node->Startup(), "restart must come up on the persisted chain");
  node->SetMiningOwner(W(0x11));
  BOOST_REQUIRE_EQUAL(node->Height(), 3);
  BOOST_REQUIRE_MESSAGE(!node->HadFatalError(), "a clean restart raises no fatal error");

  const auto tip_hash = uint256::FromHex(tip_hex);
  BOOST_REQUIRE(tip_hash.has_value());

  BOOST_CHECK(node->BridgeRoot() == bridge_at_3_before_restart);
  const uint64_t rebuilds_before = node->BridgeRebuildCountForTest();
  const bool ok = node->InvalidateBlock(*tip_hash);
  BOOST_CHECK_MESSAGE(node->BridgeRebuildCountForTest() > rebuilds_before,
                      "the disconnect after a restart has no snapshot to restore, so it rebuilds from the chain");

  BOOST_CHECK_MESSAGE(!node->HadFatalError(),
                      "disconnecting a block connected BEFORE the restart poisoned the engine. The snapshot deque is "
                      "in-memory and empty after a restart, so RestoreTo cannot serve this — but the bridge is a pure "
                      "function of the chain, so the correct response is to replay to the parent, not to halt");
  BOOST_CHECK_MESSAGE(ok && node->Height() == 2,
                      "the reorg step must complete: height " << node->Height() << " (expected 2), returned "
                                                              << (ok ? "true" : "false"));

  bridge_at_2 = node->BridgeRoot();

  BOOST_CHECK_MESSAGE(!node->HadFatalError(),
                      "the rebuild must have verified against the parent's committed bridgeRoot without faulting");

  BOOST_CHECK_MESSAGE(
      node->ReconsiderBlock(*tip_hash),
      "reconsidering the block must succeed — the node has to survive the reorg being retried, which is "
      "what made the original halt recurring rather than one-off");
  BOOST_CHECK_MESSAGE(
      !node->HadFatalError(),
      "reconnecting after a rebuilt bridge must not fault: the rebuild has to leave the bridge describing "
      "the parent exactly, or this connect applies onto the wrong state");
  BOOST_CHECK_MESSAGE(node->Height() == 3, "the chain must be back at height 3, got " << node->Height());
  BOOST_CHECK(node->BridgeRoot() == bridge_at_3_before_restart);
  BOOST_CHECK_MESSAGE(
      node->BridgeRoot() == bridge_at_2,
      "the bridge root must be unchanged across the disconnect/reconnect round trip — on a chain with no "
      "bridge op that is the empty-registry value at both heights, so this pins the round trip completing "
      "without disturbing the bridge, NOT that state was rebuilt (see bridge_lifecycle_test the lock-end)");
}

BOOST_AUTO_TEST_CASE(corrupt_retained_snapshot_falls_back_to_rebuild_on_disconnect) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-corrupt-snapshot-fallback";
  sfs::remove_all(dir);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  node->SetMiningOwner(W(0x11));
  BOOST_REQUIRE(node->MineTo(3) && node->Height() == 3);

  const Word true_bridge_root = node->BridgeRoot();
  const auto tip_hash = uint256::FromHex(node->BestBlockHashHex());
  BOOST_REQUIRE(tip_hash.has_value());

  // Build a syntactically valid snapshot blob describing a different bridge state so Decode
  // succeeds and only the committed parent bridgeRoot check can catch the mismatch.
  specie::chainstate::BridgeState bogus;
  const Word bogus_cid = W(0x99);
  BOOST_REQUIRE(bogus.RegisterChain(bogus_cid, W(0x88)));
  BOOST_REQUIRE(bogus.CreditReserve(bogus_cid, 123'456));
  BOOST_REQUIRE(bogus.BridgeRoot(Word{}) != true_bridge_root);
  BOOST_REQUIRE(node->ReplaceBridgeSnapshotForTest(3, bogus.EncodeSnapshotBlob()));

  const uint64_t rebuilds_before = node->BridgeRebuildCountForTest();
  BOOST_CHECK_MESSAGE(node->InvalidateBlock(*tip_hash),
                      "disconnect must recover via fallback rebuild when the retained snapshot mismatches");
  BOOST_CHECK(!node->HadFatalError());
  BOOST_CHECK_EQUAL(node->Height(), 2);
  BOOST_CHECK_MESSAGE(node->BridgeRebuildCountForTest() > rebuilds_before,
                      "a mismatched retained snapshot must trigger fallback RebuildBridgeTo");
  BOOST_CHECK_MESSAGE(node->BridgeRoot() == true_bridge_root,
                      "live bridge root must match height 2's committed root after fallback rebuild");
  BOOST_CHECK_EQUAL(node->BridgeBalanceForTest(bogus_cid), 0ULL);

  node.reset();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(rebuild_aborts_on_intermediate_bridge_root_mismatch) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-rebuild-intermediate-mismatch";
  sfs::remove_all(dir);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  node->SetMiningOwner(W(0x11));
  BOOST_REQUIRE(node->MineTo(4) && node->Height() == 4);

  const auto h2_hex = node->BlockHashAtHeightHex(2);
  BOOST_REQUIRE(h2_hex.has_value());
  const auto h2_hash = uint256::FromHex(*h2_hex);
  BOOST_REQUIRE(h2_hash.has_value());

  // Corrupt only intermediate height 2's committed bridgeRoot while leaving target height 4 intact.
  bool rebuilt = true;
  {
    LOCK(::cs_main);
    ::CBlockIndex* mid = node->Chainstate().BlockManagerForRecovery().LookupBlockIndex(*h2_hash);
    BOOST_REQUIRE(mid != nullptr);
    mid->bridgeRoot.begin()[0] ^= 0xFF;
    rebuilt = node->RebuildBridgeTo(node->Chainstate().ActiveTip(), true);
  }
  BOOST_CHECK_MESSAGE(!rebuilt,
                      "RebuildBridgeTo must abort on an intermediate height's bridgeRoot mismatch, "
                      "not check only the target height");

  node.reset();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
