// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks that an unreadable or corrupt own stored block body halts the node.
// It must not condemn the block or punish the peer that sent it: the fault is local (disk or
// storage), so marking a valid block failed would be wrong. A body that is genuinely absent is a
// different case and keeps the empty-payload fallback. The trigger is a reorg that reconnects an
// older block whose body is re-read from disk. A coverage miss during reconstruction must not turn
// into a sticky body mismatch.

#include <chainstate/block.hpp>
#include <chainstate/chainparams.hpp>
#include <node/node_context.hpp>
#include <chainstate/chainstate_manager.hpp>
#include <chain.h>
#include <sync.h>
#include <kernel/cs_main.h>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <filesystem>
#include <memory>
#include <string>

namespace sfs = std::filesystem;

BOOST_AUTO_TEST_SUITE(own_body_polarity)

BOOST_AUTO_TEST_CASE(an_unreadable_own_body_halts_instead_of_condemning_the_block) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-own-body-polarity";
  sfs::remove_all(dir);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  specie::tx::Word owner{};
  owner[0] = 0x11;
  node->SetMiningOwner(owner);
  BOOST_REQUIRE_MESSAGE(node->MineTo(3), "mine a short chain to flap");
  BOOST_REQUIRE_EQUAL(node->Height(), 3);

  const std::string tip_hex = node->BestBlockHashHex();
  const auto tip_hash = uint256::FromHex(tip_hex);
  BOOST_REQUIRE(tip_hash.has_value());

  BOOST_REQUIRE_MESSAGE(node->InvalidateBlock(*tip_hash) && node->Height() == 2,
                        "invalidate the tip -> height back to 2");
  BOOST_REQUIRE_MESSAGE(!node->HadFatalError(), "no fatal error yet — the flap itself is normal");

  node->SetBodyReadFailForTest(true);
  BOOST_CHECK_MESSAGE(!node->ReconsiderBlock(*tip_hash), "a reconsider that hits an unreadable body reports failure");

  BOOST_CHECK_MESSAGE(
      node->HadFatalError(),
      "an unreadable OWN block body did NOT raise a fatal error. It is indistinguishable from 'we do not "
      "have this body', so the empty-payload fallback runs, the state root misses, and a VALID block is "
      "durably condemned and an honest peer punished — for OUR disk. The ancestor-body case in the same "
      "function already halts; these two polarities must agree");

  {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = node->Chainstate().LookupBlockIndex(*tip_hash);
    BOOST_REQUIRE_MESSAGE(pi != nullptr, "the invalidated/reconsidered block index is still present");
    BOOST_CHECK_MESSAGE(
        !(pi->nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)),
        "an unreadable OWN body must HALT, never durably mark the block FAILED — else a transient reorg-"
        "reconnect read error permanently condemns a VALID block and bans the honest peer serving it");
  }
  node->SetBodyReadFailForTest(false);
  BOOST_CHECK_MESSAGE(node->Height() == 2 || node->Height() == 3,
                      "the tip should be at the flap point or restored, not somewhere a condemnation would leave it");
}

BOOST_AUTO_TEST_CASE(a_coverage_miss_at_reconstruct_does_not_become_a_sticky_body_mismatch) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-m3-reconstruct-coverage";
  sfs::remove_all(dir);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  specie::tx::Word owner{};
  owner[0] = 0x11;
  node->SetMiningOwner(owner);

  BOOST_REQUIRE_MESSAGE(node->MineTo(10), "mine a chain past AGG_LAG");
  BOOST_REQUIRE_EQUAL(node->Height(), 10);

  node->SetAggproofEnforce(true);
  WITH_LOCK(::cs_main, node->Chainstate().SetCoverageGate([](const ::CBlockIndex&) { return true; }));

  const auto tip_hash = uint256::FromHex(node->BestBlockHashHex());
  BOOST_REQUIRE(tip_hash.has_value());

  BOOST_REQUIRE_MESSAGE(node->InvalidateBlock(*tip_hash) && node->Height() == 9, "invalidate tip → height 9");
  BOOST_CHECK(node->ReconsiderBlock(*tip_hash));

  BOOST_CHECK_MESSAGE(!node->HadFatalError(), "a coverage miss is not a fatal condition");
  BOOST_CHECK_MESSAGE(
      node->Height() == 10,
      "the reconsidered block must RE-CONNECT: a coverage miss at reconstruct time must not be relabelled "
      "BODY_MISMATCH (which parks it in the process-local m_reconstruct_failed set — stuck until restart). "
      "Got height "
          << node->Height() << ", expected 10");
}

BOOST_AUTO_TEST_SUITE_END()
