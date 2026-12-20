// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Check durable invalidation and reconsideration when a fork's parent exists only in memory.
#include <chainstate/block_submit_outcome.h>
#include <chainstate/body_store.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/chainstate_manager.hpp>
#include <chainstate/validation.hpp>
#include <node/node_context.hpp>
#include <storage/block_db.hpp>
#include <test/util/setup_common.h>

#include <boost/test/unit_test.hpp>

#include <array>

namespace {
using specie::node::NodeContext;
using specie::validation::ValidationState;
using Outcome = specie::chainstate::BlockSubmitOutcome;

struct ForkSetup : BasicTestingSetup {
  const std::unique_ptr<specie::chainstate::ChainParams> params = specie::chainstate::ChainParams::CreateRegTest();
  const std::filesystem::path dir = m_path_root / "receiver";
  std::array<CBlockHeader, 3> headers;
  std::array<std::vector<uint8_t>, 3> blocks;

  ForkSetup() {
    NodeContext source(*params, m_path_root / "source");
    BOOST_REQUIRE(source.Startup());
    BOOST_REQUIRE(source.MineTo(headers.size()));
    LOCK(::cs_main);
    for (size_t i = 0; i < headers.size(); ++i) {
      const auto* entry = source.Chainstate().GetTip()->GetAncestor(static_cast<int>(i + 1));
      BOOST_REQUIRE(entry);
      headers[i] = entry->GetBlockHeader();
      const auto bytes = headers[i].Serialize();
      blocks[i].assign(bytes.begin(), bytes.end());
      std::vector<uint8_t> body;
      BOOST_REQUIRE(source.Bodies().ReadBody(entry->GetBlockPos(), body));
      blocks[i].insert(blocks[i].end(), body.begin(), body.end());
    }
  }
};

void AdmitHeader(NodeContext& node, const CBlockHeader& header) {
  LOCK(::cs_main);
  ValidationState state;
  BOOST_REQUIRE_MESSAGE(node.Chainstate().AcceptBlockHeader(header, state), state.GetRejectReason());
}
}

BOOST_FIXTURE_TEST_SUITE(deferred_failed_blocks, ForkSetup)

BOOST_AUTO_TEST_CASE(failed_children_relink_before_selection_and_reconsider_restores_their_bodies) {
  const uint256 child = headers[1].GetHash();
  const uint256 grandchild = headers[2].GetHash();
  {
    NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    AdmitHeader(node, headers[0]);
    BOOST_REQUIRE(node.SubmitBlock(blocks[1]) == Outcome::STORED);
    BOOST_REQUIRE(node.SubmitBlock(blocks[2]) == Outcome::STORED);
    BOOST_REQUIRE(node.InvalidateBlock(grandchild));
    BOOST_REQUIRE(node.InvalidateBlock(child));
  }
  {
    NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    LOCK(::cs_main);
    auto& chain = node.Chainstate();
    chain.SetCheckBlockIndex(true);
    BOOST_CHECK(!chain.LookupBlockIndex(headers[0].GetHash()));
    BOOST_CHECK(!chain.LookupBlockIndex(child));
    AdmitHeader(node, headers[0]);
    for (const uint256& hash : {child, grandchild}) {
      const auto* entry = chain.LookupBlockIndex(hash);
      BOOST_REQUIRE(entry);
      BOOST_CHECK(entry->nStatus & BLOCK_FAILED_VALID);
      BOOST_CHECK(!entry->GetBlockPos().IsNull());
    }
    BOOST_CHECK(chain.GetBestHeader()->GetBlockHash() == headers[0].GetHash());
    ValidationState state;
    BOOST_CHECK(!chain.AcceptBlockHeader(headers[1], state));
    BOOST_CHECK(state.GetRejectClass() == ValidationState::RejectClass::CACHED_INVALID);
    BOOST_REQUIRE(node.SubmitBlock(blocks[0]) == Outcome::CONNECTED);
    BOOST_CHECK_EQUAL(node.Height(), 1);
    BOOST_REQUIRE(node.ReconsiderBlock(child));
    BOOST_CHECK(chain.GetTip()->GetBlockHash() == grandchild);
  }
  NodeContext reopened(*params, dir);
  BOOST_REQUIRE(reopened.Startup());
  BOOST_CHECK_EQUAL(reopened.BestBlockHashHex(), grandchild.ToString());
}

BOOST_AUTO_TEST_CASE(stale_marker_cannot_restore_a_cleared_failure_when_the_parent_returns) {
  const uint256 child = headers[1].GetHash();
  {
    NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    AdmitHeader(node, headers[0]);
    AdmitHeader(node, headers[1]);
    BOOST_REQUIRE(node.InvalidateBlock(child));
    BOOST_REQUIRE(node.ReconsiderBlock(child));
    // The disk state after reconsider writes the index but before it removes the marker.
    node.Db().AddFailedMark(std::span<const uint8_t>(child.begin(), 32));
  }
  NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  LOCK(::cs_main);
  BOOST_CHECK(!node.Chainstate().LookupBlockIndex(headers[0].GetHash()));
  AdmitHeader(node, headers[0]);
  AdmitHeader(node, headers[1]);
  BOOST_CHECK(node.Chainstate().GetBestHeader()->GetBlockHash() == child);
}

BOOST_AUTO_TEST_SUITE_END()
