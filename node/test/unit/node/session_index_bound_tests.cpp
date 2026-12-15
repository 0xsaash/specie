// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that the session block index stops growing and that eviction is free.
// m_blockindex backs getblock/getblockstats and caches bodies the connect path re-reads.
// Properties: (1) the index stops growing at IndexWindow(); (2) an evicted block is still readable
// because GetBlockBody falls back to the on-disk BodyStore; (3) eviction adds no steady-state
// body reads to connect. IndexWindow() is 2x coinbase maturity (floor 64), since the maturity
// ring walks that many ancestor bodies under cs_main; case (3) measures this directly.

#include <node/node_context.hpp>
#include <chainstate/chainparams.hpp>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <filesystem>
#include <memory>
#include <string>
#include <vector>

using namespace specie::tx;
namespace sfs = std::filesystem;

namespace {

struct Chain {
  sfs::path dir;
  std::unique_ptr<specie::node::NodeContext> node;
  Word owner{};
  std::vector<std::string> hashes{1};

  explicit Chain(const char* name) : dir(sfs::temp_directory_path() / name) {
    sfs::remove_all(dir);
    node = specie::node::NodeContext::Create("regtest", dir);
    BOOST_REQUIRE(node->Startup());
    owner[0] = 0x22;
  }
  void MineTo(int n) {
    for (int h = static_cast<int>(hashes.size()); h <= n; ++h) {
      BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission(static_cast<uint64_t>(h)), owner}}),
                            "connect block " << h);
      hashes.push_back(node->BestBlockHashHex());
    }
    BOOST_REQUIRE_EQUAL(node->Height(), n);
  }
  ~Chain() {
    node.reset();
    sfs::remove_all(dir);
  }
};

}

BOOST_AUTO_TEST_SUITE(session_index_bound)

BOOST_AUTO_TEST_CASE(block_index_stops_growing_at_the_window) {
  Chain c("specie_session_index_bound");
  const std::size_t W = c.node->IndexWindow();
  BOOST_REQUIRE_EQUAL(specie::chainstate::ChainParams::CreateRegTest()->GetConsensus().nCoinbaseMaturity, 8);
  BOOST_CHECK_MESSAGE(W == 64u, "regtest window is the 64-block floor (2 x maturity 8 = 16 is below it), got " << W);
  const int n = static_cast<int>(W) + 40;
  // Genesis is not indexed, so block W is the one that fills the window and block W + 1 is the
  // first to evict.
  c.MineTo(static_cast<int>(W) - 1);
  BOOST_CHECK_EQUAL(c.node->IndexedBlockCount(), W - 1);
  c.MineTo(static_cast<int>(W));
  BOOST_CHECK_EQUAL(c.node->IndexedBlockCount(), W);
  c.MineTo(static_cast<int>(W) + 1);
  BOOST_CHECK_EQUAL(c.node->IndexedBlockCount(), W);
  c.MineTo(n);

  BOOST_CHECK_MESSAGE(c.node->IndexedBlockCount() == W,
                      "the session block index must cap at IndexWindow() ("
                          << W << "), got " << c.node->IndexedBlockCount() << " after connecting " << n
                          << " blocks — unbounded it would be " << n
                          << ", which is the defect this bound exists to remove");
}

BOOST_AUTO_TEST_CASE(an_evicted_block_is_still_readable_from_disk) {
  Chain c("specie_session_index_fallback");
  const std::size_t W = c.node->IndexWindow();
  const int n = static_cast<int>(W) + 40;
  c.MineTo(n);

  // The window keeps the newest blocks: reading the tip costs no disk read, reading block 1 does.
  BlockBody tip_body;
  int tip_height = 0;
  const uint64_t r0 = c.node->BodyReadCount();
  BOOST_REQUIRE(c.node->GetBlockBody(c.hashes[n], tip_body, tip_height));
  BOOST_CHECK_EQUAL(tip_height, n);
  BOOST_CHECK_MESSAGE(c.node->BodyReadCount() == r0, "the tip is still in the session index");
  BlockBody edge_body;
  int edge_height = 0;
  BOOST_REQUIRE(c.node->GetBlockBody(c.hashes[n - static_cast<int>(W) + 1], edge_body, edge_height));
  BOOST_CHECK_EQUAL(edge_height, n - static_cast<int>(W) + 1);
  BOOST_CHECK_MESSAGE(c.node->BodyReadCount() == r0, "the oldest block inside the window is still indexed");

  BlockBody body;
  int height = 0;
  BOOST_REQUIRE_MESSAGE(
      c.node->GetBlockBody(c.hashes[1], body, height),
      "block 1 was evicted from the session index and could NOT be read back — GetBlockBody's BodyStore "
      "fallback is what makes eviction safe; without it this bound is data loss");
  BOOST_CHECK_EQUAL(height, 1);
  BOOST_CHECK_MESSAGE(c.node->BodyReadCount() > r0, "block 1 was evicted, so it is read from disk");
  BOOST_REQUIRE_EQUAL(body.coinbase.size(), 1u);
  BOOST_CHECK_EQUAL(body.coinbase[0].amount, Emission(1));
  BOOST_CHECK(body.coinbase[0].owner == c.owner);
}

BOOST_AUTO_TEST_CASE(eviction_adds_no_body_reads_to_the_connect_path) {
  Chain c("specie_session_index_readrate");
  const int W = static_cast<int>(c.node->IndexWindow());

  c.MineTo(W / 2);
  const uint64_t b0 = c.node->BodyReadCount();
  c.MineTo(W / 2 + 20);
  const double before = (c.node->BodyReadCount() - b0) / 20.0;

  c.MineTo(W + 40);
  const uint64_t a0 = c.node->BodyReadCount();
  c.MineTo(W + 60);
  const double after = (c.node->BodyReadCount() - a0) / 20.0;

  BOOST_CHECK_MESSAGE(after == before,
                      "evicting on every connect raised the body-read rate from "
                          << before << " to " << after << " per connect — the window (" << W
                          << ") is not covering the coinbase-maturity ring walk, so the "
                             "ring is now missing into the BodyStore under ::cs_main on every block");
}

BOOST_AUTO_TEST_SUITE_END()
