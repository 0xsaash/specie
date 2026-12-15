// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks the startup decision about persisted bridge state, driven through a real node.
// The chain carries a real bridge-advancing block (an op-4 release), so a bridge that disagrees
// with the chain cannot diverge unnoticed. A clean restart adopts the bound state. A stranded
// bridge file is not silently adopted; when rebuilding from the chain fails, the node refuses to
// start rather than serve a bridge root no other node computes. The funded chain is seeded
// through the test seam.

#include <chainstate/block.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/pow.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/fold/mock_aggregate.hpp>
#include <node/node_context.hpp>
#include <logging.h>
#include <test/util/logging.h>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <memory>
#include <string>
#include <vector>

namespace sfs = std::filesystem;
using specie::tx::Word;

namespace {

Word W(uint8_t seed) {
  Word w{};
  for (size_t i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(seed + i);
  return w;
}

void GrindTemplate(std::vector<uint8_t>& blk) {
  auto p = specie::chainstate::ChainParams::CreateRegTest();
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(blk.data(), CBlockHeader::HEADER_SIZE));
  bool found = false;
  uint256 s;
  for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
    h.nNonce = static_cast<uint32_t>(n);
    if (specie::consensus::CheckProofOfWork(h, h.nBits, *p, specie::crypto::POWVerifyMode::MINING, &s)) {
      found = true;
      break;
    }
  }
  BOOST_REQUIRE(found);
  const auto ser = h.Serialize();
  std::copy(ser.begin(), ser.end(), blk.begin());
}

specie::tx::ReleaseWitness Witness() {
  specie::tx::ReleaseWitness w;
  w.proof = std::vector<uint8_t>(256, 0xAB);
  w.vk = std::vector<uint8_t>(64, 0xCD);
  for (size_t i = 0; i < specie::tx::pw::COUNT; ++i)
    w.params[i] = W(static_cast<uint8_t>(0x51 + i));
  return w;
}

struct Node {
  std::unique_ptr<specie::node::NodeContext> node;
  Node() = default;
  Node(Node&&) = default;
};

bool Open(Node& n, const sfs::path& dir, bool fresh) {
  if (fresh)
    sfs::remove_all(dir);
  n.node = specie::node::NodeContext::Create("regtest", dir);
  if (!n.node->Startup())
    return false;
  if (!n.node->EnableMockProof())
    return false;
  n.node->SetAggproofEnforce(true);
  n.node->SetMiningOwner(W(0x11));
  return true;
}

Word ConnectARelease(Node& n, const Word& chain_id, uint64_t balance, uint64_t net, const Word& nf) {
  BOOST_REQUIRE(n.node->MineTo(static_cast<int>(specie::consensus::AGG_LAG) + 2));
  n.node->SeedBridgeForTest(chain_id, W(0x90), balance);

  specie::tx::BlockRelease r;
  r.chain_id = chain_id;
  r.gross = net;
  r.dest = W(0xD0);
  r.nf = nf;

  auto bytes = n.node->AssembleTemplateBlockBytesWithReleases(W(0x11), {r}, {Witness()});
  BOOST_REQUIRE_MESSAGE(bytes.has_value(), "the node must assemble a release-bearing template");
  GrindTemplate(*bytes);
  BOOST_REQUIRE_MESSAGE(
      n.node->SubmitBlock(*bytes) == specie::chainstate::BlockSubmitOutcome::CONNECTED,
      "the release-bearing block must connect, or nothing below is exercising a bridge-advancing chain");
  return n.node->BridgeRoot();
}

void CheckSameBridgeView(const specie::node::NodeContext::BridgeEligibility& a,
                         const specie::node::NodeContext::BridgeEligibility& b) {
  BOOST_CHECK_EQUAL(a.registered, b.registered);
  BOOST_CHECK_EQUAL(a.vk_commit, b.vk_commit);
  BOOST_CHECK_EQUAL(a.burn_contract, b.burn_contract);
  BOOST_CHECK_EQUAL(a.anchor, b.anchor);
  BOOST_CHECK_EQUAL(a.balance, b.balance);
  BOOST_CHECK_EQUAL(a.tip_hash, b.tip_hash);
  BOOST_CHECK_EQUAL(a.tip_height, b.tip_height);
  BOOST_REQUIRE_EQUAL(a.nullifiers_spent.size(), b.nullifiers_spent.size());
  for (size_t i = 0; i < a.nullifiers_spent.size(); ++i)
    BOOST_CHECK_EQUAL(a.nullifiers_spent[i], b.nullifiers_spent[i]);
}

}

BOOST_AUTO_TEST_SUITE(bridge_restart_reconcile)

BOOST_AUTO_TEST_CASE(a_clean_restart_adopts_the_bound_state) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-reconcile-clean";
  const Word cid = W(0x70), nf = W(0x44);
  const Word unspent_nf = W(0x46);
  Word root_before{};
  uint64_t balance_before = 0;
  specie::node::NodeContext::BridgeEligibility view_before;

  {
    Node n;
    BOOST_REQUIRE(Open(n, dir, true));
    root_before = ConnectARelease(n, cid, 500'000, 100'000, nf);
    balance_before = n.node->BridgeBalanceForTest(cid);
    BOOST_REQUIRE_MESSAGE(balance_before == 400'000, "the release debits its gross from the pool");
    view_before = n.node->GetBridgeEligibility(cid, {nf, unspent_nf});
    BOOST_REQUIRE_EQUAL(view_before.nullifiers_spent.size(), 2u);
    BOOST_REQUIRE(view_before.nullifiers_spent[0]);
    BOOST_REQUIRE(!view_before.nullifiers_spent[1]);
  }

  Node again;
  BOOST_REQUIRE_MESSAGE(Open(again, dir, false),
                        "a clean restart over a bridge-advancing chain must start — the file is bound to the tip");
  BOOST_CHECK_MESSAGE(
      again.node->BridgeRoot() == root_before,
      "the restarted node must come up on the SAME bridgeRoot; a different one means the durable state was "
      "not adopted and the next block would be judged against the wrong bridge");
  BOOST_CHECK_MESSAGE(again.node->BridgeBalanceForTest(cid) == balance_before,
                      "and the reserve balance must survive the restart");
  // The nullifier view and tip survive the restart, not only the root and the balance.
  CheckSameBridgeView(view_before, again.node->GetBridgeEligibility(cid, {nf, unspent_nf}));
}

BOOST_AUTO_TEST_CASE(a_stranded_bridge_file_is_not_silently_adopted) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-reconcile-stranded";
  const Word cid = W(0x70), nf = W(0x45);

  {
    Node n;
    BOOST_REQUIRE(Open(n, dir, true));
    ConnectARelease(n, cid, 500'000, 100'000, nf);
  }

  const sfs::path f = dir / "bridge" / "bridge.dat";
  BOOST_REQUIRE_MESSAGE(sfs::exists(f), "the connect must have persisted a bridge file to strand");
  std::vector<uint8_t> raw;
  {
    std::ifstream in(f, std::ios::binary);
    raw.assign(std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>());
  }
  BOOST_REQUIRE(raw.size() > 96);
  raw[16] ^= 0x01;
  {
    std::ofstream out(f, std::ios::binary | std::ios::trunc);
    out.write(reinterpret_cast<const char*>(raw.data()), static_cast<std::streamsize>(raw.size()));
  }

  Node again;
  bool started;
  {
    [[maybe_unused]] static const bool s_log_started = [] {
      LogInstance().m_print_to_file = false;
      LogInstance().m_print_to_console = false;
      LogInstance().StartLogging();
      return true;
    }();

    ASSERT_DEBUG_LOG("FATAL: bridge state could not be rebuilt");
    started = Open(again, dir, false);
  }

  BOOST_CHECK_MESSAGE(
      !started,
      "the node STARTED on a bridge file bound to a block that is not the tip. The file is well-formed and "
      "self-consistent, so nothing below the reconciliation can catch this — the next block would be judged "
      "against a bridge that is not its parent's, and the honest chain durably condemned");
}

BOOST_AUTO_TEST_SUITE_END()
