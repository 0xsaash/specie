// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests ProducerTrailing against a real NodeContext rather than a scripted chain.
// The trailing replica is driven through NodeConfirmedChain, with effects re-derived from real
// block bodies, and must reproduce the header stateRoot at every confirmed height.
// Also covers the durable journal, storage errors read as absent, tx-bearing blocks, recovery
// after a process crash, and ring witnesses that stop on an unreadable ancestor then retry.

#include <node/producer_trailing.hpp>
#include <node/node_confirmed_chain.hpp>
#include <node/node_durable_blocks.hpp>
#include <node/node_context.hpp>
#include <node/node_producer_env.hpp>
#include <consensus/fold/witness_emitter.hpp>
#include <chainstate/chainparams.hpp>
#include <ledger/coin_state.hpp>
#include <ledger/word_codec.h>
#include <consensus/state_tree.hpp>
#include <tx/transaction.hpp>
#include <mempool/mempool.hpp>
#include "util/mempool_fixture.hpp"

#include <boost/test/unit_test.hpp>

#include <sys/wait.h>
#include <unistd.h>
#include <csignal>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <string>
#include <vector>

using specie::node::NodeContext;
using specie::node::NodeConfirmedChain;
using specie::node::NodeDurableBlocks;
using specie::node::ProducerTrailing;
using specie::ledger::CoinState;
using MO = specie::node::NodeContext::MintOutcome;

namespace {
bool LoadMempoolSigFixture(specie::tx::Word& owner, std::vector<std::vector<uint8_t>>& sigs) {
  std::ifstream f("node/test/fixtures/mempool_keys.bin", std::ios::binary);
  if (!f)
    return false;
  f.read(reinterpret_cast<char*>(owner.data()), 48);
  if (f.gcount() != 48)
    return false;
  for (int i = 0; i < specie::testfix::FIXTURE_NSIGS; ++i) {
    uint8_t lb[4];
    f.read(reinterpret_cast<char*>(lb), 4);
    if (f.gcount() != 4)
      return false;
    const uint32_t len = lb[0] | (lb[1] << 8) | (lb[2] << 16) | (uint32_t(lb[3]) << 24);
    std::vector<uint8_t> s(len);
    f.read(reinterpret_cast<char*>(s.data()), len);
    if ((uint32_t)f.gcount() != len)
      return false;
    sigs.push_back(std::move(s));
  }
  return true;
}
}

BOOST_AUTO_TEST_SUITE(producer_trailing_integration)

BOOST_AUTO_TEST_CASE(trailing_reproduces_header_stateroots_on_real_chain) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-pt-integ-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-pt-integ-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int T = 12;
  BOOST_REQUIRE(node.MineTo(T));
  BOOST_REQUIRE_EQUAL(node.Height(), T);

  NodeConfirmedChain chain(node);
  NodeDurableBlocks blocks(node);
  CoinState trailing(tdir);
  ProducerTrailing pt(trailing, chain, blocks);

  for (int64_t h = 1; h <= T; ++h) {
    BOOST_REQUIRE_MESSAGE(pt.CatchUpTo(h), "CatchUpTo(" << h << ") must reach the confirmed height");
    BOOST_CHECK_EQUAL(pt.Height(), h);
    specie::ledger::Word header_root{};
    BOOST_REQUIRE(node.GetConfirmedStateRoot(h, header_root));
    BOOST_CHECK_MESSAGE(pt.Root() == header_root,
                        "trailing Root() must equal header(" << h
                                                             << ").stateRoot (re-derived effects reproduce the chain)");
    BOOST_CHECK(pt.State() == ProducerTrailing::Health::Ok);
  }

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

BOOST_AUTO_TEST_CASE(durable_journal_inverts_the_trailing_replica_on_real_chain) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-pt-integ-durable-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-pt-integ-durable-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int T = 12;
  BOOST_REQUIRE(node.MineTo(T));

  NodeConfirmedChain chain(node);
  NodeDurableBlocks blocks(node);
  CoinState trailing(tdir);
  ProducerTrailing pt(trailing, chain, blocks);
  BOOST_REQUIRE(pt.CatchUpTo(T));

  uint256 hT{}, hTm1{}, parent{};
  BOOST_REQUIRE(node.ActiveBlockId(T, hT));
  BOOST_REQUIRE(node.ActiveBlockId(T - 1, hTm1));
  BOOST_REQUIRE(blocks.GetParentHash(hT, parent));
  BOOST_CHECK(parent == hTm1);

  std::vector<uint8_t> record;
  BOOST_REQUIRE(blocks.GetRevertJournal(T, hT, record));
  BOOST_REQUIRE(!record.empty());
  specie::ledger::Word reverted{};
  BOOST_REQUIRE(pt.Engine().RevertPlaced(record, reverted) == specie::ledger::CoinStateStatus::OK);
  specie::ledger::Word rTm1{};
  BOOST_REQUIRE(node.GetConfirmedStateRoot(T - 1, rTm1));
  BOOST_CHECK_MESSAGE(reverted == rTm1,
                      "the live durable record must revert the independently-built trailing R_T back to R_{T-1}");

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

BOOST_AUTO_TEST_CASE(durable_reads_translate_a_storage_throw_into_absent_not_an_escape) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-pt-integ-throwcatch-node";
  fs::remove_all(ndir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int T = 12;
  BOOST_REQUIRE(node.MineTo(T));

  NodeDurableBlocks blocks(node);
  uint256 hT{};
  BOOST_REQUIRE(node.ActiveBlockId(T, hT));

  {
    std::vector<uint8_t> record;
    uint256 parent{};
    BOOST_REQUIRE(blocks.GetRevertJournal(T, hT, record));
    BOOST_REQUIRE(blocks.GetParentHash(hT, parent));
  }

  node.Db().TestSetFailJournalReads(true);
  {
    std::vector<uint8_t> record;
    bool ret = true, threw = false;
    try {
      ret = blocks.GetRevertJournal(T, hT, record);
    } catch (...) {
      threw = true;
    }
    BOOST_CHECK_MESSAGE(!threw, "GetRevertJournal must CATCH a leveldb throw, not let it escape RevertOne");
    BOOST_CHECK_MESSAGE(!ret, "a thrown journal read is reported ABSENT (false) so RevertOne latches Stalled");
  }
  node.Db().TestSetFailJournalReads(false);

  node.Db().TestSetFailIndexReads(true);
  {
    uint256 parent{};
    bool ret = true, threw = false;
    try {
      ret = blocks.GetParentHash(hT, parent);
    } catch (...) {
      threw = true;
    }
    BOOST_CHECK_MESSAGE(!threw, "GetParentHash must CATCH a leveldb throw, not let it escape RevertOne");
    BOOST_CHECK_MESSAGE(!ret, "a thrown index read is reported ABSENT (false) so RevertOne latches Stalled");
  }
  node.Db().TestSetFailIndexReads(false);

  {
    std::vector<uint8_t> record;
    uint256 parent{};
    BOOST_CHECK(blocks.GetRevertJournal(T, hT, record));
    BOOST_CHECK(blocks.GetParentHash(hT, parent));
  }

  fs::remove_all(ndir);
}

BOOST_AUTO_TEST_CASE(trailing_tracks_and_reverts_a_tx_bearing_block_on_real_chain) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-pt-integ-tx-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-pt-integ-tx-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);

  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadMempoolSigFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS,
                        "load node/test/fixtures/mempool_keys.bin (run gen_mempool_fixture)");
  specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  m.tA.inputs[0].sig = sigs[3];

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN1_AMOUNT, owner}}) && node.Height() == 1);
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN2_AMOUNT, owner}}) && node.Height() == 2);
  for (int hh = 3; hh <= 10; ++hh)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
  {
    LOCK(::cs_main);
    BOOST_REQUIRE(node.Mempool().Accept(m.t1) == specie::mempool::AcceptResult::ACCEPTED);
    BOOST_REQUIRE(node.Mempool().Accept(m.tA) == specie::mempool::AcceptResult::ACCEPTED);
  }
  std::string h11;
  BOOST_REQUIRE_MESSAGE(node.GenerateBlock(owner, {}, h11) == MO::Connected, "mint the tx-bearing block");
  const int64_t T = node.Height();
  BOOST_REQUIRE_EQUAL(T, 11);
  BOOST_REQUIRE_MESSAGE(WITH_LOCK(::cs_main, return node.Mempool().Size()) == 0u,
                        "both spends were mined (not an empty block)");

  NodeConfirmedChain chain(node);
  NodeDurableBlocks blocks(node);
  CoinState trailing(tdir);
  ProducerTrailing pt(trailing, chain, blocks);
  for (int64_t h = 1; h <= T; ++h) {
    BOOST_REQUIRE_MESSAGE(pt.CatchUpTo(h), "CatchUpTo(" << h << ")");
    specie::ledger::Word header_root{};
    BOOST_REQUIRE(node.GetConfirmedStateRoot(h, header_root));
    BOOST_CHECK_MESSAGE(pt.Root() == header_root, "trailing reproduces header(" << h << ").stateRoot");
    BOOST_CHECK(pt.State() == ProducerTrailing::Health::Ok);
  }

  uint256 hT{};
  BOOST_REQUIRE(node.ActiveBlockId(T, hT));
  std::vector<uint8_t> record;
  BOOST_REQUIRE(blocks.GetRevertJournal(T, hT, record) && !record.empty());
  specie::ledger::Word reverted{}, r10{};
  BOOST_REQUIRE(pt.Engine().RevertPlaced(record, reverted) == specie::ledger::CoinStateStatus::OK);
  BOOST_REQUIRE(node.GetConfirmedStateRoot(T - 1, r10));
  BOOST_CHECK_MESSAGE(reverted == r10, "the tx-bearing block's placed record reverts the replica to R_10");

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

BOOST_AUTO_TEST_CASE(a_process_crash_after_a_tx_bearing_chain_recovers_a_consistent_placed_state) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-pt-integ-crash-node";
  fs::remove_all(ndir);

  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadMempoolSigFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS);
  specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  m.tA.inputs[0].sig = sigs[3];
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  const pid_t pid = fork();
  BOOST_REQUIRE(pid >= 0);
  if (pid == 0) {
    std::signal(SIGABRT, SIG_DFL);
    NodeContext node(*params, ndir);
    if (!node.Startup())
      _exit(10);
    if (!(node.ConnectCoinbaseBlock({{specie::testfix::COIN1_AMOUNT, owner}}) && node.Height() == 1))
      _exit(11);
    if (!(node.ConnectCoinbaseBlock({{specie::testfix::COIN2_AMOUNT, owner}}) && node.Height() == 2))
      _exit(12);
    for (int hh = 3; hh <= 10; ++hh)
      if (!node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}))
        _exit(13);
    {
      LOCK(::cs_main);
      if (node.Mempool().Accept(m.t1) != specie::mempool::AcceptResult::ACCEPTED)
        _exit(14);
      if (node.Mempool().Accept(m.tA) != specie::mempool::AcceptResult::ACCEPTED)
        _exit(15);
    }
    std::string h11;
    if (node.GenerateBlock(owner, {}, h11) != MO::Connected || node.Height() != 11)
      _exit(16);
    _exit(0);
  }
  int status = 0;
  BOOST_REQUIRE(waitpid(pid, &status, 0) == pid);
  BOOST_REQUIRE_MESSAGE(WIFEXITED(status) && WEXITSTATUS(status) == 0,
                        "child built the tx-bearing chain then crash-exited (code "
                            << (WIFEXITED(status) ? WEXITSTATUS(status) : -1) << ")");

  NodeContext node(*params, ndir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "node reopens a crash-left datadir and recovers the placed coin state");
  BOOST_REQUIRE_EQUAL(node.Height(), 11);
  specie::ledger::Word tip_root{};
  BOOST_REQUIRE(node.GetConfirmedStateRoot(11, tip_root));
  BOOST_CHECK_MESSAGE(node.EnginePersistedRoot() == tip_root,
                      "recovered coin-state root tracks header(11).stateRoot after the abrupt crash");
  fs::remove_all(ndir);
}

namespace {
specie_core::W12 RingFold(const specie::consensus::fold::RingSlot& rs) {
  specie_core::W12 cur = specie::ledger::WordFromBytes(rs.leaf_old.data());
  uint32_t idx = rs.index;
  for (const auto& sib : rs.siblings) {
    const specie_core::W12 s = specie::ledger::WordFromBytes(sib.data());
    cur = (idx & 1u) ? specie_core::h2(s, cur) : specie_core::h2(cur, s);
    idx >>= 1;
  }
  return cur;
}
}

BOOST_AUTO_TEST_CASE(ring_witness_folds_to_header_ringroot_with_real_coinbases) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-ringwit-node";
  fs::remove_all(ndir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int N = static_cast<int>(params->GetConsensus().nCoinbaseMaturity);
  const int T = N + 4;
  BOOST_REQUIRE(node.MineTo(T));

  for (int64_t H = N + 1; H <= T; ++H) {
    specie::consensus::fold::RingSlot rs;
    std::vector<specie::consensus::fold::CoinbasePreimage> matured;
    BOOST_REQUIRE(node.GetConfirmedRingWitness(H, rs, matured));

    specie::ledger::Word q_prev{};
    BOOST_REQUIRE(node.GetConfirmedRingRoot(H - 1, q_prev));
    BOOST_CHECK_MESSAGE(RingFold(rs) == specie::ledger::WordFromBytes(q_prev.data()),
                        "ring slot for H=" << H << " must fold to header(H-1).ringRoot");

    BOOST_REQUIRE_EQUAL(matured.size(), 1u);
    specie::tx::Word recomputed{};
    BOOST_REQUIRE(specie::tx::Commitment(matured[0].amount, matured[0].owner, matured[0].salt, recomputed));
    BOOST_CHECK_MESSAGE(
        specie_core::CoinbaseRing::leaf_of(std::vector<specie_core::W12>{
            specie::ledger::WordFromBytes(recomputed.data())}) == specie::ledger::WordFromBytes(rs.leaf_old.data()),
        "matured coinbase preimage (with CoinbaseSalt) must recompute (two-lane) to leaf_old at H=" << H);
  }

  fs::remove_all(ndir);
}

BOOST_AUTO_TEST_CASE(ring_witness_and_assemble_stop_on_an_unreadable_ancestor_then_retry_clean) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-ringwit-fault-node";
  fs::remove_all(ndir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int N = static_cast<int>(params->GetConsensus().nCoinbaseMaturity);
  const int H = N + 3;

  {
    NodeContext n(*params, ndir);
    BOOST_REQUIRE(n.Startup());
    BOOST_REQUIRE(n.MineTo(H));
  }

  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE_EQUAL(node.Height(), H);

  {
    specie::consensus::fold::RingSlot rs;
    std::vector<specie::consensus::fold::CoinbasePreimage> matured;
    BOOST_REQUIRE(node.GetConfirmedRingWitness(H, rs, matured));
    BOOST_REQUIRE_MESSAGE(!matured.empty(), "control: height H matures a coinbase (so the fault case is non-vacuous)");
  }

  node.SetBodyReadFailForTest(true);
  {
    specie::consensus::fold::RingSlot rs;
    std::vector<specie::consensus::fold::CoinbasePreimage> matured;
    const bool ok = node.GetConfirmedRingWitness(H, rs, matured);
    BOOST_CHECK_MESSAGE(!ok, "an unreadable ring-ancestor body makes GetConfirmedRingWitness FAIL, not succeed");
    BOOST_CHECK_MESSAGE(
        matured.empty(),
        "on failure the matured list is empty because it STOPPED — never a substituted empty-matured 'success'");
  }
  node.SetBodyReadFailForTest(false);

  CoinState trailing(ndir / "trail");
  specie::node::NodeProducerEnv env(node, trailing);

  {
    std::vector<uint8_t> bw, wb, pa;
    BOOST_REQUIRE_MESSAGE(env.Assemble(H, bw, wb, pa), "warm-up Assemble succeeds");
  }

  bool hook_fired = false;
  env.SetAssembleReadHookForTest([&](int after_read) {
    if (after_read == 2) {
      hook_fired = true;
      node.SetBodyReadFailForTest(true);
    }
  });
  {
    std::vector<uint8_t> bw, wb;
    std::vector<uint8_t> pa;
    const bool assembled = env.Assemble(H, bw, wb, pa);
    BOOST_CHECK_MESSAGE(hook_fired, "the inter-read hook fired after the effects read, before ring/matured");
    BOOST_CHECK_MESSAGE(!assembled,
                        "Assemble fails closed when the ring-ancestor read faults DURING witness gathering");
    BOOST_CHECK_MESSAGE(wb.empty(), "no partial witness bundle escapes the failed gather");
  }

  node.SetBodyReadFailForTest(false);
  env.SetAssembleReadHookForTest(nullptr);
  {
    std::vector<uint8_t> bw, wb;
    {
      std::vector<uint8_t> pa;
      BOOST_CHECK_MESSAGE(env.Assemble(H, bw, wb, pa),
                          "the SAME environment retries successfully after the disk heals");
    }
    BOOST_CHECK_MESSAGE(!wb.empty(), "the clean retry produces a bundle");
  }
  fs::remove_all(ndir);
}

BOOST_AUTO_TEST_SUITE_END()
