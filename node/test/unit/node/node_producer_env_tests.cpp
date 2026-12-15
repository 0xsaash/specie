// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// End-to-end tests of the producer state machine (DriveToTarget) over a real node context.
// The machine runs through NodeProducerEnv with a mock fold and must produce contiguous coverage
// over a real mined chain. This exercises the coverage walk, trailing-replica catch-up, witness
// assembly, and the durable-write and absorb lifecycle in commit. It also covers reorg handling,
// halt and recovery, and restart-pointer resume.

#include <node/node_producer_env.hpp>
#include <node/node_context.hpp>
#include <node/producer_pointer.hpp>
#include <consensus/fold/producer_driver.hpp>
#include <consensus/fold/stateless_fold.hpp>
#include <consensus/fold/witness_bundle.hpp>
#include <consensus/genesis_roots.h>
#include <ledger/ledger_abi.h>
#include <chainstate/chainparams.hpp>
#include <chainstate/aggregate_store.hpp>
#include <ledger/coin_state.hpp>
#include <ledger/word_codec.h>
#include <consensus/state_tree.hpp>
#include <consensus/consensus_constants.h>
#include <mempool/mempool.hpp>
#include <node/producer_body.hpp>
#include <tx/transaction.hpp>
#include <kernel/cs_main.h>
#include <sync.h>

#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <vector>

using specie::node::NodeContext;
using specie::node::NodeProducerEnv;
using specie::ledger::CoinState;
using namespace specie::consensus::fold;

namespace {
struct MockFold : IStatelessFold {
  int calls = 0;
  int32_t Fold(std::span<const uint8_t>,
               std::span<const uint8_t>,
               std::span<const uint8_t>,
               std::vector<uint8_t>& out_agg) override {
    ++calls;
    out_agg = {0xAA, static_cast<uint8_t>(calls)};
    return kFoldSuccess;
  }
};
}

BOOST_AUTO_TEST_SUITE(node_producer_env)

BOOST_AUTO_TEST_CASE(drives_contiguous_coverage_over_a_real_chain) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-npe-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE_MESSAGE(node.AggStore() != nullptr, "the aggregate store must exist for the env");
  const int T = 10;
  BOOST_REQUIRE(node.MineTo(T));

  CoinState trailing(tdir);
  NodeProducerEnv env(node, trailing);
  MockFold fold;
  DriveTrace trace;

  const DriveResult res = DriveToTarget(env, fold, trace);
  BOOST_CHECK(res == DriveResult::ReachedTarget);
  BOOST_CHECK_EQUAL(env.Cov(), static_cast<int64_t>(T));

  for (int64_t h = 1; h <= T; ++h) {
    uint256 id;
    BOOST_REQUIRE(node.ActiveBlockId(h, id));
    BOOST_CHECK_MESSAGE(node.AggStore()->Has(id), "aggregate stored for height " << h);
  }
  BOOST_CHECK_EQUAL(env.Trailing().Height(), static_cast<int64_t>(T));
  BOOST_CHECK((trace.folded == std::vector<int64_t>{1, 2, 3, 4, 5, 6, 7, 8, 9, 10}));

  DriveTrace trace2;
  BOOST_CHECK(DriveToTarget(env, fold, trace2) == DriveResult::ReachedTarget);
  BOOST_CHECK(trace2.folded.empty());

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

namespace {
specie_core::W12 FoldState(const StateWitness& s) {
  specie_core::W12 cur = specie::ledger::WordFromBytes(s.leaf.data());
  for (size_t l = 0; l < s.siblings.size(); ++l) {
    const specie_core::W12 sib = specie::ledger::WordFromBytes(s.siblings[l].data());
    cur = ((s.index >> l) & 1u) ? specie_core::h2(sib, cur) : specie_core::h2(cur, sib);
  }
  return cur;
}
}

BOOST_AUTO_TEST_CASE(assembled_bundle_decodes_and_s_path_folds_to_prior_root) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-bundle-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-npe-bundle-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int N = static_cast<int>(params->GetConsensus().nCoinbaseMaturity);
  int ring_depth = 0;
  for (int s = N; s > 1; s >>= 1)
    ++ring_depth;
  BOOST_REQUIRE(node.MineTo(N + 4));

  CoinState trailing(tdir);
  NodeProducerEnv env(node, trailing);

  const int64_t H = N + 2;
  std::vector<uint8_t> block_wire, bundle, prev_agg;
  BOOST_REQUIRE(env.Assemble(H, block_wire, bundle, prev_agg));

  BOOST_CHECK_GT(block_wire.size(), 292u);

  WitnessBundle b;
  BOOST_REQUIRE(DecodeWitnessBundle(bundle, static_cast<uint8_t>(ring_depth), b) == BundleDecodeStatus::Ok);
  BOOST_REQUIRE_MESSAGE(!b.state.empty(), "block H past maturity carries a matured-coinbase insert");
  specie::ledger::Word parent_root{};
  BOOST_REQUIRE(node.GetConfirmedStateRoot(H - 1, parent_root));
  const specie_core::W12 r_prev = specie::ledger::WordFromBytes(parent_root.data());
  for (const auto& s : b.state)
    BOOST_CHECK_MESSAGE(FoldState(s) == r_prev, "assembled S-path must fold to header(H-1).stateRoot");

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

namespace {
// Reads the signed registration and lock from node/test/fixtures/bridge_reorg_txs.bin. They spend the
// height-1 and height-2 coinbases paid to the registration's input owner.
bool LoadBridgeRegAndLock(specie::tx::SpecieTransaction& reg, specie::tx::SpecieTransaction& lock) {
  std::ifstream f("node/test/fixtures/bridge_reorg_txs.bin", std::ios::binary);
  if (!f.good())
    return false;
  const std::vector<uint8_t> buf((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
  auto get32 = [&](size_t o) {
    return uint32_t(buf[o]) | uint32_t(buf[o + 1]) << 8 | uint32_t(buf[o + 2]) << 16 | uint32_t(buf[o + 3]) << 24;
  };
  if (buf.size() < 4 || get32(0) != 4)
    return false;
  size_t o = 4;
  std::vector<std::vector<uint8_t>> parts;
  for (int k = 0; k < 2; ++k) {
    if (o + 4 > buf.size())
      return false;
    const uint32_t len = get32(o);
    o += 4;
    if (o + len > buf.size())
      return false;
    parts.emplace_back(buf.begin() + static_cast<std::ptrdiff_t>(o),
                       buf.begin() + static_cast<std::ptrdiff_t>(o + len));
    o += len;
  }
  return specie::tx::Deserialize(parts[0], reg) && specie::tx::Deserialize(parts[1], lock);
}
}

// The S-stream of a lock block, as Assemble lays it out: n_cb coinbase slots, the matured inserts, the
// lock's input delete and output insert, then the lock's non-S placeholder after the tx's own effects
// (its index counted from the matured inserts), then padding to 8 * class - 1. The placeholder and the
// padding open the same next-unused slot; the real effects do not.
BOOST_AUTO_TEST_CASE(lock_block_bundle_places_the_non_s_slot_after_matured_and_the_lock_effects) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-lock-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-npe-lock-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);

  specie::tx::SpecieTransaction reg, lock;
  BOOST_REQUIRE_MESSAGE(LoadBridgeRegAndLock(reg, lock), "load node/test/fixtures/bridge_reorg_txs.bin");
  BOOST_REQUIRE(lock.version == specie::consensus::TX_VERSION_BRIDGE_LOCK);
  BOOST_REQUIRE_EQUAL(lock.inputs.size(), 1u);
  BOOST_REQUIRE_EQUAL(lock.outputs.size(), 1u);
  const specie::tx::Word owner = reg.inputs.at(0).owner;

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int N = static_cast<int>(params->GetConsensus().nCoinbaseMaturity);
  int ring_depth = 0;
  for (int s = N; s > 1; s >>= 1)
    ++ring_depth;
  for (int h = 1; h <= 10; ++h)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(static_cast<uint64_t>(h)), owner}}));
  std::string hash_hex;
  {
    LOCK(::cs_main);
    BOOST_REQUIRE(node.Mempool().Accept(reg) == specie::mempool::AcceptResult::ACCEPTED);
  }
  BOOST_REQUIRE(node.GenerateBlock(owner, {}, hash_hex) == NodeContext::MintOutcome::Connected);
  {
    LOCK(::cs_main);
    BOOST_REQUIRE(node.Mempool().Accept(lock) == specie::mempool::AcceptResult::ACCEPTED);
  }
  BOOST_REQUIRE(node.GenerateBlock(owner, {}, hash_hex) == NodeContext::MintOutcome::Connected);
  const int64_t H = static_cast<int64_t>(node.Height());
  BOOST_REQUIRE_EQUAL(H, 12);

  CoinState trailing(tdir);
  NodeProducerEnv env(node, trailing);
  std::vector<uint8_t> block_wire, bundle, prev_agg;
  BOOST_REQUIRE(env.Assemble(H, block_wire, bundle, prev_agg));

  specie::tx::BlockBody bb;
  const size_t HB = static_cast<size_t>(specie::consensus::HEADER_BYTES);
  BOOST_REQUIRE_GT(block_wire.size(), HB);
  BOOST_REQUIRE(specie::node::DeserializeProducerBody(std::span<const uint8_t>(block_wire).subspan(HB), bb));
  BOOST_REQUIRE_EQUAL(bb.txs.size(), 1u);
  BOOST_REQUIRE(bb.txs[0].version == specie::consensus::TX_VERSION_BRIDGE_LOCK);
  BOOST_REQUIRE(bb.releases.empty());

  WitnessBundle b;
  BOOST_REQUIRE(DecodeWitnessBundle(bundle, static_cast<uint8_t>(ring_depth), b) == BundleDecodeStatus::Ok);
  const size_t n_cb = bb.coinbase.size();
  const size_t n_m = b.matured.size();
  BOOST_REQUIRE_MESSAGE(n_m >= 1, "block 12 matures a coinbase, so the placeholder index depends on n_matured");
  BOOST_REQUIRE_EQUAL(b.state.size(), 8u * 128u - 1u);

  const uint64_t pad = b.state.back().index;
  const specie::ledger::Word empty_leaf = b.state.back().leaf;
  for (size_t j = 0; j < n_m; ++j) {
    BOOST_CHECK_MESSAGE(b.state[n_cb + j].leaf == empty_leaf && b.state[n_cb + j].index != pad,
                        "matured insert " << j << " opens its own empty slot");
  }
  const size_t d = n_cb + n_m;
  BOOST_CHECK_MESSAGE(b.state[d].leaf != empty_leaf && b.state[d].index != pad,
                      "the lock's input delete (a live leaf) follows the matured inserts");
  BOOST_CHECK_MESSAGE(b.state[d + 1].leaf == empty_leaf && b.state[d + 1].index != pad,
                      "the lock's output insert follows its delete, before the placeholder");
  BOOST_CHECK_MESSAGE(b.state[d + 2].leaf == empty_leaf && b.state[d + 2].index == pad,
                      "the non-S placeholder sits right after the lock's own effects");
  for (size_t k = d + 2; k < b.state.size(); ++k)
    BOOST_CHECK_EQUAL(b.state[k].index, pad);

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

BOOST_AUTO_TEST_CASE(base_step_bundle_at_h1_is_empty_s_and_pins_genesis) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-base-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-npe-base-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int N = static_cast<int>(params->GetConsensus().nCoinbaseMaturity);
  int ring_depth = 0;
  for (int s = N; s > 1; s >>= 1)
    ++ring_depth;
  BOOST_REQUIRE(node.MineTo(4));

  CoinState trailing(tdir);
  NodeProducerEnv env(node, trailing);

  uint256 genesis_id{};
  BOOST_REQUIRE(node.ActiveBlockId(0, genesis_id));
  BOOST_REQUIRE(node.AggStore() && node.AggStore()->Write(genesis_id, std::vector<uint8_t>{0x6E, 0x65, 0x6D}));

  std::vector<uint8_t> block_wire, bundle, prev_agg;
  BOOST_REQUIRE(env.Assemble(1, block_wire, bundle, prev_agg));
  BOOST_CHECK_MESSAGE(
      prev_agg.empty(),
      "the base step (H==1) MUST return an EMPTY prev_agg even with a genesis-keyed aggregate present — it folds "
      "onto the daemon's internal genesis base (kept empty by the H>1 gate, not a null-parent-hash test)");

  BOOST_REQUIRE_EQUAL(env.Trailing().Height(), 0);
  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  const specie::ledger::Word trailing_root = env.Trailing().Root();
  BOOST_CHECK_MESSAGE(std::equal(rgen.begin(), rgen.end(), trailing_root.data()),
                      "the trailing's genesis root MUST equal the pinned R_GENESIS (the bundle's R_0)");
  specie::ledger::Word h0_root{};
  BOOST_REQUIRE(node.GetConfirmedStateRoot(0, h0_root));
  BOOST_CHECK(std::equal(rgen.begin(), rgen.end(), h0_root.data()));

  WitnessBundle b;
  BOOST_REQUIRE(DecodeWitnessBundle(bundle, static_cast<uint8_t>(ring_depth), b) == BundleDecodeStatus::Ok);
  BOOST_CHECK_MESSAGE(b.matured.empty(), "no coinbase matures at block 1 (maturity 8) — matured list empty");
  const uint64_t cls = specie_block_capacity_class(1, 0, 0, 0, 0, 0, 0);
  BOOST_REQUIRE_GT(cls, 0u);
  BOOST_CHECK_EQUAL(b.state.size(), 8u * cls - 1u);
  BOOST_REQUIRE(!b.state.empty());
  for (const auto& s : b.state) {
    BOOST_CHECK_EQUAL(s.index, b.state.front().index);
    BOOST_CHECK(s.leaf == b.state.front().leaf);
    BOOST_CHECK(s.siblings == b.state.front().siblings);
  }

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

BOOST_AUTO_TEST_CASE(cov_is_contiguous_prefix_and_memo_advances) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-cov-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-npe-cov-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE(node.MineTo(6));

  CoinState trailing(tdir);
  NodeProducerEnv env(node, trailing);

  auto* store = node.AggStore();
  const auto cover = [&](int64_t h) {
    uint256 id;
    BOOST_REQUIRE(node.ActiveBlockId(h, id));
    const std::vector<uint8_t> agg = {0xAA, static_cast<uint8_t>(h)};
    BOOST_REQUIRE(store->Write(id, agg));
  };

  cover(1);
  cover(2);
  cover(3);
  cover(5);
  BOOST_CHECK_EQUAL(env.Cov(), 3);
  BOOST_CHECK_EQUAL(env.Cov(), 3);

  cover(4);
  BOOST_CHECK_EQUAL(env.Cov(), 5);

  BOOST_REQUIRE(node.MineTo(7));
  BOOST_CHECK_EQUAL(env.Cov(), 5);

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

BOOST_AUTO_TEST_CASE(commit_bumps_store_epoch_not_gap_epoch_and_coverage_is_visible) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-gate4-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-npe-gate4-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int T = 8;
  BOOST_REQUIRE(node.MineTo(T));

  CoinState trailing(tdir);
  NodeProducerEnv env(node, trailing);
  MockFold fold;
  DriveTrace trace;

  const uint64_t store0 = node.AggStoreEpoch();
  const uint64_t gap0 = node.AggGapEpoch();

  BOOST_REQUIRE(DriveToTarget(env, fold, trace) == DriveResult::ReachedTarget);
  BOOST_CHECK_EQUAL(env.Cov(), static_cast<int64_t>(T));

  BOOST_CHECK_GT(node.AggStoreEpoch(), store0);
  BOOST_CHECK_EQUAL(node.AggGapEpoch(), gap0);
  BOOST_CHECK_EQUAL(node.CoverageHeight(), static_cast<int64_t>(T));

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

BOOST_AUTO_TEST_CASE(commit_keys_by_folded_block_not_current_tip_at_H) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-i7key-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-npe-i7key-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int T = 8;
  BOOST_REQUIRE(node.MineTo(T));

  CoinState trailing(tdir);
  NodeProducerEnv env(node, trailing);

  std::vector<uint8_t> block_wire, bundle, prev_agg;
  BOOST_REQUIRE(env.Assemble(T, block_wire, bundle, prev_agg));

  uint256 id_T{}, id_Tm2{};
  BOOST_REQUIRE(node.ActiveBlockId(T, id_T));
  BOOST_REQUIRE(node.ActiveBlockId(T - 2, id_Tm2));
  BOOST_REQUIRE(id_T != id_Tm2);

  const std::vector<uint8_t> agg(64, 0xAB);
  BOOST_REQUIRE(env.Commit(T - 2, block_wire, agg));

  BOOST_CHECK_MESSAGE(node.AggStore()->Has(id_T),
                      "the aggregate is keyed by the FOLDED block (block_wire's header), not ActiveBlockId(H)");
  BOOST_CHECK_MESSAGE(!node.AggStore()->Has(id_Tm2),
                      "it is NOT filed under active[H] — the old bug that poisoned a sibling block's coverage");

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

BOOST_AUTO_TEST_CASE(commit_of_a_vanished_height_stores_offchain_without_announcing_coverage) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-orphan-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-npe-orphan-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int T = 8;
  BOOST_REQUIRE(node.MineTo(T));

  CoinState trailing(tdir);
  NodeProducerEnv env(node, trailing);

  std::vector<uint8_t> block_wire, bundle, prev_agg;
  BOOST_REQUIRE(env.Assemble(T, block_wire, bundle, prev_agg));
  uint256 id_T{};
  BOOST_REQUIRE(node.ActiveBlockId(T, id_T));

  const int cursor_before = node.ProducerCursorHeightForTest();
  const int64_t H_gone = T + 5;
  uint256 dummy{};
  BOOST_REQUIRE_MESSAGE(!node.ActiveBlockId(H_gone, dummy), "H_gone must be off the (shortened) active chain");

  const std::vector<uint8_t> agg(64, 0xCD);
  BOOST_CHECK_MESSAGE(
      env.Commit(H_gone, block_wire, agg),
      "a commit at a vanished height is a completed off-chain result (SUCCESS), not a retryable fault — so the "
      "driver replans rather than spinning the commit-retry into a spurious SystemError");

  BOOST_CHECK_MESSAGE(
      node.AggStore() && node.AggStore()->Has(id_T),
      "the aggregate is durably stored under the folded block's OWN id, even though its height no longer exists");
  BOOST_CHECK_MESSAGE(
      node.ProducerCursorHeightForTest() == cursor_before,
      "an orphaned/vanished-height commit must NOT advance the live producer cursor — no false active coverage");
  BOOST_CHECK(node.ProducerCursorHeightForTest() != static_cast<int>(H_gone));

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

BOOST_AUTO_TEST_CASE(a_reorg_in_the_post_check_window_escapes_without_retry_or_false_coverage) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-postwin-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-npe-postwin-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int T = 8;
  BOOST_REQUIRE(node.MineTo(T));

  CoinState trailing(tdir);
  NodeProducerEnv env(node, trailing);

  std::vector<uint8_t> block_wire, bundle, prev_agg;
  BOOST_REQUIRE(env.Assemble(T, block_wire, bundle, prev_agg));
  uint256 id_T{};
  BOOST_REQUIRE(node.ActiveBlockId(T, id_T));
  const int cursor_before = node.ProducerCursorHeightForTest();

  env.SetCommitPostCheckHookForTest([&] {
    BOOST_REQUIRE(node.InvalidateBlock(id_T));
    uint256 gone{};
    BOOST_REQUIRE_MESSAGE(!node.ActiveBlockId(T, gone), "the hook's reorg must drop H below the active tip");
  });

  const std::vector<uint8_t> agg(64, 0xEF);
  BOOST_CHECK_MESSAGE(
      env.Commit(T, block_wire, agg),
      "a reorg that orphans H during the off-lock CatchUpTo is reorg obsolescence, not a trailing fault: Commit "
      "must RE-CHECK and report SUCCESS so the driver replans — never return false and spin the commit-retry");

  BOOST_CHECK_MESSAGE(node.AggStore() && node.AggStore()->Has(id_T),
                      "the aggregate stays durably filed under the folded block's OWN id, reorg or not");
  BOOST_CHECK_MESSAGE(
      node.ProducerCursorHeightForTest() == cursor_before,
      "a block orphaned in the post-check window must NOT advance the live producer cursor — no false coverage");

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

BOOST_AUTO_TEST_CASE(coverage_is_published_only_for_the_block_that_was_actually_folded) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-idgate-node";
  fs::remove_all(ndir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int T = 6;
  BOOST_REQUIRE(node.MineTo(T));

  uint256 id_T{};
  BOOST_REQUIRE(node.ActiveBlockId(T, id_T));
  const int cursor_before = node.ProducerCursorHeightForTest();

  uint256 foreign = id_T;
  foreign.data()[0] ^= 0xFF;
  BOOST_CHECK_MESSAGE(!node.NoteProducerCoveredIfActive(T, foreign),
                      "an id that is not the active block at H must not publish coverage (the orphaned-sibling case)");
  BOOST_CHECK_EQUAL(node.ProducerCursorHeightForTest(), cursor_before);

  BOOST_CHECK_MESSAGE(node.NoteProducerCoveredIfActive(T, id_T),
                      "the block that is still active at H publishes coverage");
  BOOST_CHECK_EQUAL(node.ProducerCursorHeightForTest(), T);

  fs::remove_all(ndir);
}

BOOST_AUTO_TEST_CASE(reconcile_grants_one_reassemble_per_block_then_stalls) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-reconcile-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-npe-reconcile-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int T = 6;
  BOOST_REQUIRE(node.MineTo(T));

  CoinState trailing(tdir);
  NodeProducerEnv env(node, trailing);

  BOOST_CHECK_MESSAGE(env.Reconcile(T), "first BundleDecode at a block -> one re-assemble, not an immediate halt");
  BOOST_CHECK_MESSAGE(!env.Reconcile(T), "same block still there -> genuine codec skew -> Stall (fail-closed)");
  BOOST_CHECK_MESSAGE(env.Reconcile(T - 1), "a different block gets its own one-shot re-assemble");
  BOOST_CHECK_MESSAGE(!env.Reconcile(T - 1), "then stalls on the repeat");

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

namespace {
struct HaltingFold : IStatelessFold {
  int calls = 0;
  int halt_on = 0;
  int32_t Fold(std::span<const uint8_t>,
               std::span<const uint8_t>,
               std::span<const uint8_t>,
               std::vector<uint8_t>& out_agg) override {
    ++calls;
    out_agg = {0xAA, static_cast<uint8_t>(calls)};
    return calls == halt_on ? kFoldHaltSRootMismatch : kFoldSuccess;
  }
};
}

BOOST_AUTO_TEST_CASE(producer_halt_withholds_but_never_condemns_then_adopt_recovers) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-i6-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-npe-i6-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int T = 6;
  BOOST_REQUIRE(node.MineTo(T));
  const int tip_before = node.Height();
  uint256 id3_before;
  BOOST_REQUIRE(node.ActiveBlockId(3, id3_before));

  CoinState trailing(tdir);
  NodeProducerEnv env(node, trailing);
  HaltingFold fold;
  fold.halt_on = 3;
  DriveTrace t;
  BOOST_CHECK(DriveToTarget(env, fold, t) == DriveResult::Halted);
  BOOST_CHECK_EQUAL(env.Cov(), 2);
  uint256 id3;
  BOOST_REQUIRE(node.ActiveBlockId(3, id3));
  BOOST_CHECK(!node.AggStore()->Has(id3));

  BOOST_CHECK_EQUAL(node.Height(), tip_before);
  BOOST_CHECK(id3 == id3_before);

  BOOST_REQUIRE(node.AggStore()->Write(id3, std::vector<uint8_t>{0xAD, 0x03}));
  BOOST_CHECK_EQUAL(env.Cov(), 3);

  DriveTrace t2;
  BOOST_CHECK(DriveToTarget(env, fold, t2) == DriveResult::ReachedTarget);
  BOOST_CHECK(std::find(t2.folded.begin(), t2.folded.end(), int64_t{3}) == t2.folded.end());
  BOOST_CHECK_EQUAL(env.Cov(), static_cast<int64_t>(T));
  BOOST_CHECK_EQUAL(node.Height(), tip_before);

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

BOOST_AUTO_TEST_CASE(producer_reorg_signal_deepest_wins_and_drains_once) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-b2-node";
  fs::remove_all(ndir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);

  BOOST_CHECK(node.TakePendingProducerReorg() == NodeContext::kNoProducerReorg);

  node.SignalProducerReorg(8);
  node.SignalProducerReorg(5);
  node.SignalProducerReorg(9);
  BOOST_CHECK_EQUAL(node.TakePendingProducerReorg(), 5);

  BOOST_CHECK(node.TakePendingProducerReorg() == NodeContext::kNoProducerReorg);

  node.SignalProducerReorg(3);
  BOOST_CHECK_EQUAL(node.TakePendingProducerReorg(), 3);

  fs::remove_all(ndir);
}

BOOST_AUTO_TEST_CASE(restart_pointer_resumes_without_replay) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-a2-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-npe-a2-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int T = 6;
  BOOST_REQUIRE(node.MineTo(T));

  {
    specie::ledger::CoinState trailing(tdir);
    NodeProducerEnv env(node, trailing, 0, uint256(), [tdir](int64_t h, const uint256& hash) {
      specie::node::WriteProducerPointer(tdir, h, hash);
    });
    MockFold fold;
    DriveTrace t;
    BOOST_REQUIRE(DriveToTarget(env, fold, t) == DriveResult::ReachedTarget);
    BOOST_CHECK_EQUAL(env.Trailing().Height(), static_cast<int64_t>(T));
  }

  int64_t ph = 0;
  uint256 phash;
  BOOST_REQUIRE(specie::node::ReadProducerPointer(tdir, ph, phash));
  BOOST_CHECK_EQUAL(ph, static_cast<int64_t>(T));

  {
    specie::ledger::CoinState trailing2(tdir);
    NodeProducerEnv env2(node, trailing2, ph, phash, nullptr);
    BOOST_CHECK_EQUAL(env2.Trailing().Height(), static_cast<int64_t>(T));
    MockFold fold2;
    DriveTrace t2;
    BOOST_REQUIRE(DriveToTarget(env2, fold2, t2) == DriveResult::ReachedTarget);
    BOOST_CHECK(t2.folded.empty());
  }

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

BOOST_AUTO_TEST_CASE(restart_pointer_probe_rebuilds_on_mismatch) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-a2probe-node";
  fs::remove_all(ndir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE(node.MineTo(10));

  const fs::path pdir = ndir / "producerstate";
  fs::create_directories(pdir);
  uint256 bogus;
  bogus.begin()[0] = 0xAB;
  specie::node::WriteProducerPointer(pdir, 9, bogus);

  node.BuildProducerEnv();

  BOOST_CHECK_EQUAL(node.ProducerTrailingHeightForTest(), 0);
  int64_t ph = -1;
  uint256 ph_hash;
  BOOST_CHECK(!specie::node::ReadProducerPointer(pdir, ph, ph_hash));

  fs::remove_all(ndir);
}

BOOST_AUTO_TEST_CASE(missing_restart_pointer_with_non_genesis_engine_rebuilds) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-lostptr-node";
  fs::remove_all(ndir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int T = 10;
  BOOST_REQUIRE(node.MineTo(T));

  const fs::path pdir = ndir / "producerstate";
  {
    specie::ledger::CoinState trailing(pdir);
    NodeProducerEnv env(node, trailing, 0, uint256(), [pdir](int64_t h, const uint256& hash) {
      specie::node::WriteProducerPointer(pdir, h, hash);
    });
    MockFold fold;
    DriveTrace t;
    BOOST_REQUIRE(DriveToTarget(env, fold, t) == DriveResult::ReachedTarget);
    BOOST_REQUIRE_EQUAL(env.Trailing().Height(), static_cast<int64_t>(T));
  }
  {
    int64_t ph = 0;
    uint256 ph_hash;
    BOOST_REQUIRE(specie::node::ReadProducerPointer(pdir, ph, ph_hash) && ph == static_cast<int64_t>(T));
  }
  fs::remove(specie::node::ProducerPointerPath(pdir));

  node.BuildProducerEnv();
  specie::ledger::Word genesis_root{};
  BOOST_REQUIRE(node.GetConfirmedStateRoot(0, genesis_root));
  BOOST_CHECK_MESSAGE(
      node.ProducerTrailingRootForTest() == genesis_root,
      "a lost pointer with a non-genesis engine must rebuild from genesis (engine wiped), not seed a 0 cursor "
      "onto the existing T-state");

  fs::remove_all(ndir);
}

BOOST_AUTO_TEST_CASE(regression_adopt_relayed_prefix_then_produce_no_wedge) {
  namespace fs = std::filesystem;
  const fs::path ndir = fs::temp_directory_path() / "specie-npe-b2reg-node";
  const fs::path tdir = fs::temp_directory_path() / "specie-npe-b2reg-trail";
  fs::remove_all(ndir);
  fs::remove_all(tdir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  NodeContext node(*params, ndir);
  BOOST_REQUIRE(node.Startup());
  const int T = 12;
  BOOST_REQUIRE(node.MineTo(T));

  CoinState trailing(tdir);
  NodeProducerEnv env(node, trailing);

  const int j = 9;
  for (int64_t h = 1; h <= j; ++h) {
    uint256 id;
    BOOST_REQUIRE(node.ActiveBlockId(h, id));
    BOOST_REQUIRE(node.AggStore()->Write(id, std::vector<uint8_t>{0xAD, static_cast<uint8_t>(h)}));
  }
  BOOST_CHECK_EQUAL(env.Cov(), static_cast<int64_t>(j));

  MockFold fold;
  DriveTrace t;
  BOOST_CHECK(DriveToTarget(env, fold, t) == DriveResult::ReachedTarget);
  BOOST_CHECK_EQUAL(env.Cov(), static_cast<int64_t>(T));
  BOOST_CHECK((t.folded == std::vector<int64_t>{10, 11, 12}));
  BOOST_CHECK_EQUAL(fold.calls, T - j);
  BOOST_CHECK_EQUAL(env.Trailing().Height(), static_cast<int64_t>(T));

  fs::remove_all(ndir);
  fs::remove_all(tdir);
}

BOOST_AUTO_TEST_SUITE_END()
