// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for FrontierState, the follower behind light-client membership proofs.
// FrontierState trails the chain tip by AGG_LAG blocks so proofs are served against the root
// that an aggregate proof already covers. The suite runs without a daemon: a fake chain backed by
// a durable reference CoinState is the oracle for the main engine at the tip, and FrontierState
// drives a separate CoinState. Each case asserts trailing.Root() == oracle.RootAt(tip - lag), a
// differential check between two independent engines fed identical effects.
// Cases cover advance, staying at genesis below the lag, shallow and deep reorgs, root mismatch
// (including under a follower that did not move), the restart reconcile probe window, reorgs
// beyond the retained window, stalls, and a reorg fuzz.
#include <node/frontier_state.hpp>
#include <ledger/coin_state.hpp>
#include "util/placed_record.hpp"

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <map>
#include <random>
#include <span>
#include <utility>
#include <vector>

using specie::ledger::CoinState;
using specie::ledger::CoinStateStatus;
using specie::ledger::MembershipProof;
using specie::ledger::Word;
using specie::node::FrontierState;
using specie::node::IConfirmedChain;
using specie::node::IDurableBlockSource;

namespace {

namespace sfs = std::filesystem;

constexpr int64_t LAG = 6;

struct DurEng {
  sfs::path dir;
  CoinState cs;
  explicit DurEng(const char* tag) : dir(sfs::temp_directory_path() / tag), cs((sfs::remove_all(dir), dir)) {}
  ~DurEng() {
    std::error_code ec;
    sfs::remove_all(dir, ec);
  }
};

Word Commitment(uint32_t n) {
  Word c{};
  c[0] = static_cast<uint8_t>(n);
  c[1] = static_cast<uint8_t>(n >> 8);
  c[2] = static_cast<uint8_t>(n >> 16);
  c[3] = static_cast<uint8_t>(n >> 24);
  return c;
}

std::vector<uint8_t> InsertEffects(const Word& c) {
  std::vector<uint8_t> e;
  const uint32_t n = 1;
  e.push_back(n & 0xFF);
  e.push_back((n >> 8) & 0xFF);
  e.push_back((n >> 16) & 0xFF);
  e.push_back((n >> 24) & 0xFF);
  e.push_back(0);
  e.insert(e.end(), c.begin(), c.end());
  return e;
}
std::vector<uint8_t> SpendThenInsert(const Word& spend_c, const Word& insert_c) {
  std::vector<uint8_t> e = {2, 0, 0, 0};
  e.push_back(1);
  e.insert(e.end(), spend_c.begin(), spend_c.end());
  e.push_back(0);
  e.insert(e.end(), insert_c.begin(), insert_c.end());
  return e;
}

uint256 MakeHash(uint32_t id) {
  uint256 h;
  std::memcpy(h.data(), &id, sizeof(id));
  return h;
}

struct FakeChain : IConfirmedChain, IDurableBlockSource {
  DurEng ref_{"fs_oracle"};
  CoinState& ref = ref_.cs;
  std::map<int64_t, std::vector<uint8_t>> effects;
  std::map<int64_t, Word> roots;
  int64_t tip = 0;
  int64_t corrupt_height = -1;

  struct BlockRec {
    int64_t height;
    std::vector<uint8_t> journal;
    uint256 parent;
  };
  std::map<uint256, BlockRec> durable;
  std::map<uint256, specie::ledger::PlacedBlock> placed_by_hash;
  std::map<int64_t, uint256> active_hash;
  std::map<int64_t, std::vector<uint8_t>> hjournal;
  uint32_t next_hash_id = 1;
  int64_t retain_window = -1;

  FakeChain() { roots[0] = ref.Root(); }

  void Record(int64_t h,
              const std::vector<uint8_t>& e,
              const Word& r,
              std::vector<uint8_t> j,
              const specie::ledger::PlacedBlock& placed) {
    effects[h] = e;
    roots[h] = r;
    tip = h;
    const uint256 hash = MakeHash(next_hash_id++);
    uint256 parent{};
    auto pit = active_hash.find(h - 1);
    if (pit != active_hash.end())
      parent = pit->second;
    hjournal[h] = j;
    durable[hash] = BlockRec{h, std::move(j), parent};
    placed_by_hash[hash] = placed;
    active_hash[h] = hash;
    Prune();
  }
  void Prune() {
    if (retain_window < 0)
      return;
    const int64_t floor = tip - retain_window;
    for (auto it = durable.begin(); it != durable.end();)
      it = (it->second.height <= floor) ? durable.erase(it) : std::next(it);
  }

  void Extend(uint32_t c) {
    auto e = InsertEffects(Commitment(c));
    Word r{};
    std::vector<uint8_t> rec;
    specie::ledger::PlacedBlock pb;
    BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(ref, e, r, rec, pb));
    BOOST_REQUIRE(ref.Checkpoint() == CoinStateStatus::OK);
    Record(tip + 1, e, r, std::move(rec), pb);
  }

  void ExtendCheckpointed(const std::vector<uint8_t>& e) {
    Word r{};
    std::vector<uint8_t> rec;
    specie::ledger::PlacedBlock pb;
    BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(ref, e, r, rec, pb));
    BOOST_REQUIRE(ref.Checkpoint() == CoinStateStatus::OK);
    Record(tip + 1, e, r, std::move(rec), pb);
  }

  void ExtendPlacedAt(uint32_t c, uint64_t slot) {
    specie::ledger::PlacedBlock pb;
    pb.txs.push_back({{}, {{Commitment(c), slot}}});
    Word r{};
    std::vector<uint8_t> rec;
    BOOST_REQUIRE(ref.ApplyPlaced(pb, r, rec) == CoinStateStatus::OK);
    BOOST_REQUIRE(ref.Checkpoint() == CoinStateStatus::OK);
    Record(tip + 1, {}, r, std::move(rec), pb);
  }

  void RewindTo(int64_t lca) {
    while (tip > lca) {
      Word r{};
      BOOST_REQUIRE(ref.RevertPlaced(hjournal.at(tip), r) == CoinStateStatus::OK);
      BOOST_REQUIRE(ref.Checkpoint() == CoinStateStatus::OK);
      effects.erase(tip);
      roots.erase(tip);
      active_hash.erase(tip);
      hjournal.erase(tip);
      --tip;
    }
  }

  int64_t TipHeight() const override { return tip; }
  bool GetStateRoot(int64_t h, Word& out) const override {
    auto it = roots.find(h);
    if (it == roots.end())
      return false;
    out = it->second;
    if (h == corrupt_height)
      out[0] ^= 0xFF;
    return true;
  }
  bool GetBlockHash(int64_t h, uint256& out) const override {
    auto it = active_hash.find(h);
    if (it == active_hash.end())
      return false;
    out = it->second;
    return true;
  }
  bool GetParentHash(const uint256& hash, uint256& out) const override {
    auto it = durable.find(hash);
    if (it == durable.end())
      return false;
    out = it->second.parent;
    return true;
  }
  bool GetRevertJournal(int64_t h, const uint256& hash, std::vector<uint8_t>& out) const override {
    auto it = durable.find(hash);
    if (it == durable.end() || it->second.height != h)
      return false;
    out = it->second.journal;
    return true;
  }
  bool PlacedBlockByHash(const uint256& hash, specie::ledger::PlacedBlock& out) const override {
    auto it = placed_by_hash.find(hash);
    if (it == placed_by_hash.end())
      return false;
    out = it->second;
    return true;
  }
};

struct FakeEngine final : specie::ledger::ICoinState {
  enum class Mode { Present, Absent, Corrupt } mode = Mode::Absent;
  CoinStateStatus Checkpoint() override { return CoinStateStatus::OK; }
  Word PersistedRoot() const override { return Word{}; }
  bool Contains(const uint8_t*) const override { return mode == Mode::Present; }
  bool Prove(const uint8_t*, specie::ledger::MembershipProof& out) const override {
    switch (mode) {
    case Mode::Present:
      out.present = true;
      return true;
    case Mode::Absent:
      out.present = false;
      return false;
    case Mode::Corrupt:
      out.present = false;
      out.corrupt = true;
      return false;
    }
    return false;
  }
  Word Root() const override { return Word{}; }
  bool Reopen() override { return true; }
};

struct FaultingTrailing final : specie::ledger::ICoinState {
  CoinState& inner;
  bool fail_checkpoint = false;
  explicit FaultingTrailing(CoinState& c) : inner(c) {}
  CoinStateStatus ApplyPlaced(const specie::ledger::PlacedBlock& b, Word& r, std::vector<uint8_t>& rec) override {
    return inner.ApplyPlaced(b, r, rec);
  }
  CoinStateStatus RevertPlaced(std::span<const uint8_t> rec, Word& r) override { return inner.RevertPlaced(rec, r); }
  CoinStateStatus ApplyPlacedRecordForward(std::span<const uint8_t> rec, Word& r) override {
    return inner.ApplyPlacedRecordForward(rec, r);
  }
  CoinStateStatus Checkpoint() override { return fail_checkpoint ? CoinStateStatus::IO_ERROR : inner.Checkpoint(); }
  Word PersistedRoot() const override { return inner.PersistedRoot(); }
  bool Contains(const uint8_t* c) const override { return inner.Contains(c); }
  bool Prove(const uint8_t* c, specie::ledger::MembershipProof& o) const override { return inner.Prove(c, o); }
  bool ProveIndex(uint64_t i, specie::ledger::MembershipProof& o) const override { return inner.ProveIndex(i, o); }
  bool PeekCreates(size_t n, std::vector<uint64_t>& o) const override { return inner.PeekCreates(n, o); }
  Word Root() const override { return inner.Root(); }
  bool Reopen() override { return inner.Reopen(); }
  Consistency CheckConsistency(bool deep) override { return inner.CheckConsistency(deep); }
  bool FailedOpen() const override { return inner.FailedOpen(); }
  bool TestAllocatorSnapshot(AllocatorSnapshot& o) const override { return inner.TestAllocatorSnapshot(o); }
};

}

BOOST_AUTO_TEST_SUITE(frontier_state_tests)

BOOST_AUTO_TEST_CASE(catch_up_preserves_per_block_allocator_boundary) {
  const Word A = Commitment(201), B = Commitment(202), C = Commitment(203);
  FakeChain chain;
  chain.ExtendCheckpointed(InsertEffects(A));
  chain.ExtendCheckpointed(SpendThenInsert(A, B));
  chain.ExtendCheckpointed(InsertEffects(C));
  for (uint32_t c = 210; c <= 215; ++c)
    chain.ExtendCheckpointed(InsertEffects(Commitment(c)));

  DurEng trailing_{"fs_trailing"};
  CoinState& trailing = trailing_.cs;
  FrontierState fs(trailing, chain, chain, LAG);
  BOOST_REQUIRE_MESSAGE(
      fs.OnTipAdvanced(),
      "membership-follower catch-up across a spend-and-reuse sequence must preserve the per-block allocator "
      "boundary (its per-block root check would otherwise Stall)");
  BOOST_CHECK_EQUAL(fs.Height(), chain.tip - LAG);
  BOOST_CHECK_EQUAL(fs.Height(), 3);
  BOOST_CHECK(fs.State() == FrontierState::Health::Ok);
}

BOOST_AUTO_TEST_CASE(a_failed_checkpoint_latches_stalled_without_throwing) {
  FakeChain chain;
  for (uint32_t c = 1; c <= 10; ++c)
    chain.Extend(c);

  DurEng trailing_{"fs_ckpt_fault"};
  FaultingTrailing trailing(trailing_.cs);
  FrontierState fs(trailing, chain, chain, LAG);

  trailing.fail_checkpoint = true;
  bool ret = true;
  BOOST_CHECK_NO_THROW(ret = fs.OnTipAdvanced());
  BOOST_CHECK(!ret);
  BOOST_CHECK_MESSAGE(
      fs.State() == FrontierState::Health::Stalled,
      "a failed durable checkpoint must latch Stalled immediately, not leave the follower healthy for a later "
      "op to rediscover as poison");

  specie::ledger::MembershipProof p;
  BOOST_CHECK(!fs.Prove(Commitment(1).data(), p));
}

BOOST_AUTO_TEST_CASE(advance_tracks_frontier) {
  FakeChain chain;
  DurEng trailing_{"fs_trailing"};
  CoinState& trailing = trailing_.cs;
  FrontierState fs(trailing, chain, chain, LAG);

  for (uint32_t c = 1; c <= 20; ++c) {
    chain.Extend(c);
    BOOST_REQUIRE(fs.OnTipAdvanced());
    const int64_t expect = chain.tip > LAG ? chain.tip - LAG : 0;
    BOOST_CHECK_EQUAL(fs.Height(), expect);
    BOOST_CHECK(trailing.Root() == chain.roots[expect]);
  }
  BOOST_CHECK_EQUAL(fs.Height(), 14);
  BOOST_CHECK(fs.State() == FrontierState::Health::Ok);
}

BOOST_AUTO_TEST_CASE(below_lag_stays_at_genesis) {
  FakeChain chain;
  DurEng trailing_{"fs_trailing"};
  CoinState& trailing = trailing_.cs;
  FrontierState fs(trailing, chain, chain, LAG);

  for (uint32_t c = 1; c <= LAG; ++c) {
    chain.Extend(c);
    BOOST_REQUIRE(fs.OnTipAdvanced());
  }
  BOOST_CHECK_EQUAL(fs.Height(), 0);
  BOOST_CHECK(trailing.Root() == chain.roots[0]);
}

BOOST_AUTO_TEST_CASE(shallow_reorg_is_noop) {
  FakeChain chain;
  DurEng trailing_{"fs_trailing"};
  CoinState& trailing = trailing_.cs;
  FrontierState fs(trailing, chain, chain, LAG);

  for (uint32_t c = 1; c <= 20; ++c)
    chain.Extend(c);
  BOOST_REQUIRE(fs.OnTipAdvanced());
  BOOST_CHECK_EQUAL(fs.Height(), 14);
  const Word before = trailing.Root();

  chain.RewindTo(16);
  for (uint32_t c = 100; c <= 103; ++c)
    chain.Extend(c);
  BOOST_REQUIRE(fs.OnReorg(16));
  BOOST_CHECK(trailing.Root() == before);
  BOOST_CHECK_EQUAL(fs.Height(), 14);

  BOOST_REQUIRE(fs.OnTipAdvanced());
  BOOST_CHECK_EQUAL(fs.Height(), 14);
  BOOST_CHECK(fs.State() == FrontierState::Health::Ok);
}

BOOST_AUTO_TEST_CASE(deep_reorg_reverts_and_reconverges) {
  FakeChain chain;
  DurEng trailing_{"fs_trailing"};
  CoinState& trailing = trailing_.cs;
  FrontierState fs(trailing, chain, chain, LAG);

  for (uint32_t c = 1; c <= 20; ++c)
    chain.Extend(c);
  BOOST_REQUIRE(fs.OnTipAdvanced());
  BOOST_CHECK_EQUAL(fs.Height(), 14);

  chain.RewindTo(10);
  BOOST_REQUIRE(fs.OnReorg(10));
  BOOST_CHECK_EQUAL(fs.Height(), 10);
  BOOST_CHECK(trailing.Root() == chain.roots[10]);

  for (uint32_t c = 200; c <= 215; ++c)
    chain.Extend(c);
  BOOST_REQUIRE(fs.OnTipAdvanced());
  BOOST_CHECK_EQUAL(fs.Height(), 20);
  BOOST_CHECK(trailing.Root() == chain.roots[20]);
  BOOST_CHECK(fs.State() == FrontierState::Health::Ok);
}

BOOST_AUTO_TEST_CASE(root_mismatch_stalls) {
  FakeChain chain;
  DurEng trailing_{"fs_trailing"};
  CoinState& trailing = trailing_.cs;
  FrontierState fs(trailing, chain, chain, LAG);

  for (uint32_t c = 1; c <= 20; ++c)
    chain.Extend(c);
  chain.corrupt_height = 8;

  BOOST_CHECK(!fs.OnTipAdvanced());
  BOOST_CHECK(fs.State() == FrontierState::Health::Stalled);
  BOOST_CHECK(!fs.OnTipAdvanced());
}

BOOST_AUTO_TEST_CASE(a_header_root_change_under_a_stationary_follower_stalls) {
  FakeChain chain;
  DurEng trailing_{"fs_trailing"};
  CoinState& trailing = trailing_.cs;
  FrontierState fs(trailing, chain, chain, LAG);

  for (uint32_t c = 1; c <= 20; ++c)
    chain.Extend(c);
  BOOST_REQUIRE(fs.OnTipAdvanced());
  BOOST_REQUIRE_EQUAL(fs.Height(), 14);
  BOOST_REQUIRE(fs.OnTipAdvanced());

  chain.corrupt_height = 14;
  BOOST_CHECK_MESSAGE(!fs.OnTipAdvanced(), "a follower whose height did not move still checks the header root");
  BOOST_CHECK(fs.State() == FrontierState::Health::Stalled);
  BOOST_CHECK_EQUAL(fs.Height(), 14);
  MembershipProof p;
  BOOST_CHECK(!fs.Prove(Commitment(5).data(), p));
}

BOOST_AUTO_TEST_CASE(restart_reconcile_probes_exactly_sixteen_heights_ahead) {
  FakeChain chain;
  for (uint32_t c = 1; c <= 26; ++c)
    chain.Extend(c);
  DurEng trailing_{"fs_trailing"};
  CoinState& trailing = trailing_.cs;
  {
    FrontierState fs(trailing, chain, chain, LAG);
    BOOST_REQUIRE(fs.OnTipAdvanced());
    BOOST_REQUIRE_EQUAL(fs.Height(), 20);
  }
  {
    std::vector<std::pair<int64_t, uint256>> ckpts;
    FrontierState fs(trailing, chain, chain, LAG, 4, uint256(), [&](int64_t h, const uint256& hash) {
      ckpts.emplace_back(h, hash);
    });
    BOOST_CHECK_MESSAGE(fs.OnTipAdvanced(), "an engine 16 blocks ahead of the cursor is found by the probe");
    BOOST_CHECK_EQUAL(fs.Height(), 20);
    BOOST_CHECK(!fs.NeedsRebuild());
    BOOST_CHECK(fs.State() == FrontierState::Health::Ok);
    BOOST_REQUIRE(!ckpts.empty());
    BOOST_CHECK_EQUAL(ckpts.front().first, 20);
    BOOST_CHECK(ckpts.front().second == chain.active_hash.at(20));
    BOOST_CHECK(trailing.Root() == chain.roots[20]);
  }
  {
    FrontierState fs(trailing, chain, chain, LAG, 3, uint256());
    BOOST_CHECK_MESSAGE(!fs.OnTipAdvanced(), "an engine 17 blocks ahead of the cursor is beyond the probe");
    BOOST_CHECK(fs.NeedsRebuild());
    BOOST_CHECK(fs.State() == FrontierState::Health::Stalled);
    BOOST_CHECK_EQUAL(fs.Height(), 3);
  }
}

BOOST_AUTO_TEST_CASE(reorg_beyond_retain_stalls) {
  FakeChain chain;
  chain.retain_window = 4;
  DurEng trailing_{"fs_trailing"};
  CoinState& trailing = trailing_.cs;
  FrontierState fs(trailing, chain, chain, LAG);

  for (uint32_t c = 1; c <= 20; ++c)
    chain.Extend(c);
  BOOST_REQUIRE(fs.OnTipAdvanced());
  BOOST_CHECK_EQUAL(fs.Height(), 14);

  chain.RewindTo(9);
  BOOST_CHECK(!fs.OnReorg(9));
  BOOST_CHECK(fs.State() == FrontierState::Health::Stalled);
}

BOOST_AUTO_TEST_CASE(forward_catchup_rides_bodies_not_pruned_records_across_a_nonpolicy_placement) {
  FakeChain chain;
  chain.retain_window = 8;
  for (uint32_t c = 1; c <= 5; ++c)
    chain.Extend(c);
  chain.ExtendPlacedAt(900, 45);
  for (uint32_t c = 6; c <= 20; ++c)
    chain.Extend(c);

  DurEng trailing_{"fs_trailing"};
  CoinState& trailing = trailing_.cs;
  FrontierState fs(trailing, chain, chain, LAG);
  BOOST_REQUIRE(fs.OnTipAdvanced());
  BOOST_CHECK_EQUAL(fs.Height(), 21 - LAG);
  BOOST_CHECK(fs.State() == FrontierState::Health::Ok);
  BOOST_CHECK(trailing.Root() == chain.roots[15]);

  chain.RewindTo(20);
  BOOST_REQUIRE(fs.OnReorg(20));
  BOOST_REQUIRE(fs.OnTipAdvanced());
  BOOST_CHECK(fs.State() == FrontierState::Health::Ok);
  BOOST_CHECK_EQUAL(fs.Height(), 14);
  BOOST_CHECK(trailing.Root() == chain.roots[14]);
}

BOOST_AUTO_TEST_CASE(height_reducing_deep_reorg) {
  FakeChain chain;
  DurEng trailing_{"fs_trailing"};
  CoinState& trailing = trailing_.cs;
  FrontierState fs(trailing, chain, chain, LAG);

  for (uint32_t c = 1; c <= 30; ++c)
    chain.Extend(c);
  BOOST_REQUIRE(fs.OnTipAdvanced());
  BOOST_CHECK_EQUAL(fs.Height(), 24);

  chain.RewindTo(15);
  for (uint32_t c = 500; c <= 502; ++c)
    chain.Extend(c);
  BOOST_REQUIRE(fs.OnReorg(15));
  BOOST_REQUIRE(fs.OnTipAdvanced());

  BOOST_CHECK_EQUAL(fs.Height(), 12);
  BOOST_CHECK(trailing.Root() == chain.roots[12]);
  BOOST_CHECK(fs.State() == FrontierState::Health::Ok);
}

BOOST_AUTO_TEST_CASE(adversarial_reorg_fuzz, *boost::unit_test::label("slow")) {
  std::mt19937 rng(0xC0FFEE);
  FakeChain chain;
  DurEng trailing_{"fs_trailing"};
  CoinState& trailing = trailing_.cs;
  FrontierState fs(trailing, chain, chain, LAG);
  uint32_t c = 1;

  for (int round = 0; round < 500; ++round) {
    const bool can_reorg = chain.tip >= 3;
    if (!can_reorg || (rng() % 3) == 0) {
      const int k = 1 + static_cast<int>(rng() % 5);
      for (int j = 0; j < k; ++j)
        chain.Extend(c++);
      BOOST_REQUIRE(fs.OnTipAdvanced());
    } else {
      const int64_t depth = 1 + static_cast<int64_t>(rng() % std::min<int64_t>(chain.tip, 14));
      const int64_t lca = std::max<int64_t>(0, chain.tip - depth);
      chain.RewindTo(lca);
      const int k = 1 + static_cast<int>(rng() % (depth + 3));
      for (int j = 0; j < k; ++j)
        chain.Extend(c++);
      BOOST_REQUIRE(fs.OnReorg(lca));
      BOOST_REQUIRE(fs.OnTipAdvanced());
    }
    const int64_t exp = chain.tip > LAG ? chain.tip - LAG : 0;
    BOOST_REQUIRE_EQUAL(fs.Height(), exp);
    BOOST_REQUIRE(trailing.Root() == chain.roots[exp]);
    BOOST_REQUIRE(fs.State() == FrontierState::Health::Ok);
  }
}

BOOST_AUTO_TEST_CASE(prove_carries_present_absent_and_detected_corruption_distinctly) {
  FakeChain chain;
  FakeEngine eng;
  FrontierState fs(eng, chain, chain, LAG);
  BOOST_REQUIRE(fs.State() == FrontierState::Health::Ok);
  const Word c = Commitment(1);

  eng.mode = FakeEngine::Mode::Present;
  {
    MembershipProof p;
    BOOST_CHECK(fs.Prove(c.data(), p));
    BOOST_CHECK(p.present);
    BOOST_CHECK(!p.corrupt);
  }

  eng.mode = FakeEngine::Mode::Absent;
  {
    MembershipProof p;
    BOOST_CHECK(!fs.Prove(c.data(), p));
    BOOST_CHECK(!p.present);
    BOOST_CHECK(!p.corrupt);
  }

  eng.mode = FakeEngine::Mode::Corrupt;
  {
    MembershipProof p;
    BOOST_CHECK(!fs.Prove(c.data(), p));
    BOOST_CHECK(!p.present);
    BOOST_CHECK_MESSAGE(
        p.corrupt,
        "detected corruption must propagate through FrontierState::Prove, not be flattened to a plain absence");
  }
}

BOOST_AUTO_TEST_CASE(restart_with_tip_below_checkpoint_requests_rebuild_and_refuses_service) {
  FakeChain chain;
  DurEng trailing_{"fs_trailing_below_ckpt"};
  CoinState& trailing = trailing_.cs;

  uint256 hash14;
  {
    FrontierState fs(trailing, chain, chain, LAG);
    for (uint32_t c = 1; c <= 20; ++c)
      chain.Extend(c);
    BOOST_REQUIRE(fs.OnTipAdvanced());
    BOOST_REQUIRE_EQUAL(fs.Height(), 14);
    BOOST_REQUIRE(chain.GetBlockHash(14, hash14));
  }

  // Active tip drops below the persisted checkpoint (e.g. crash during invalidateblock).
  chain.RewindTo(10);
  FrontierState resumed(trailing, chain, chain, LAG, 14, hash14);
  BOOST_CHECK(!resumed.OnReorg(10));
  BOOST_CHECK(!resumed.OnTipAdvanced());
  BOOST_CHECK(resumed.NeedsRebuild());
  BOOST_CHECK(resumed.State() == FrontierState::Health::Stalled);
  BOOST_CHECK(!resumed.CanServe());
  MembershipProof p;
  BOOST_CHECK_MESSAGE(!resumed.Prove(Commitment(12).data(), p),
                      "unreconciled replica above active tip must not serve invalidated-branch proofs");
}

BOOST_AUTO_TEST_CASE(restart_with_mismatched_hash_at_same_root_requests_rebuild) {
  FakeChain chain;
  DurEng trailing_{"fs_trailing_hash_mismatch"};
  CoinState& trailing = trailing_.cs;

  uint256 hash14;
  {
    FrontierState fs(trailing, chain, chain, LAG);
    for (uint32_t c = 1; c <= 20; ++c)
      chain.Extend(c);
    BOOST_REQUIRE(fs.OnTipAdvanced());
    BOOST_REQUIRE_EQUAL(fs.Height(), 14);
    BOOST_REQUIRE(chain.GetBlockHash(14, hash14));
  }

  uint256 wrong_hash = hash14;
  wrong_hash.begin()[0] ^= 0xFF;
  FrontierState resumed(trailing, chain, chain, LAG, 14, wrong_hash);
  BOOST_CHECK(!resumed.OnTipAdvanced());
  BOOST_CHECK(resumed.NeedsRebuild());
  BOOST_CHECK(resumed.State() == FrontierState::Health::Stalled);
}

BOOST_AUTO_TEST_CASE(on_tip_advanced_reverts_off_branch_cursor_without_on_reorg) {
  FakeChain chain;
  DurEng trailing_{"fs_trailing_missed_reorg"};
  CoinState& trailing = trailing_.cs;
  FrontierState fs(trailing, chain, chain, LAG);

  for (uint32_t c = 1; c <= 20; ++c)
    chain.Extend(c);
  BOOST_REQUIRE(fs.OnTipAdvanced());
  BOOST_REQUIRE_EQUAL(fs.Height(), 14);

  // Switch branches below the follower's height without calling OnReorg.
  chain.RewindTo(10);
  for (uint32_t c = 500; c <= 509; ++c)
    chain.Extend(c);
  BOOST_REQUIRE(fs.OnTipAdvanced());
  BOOST_CHECK(fs.State() == FrontierState::Health::Ok);
  BOOST_CHECK_EQUAL(fs.Height(), 14);
  BOOST_CHECK(trailing.Root() == chain.roots[14]);
  MembershipProof old_coin;
  BOOST_CHECK(!fs.Prove(Commitment(12).data(), old_coin));
  MembershipProof new_coin;
  BOOST_CHECK(fs.Prove(Commitment(501).data(), new_coin));
}

BOOST_AUTO_TEST_SUITE_END()
