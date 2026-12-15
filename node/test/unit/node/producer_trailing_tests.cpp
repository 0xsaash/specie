// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests ProducerTrailing, the producer-owned trailing CoinState (the view at height H-1),
// in isolation over a scripted IConfirmedChain.
// Covers: the root matches the header by construction, catch-up after the confirmed chain skips
// heights, reorg revert and re-apply on the new branch, restart by recovery instead of replay,
// refusal when the trailing state is not at H-1, and a negative control that live-tip paths do
// not fold to the header(H-1) stateRoot while trailing paths do.

#include <node/producer_trailing.hpp>
#include <consensus/fold/witness_emitter.hpp>
#include <ledger/coin_state.hpp>
#include <ledger/word_codec.h>
#include <consensus/state_tree.hpp>
#include "util/placed_record.hpp"

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <filesystem>
#include <functional>
#include <map>
#include <vector>

using specie::node::ProducerTrailing;
using specie::node::IConfirmedChain;
using specie::node::IDurableBlockSource;
using specie::node::IBlockDataByHash;
using specie::ledger::CoinState;
using specie::ledger::CoinStateStatus;
using specie::ledger::Word;
using specie_core::W12;
using namespace specie::consensus::fold;

namespace {
namespace sfs = std::filesystem;

Word Commitment(uint32_t n) {
  Word c{};
  c[0] = static_cast<uint8_t>(n);
  c[1] = static_cast<uint8_t>(n >> 8);
  c[2] = static_cast<uint8_t>(n >> 16);
  c[3] = static_cast<uint8_t>(n >> 24);
  return c;
}
std::vector<uint8_t> OneOp(const Word& c, uint8_t tag) {
  std::vector<uint8_t> e = {1, 0, 0, 0, tag};
  e.insert(e.end(), c.begin(), c.end());
  return e;
}
std::vector<uint8_t> InsertEffects(const Word& c) {
  return OneOp(c, 0);
}
std::vector<uint8_t> DeleteEffects(const Word& c) {
  return OneOp(c, 1);
}
std::vector<uint8_t> SpendThenInsert(const Word& spend_c, const Word& insert_c) {
  std::vector<uint8_t> e = {2, 0, 0, 0};
  e.push_back(1);
  e.insert(e.end(), spend_c.begin(), spend_c.end());
  e.push_back(0);
  e.insert(e.end(), insert_c.begin(), insert_c.end());
  return e;
}

static CoinStateStatus ApplySeed(CoinState& cs, std::span<const uint8_t> eff, Word& r) {
  std::vector<uint8_t> rec;
  return specie::testutil::ApplyEffectsAsPlaced(cs, eff, r, rec) ? CoinStateStatus::OK : CoinStateStatus::REJECTED;
}

EmitStatus EmitRealOnly(const specie::ledger::ICoinState& vw,
                        const std::vector<uint8_t>& eff,
                        std::vector<StateWitness>& out) {
  const uint32_t n = eff.size() >= 4
                         ? (uint32_t(eff[0]) | uint32_t(eff[1]) << 8 | uint32_t(eff[2]) << 16 | uint32_t(eff[3]) << 24)
                         : 0;
  return BuildStateWitnesses(vw, eff, 0, n, out);
}

W12 Fold(const StateWitness& s) {
  W12 cur = specie::ledger::WordFromBytes(s.leaf.data());
  for (size_t l = 0; l < s.siblings.size(); ++l) {
    const W12 sib = specie::ledger::WordFromBytes(s.siblings[l].data());
    cur = ((s.index >> l) & 1u) ? specie_core::h2(sib, cur) : specie_core::h2(cur, sib);
  }
  return cur;
}
W12 RootW12(const CoinState& cs) {
  return specie::ledger::WordFromBytes(cs.Root().data());
}
W12 RootW12(const Word& w) {
  return specie::ledger::WordFromBytes(w.data());
}

uint256 MakeHash(uint32_t id) {
  uint256 h;
  h.data()[0] = static_cast<uint8_t>(id);
  h.data()[1] = static_cast<uint8_t>(id >> 8);
  h.data()[2] = static_cast<uint8_t>(id >> 16);
  h.data()[3] = static_cast<uint8_t>(id >> 24);
  return h;
}

struct FakeChain : IConfirmedChain, IDurableBlockSource, IBlockDataByHash {
  int64_t tip = 0;
  std::map<int64_t, Word> root;

  struct BlockRec {
    int64_t height;
    std::vector<uint8_t> journal;
    uint256 parent;
    Word root;
  };
  std::map<uint256, BlockRec> durable;
  std::map<uint256, specie::ledger::PlacedBlock> placed_by_hash;
  std::map<int64_t, specie::ledger::PlacedBlock> placed_by_height;
  std::map<int64_t, uint256> active_hash;
  uint32_t next_hash_id = 1;
  mutable std::function<void()> reorg_before_state_root_by_hash;
  mutable std::function<void()> reorg_before_placed_by_hash;
  bool by_height_flip = false;

  int64_t TipHeight() const override { return tip; }
  bool GetStateRoot(int64_t h, Word& o) const override {
    auto i = root.find(h);
    if (i == root.end())
      return false;
    o = i->second;
    return true;
  }
  bool GetBlockHash(int64_t h, uint256& o) const override {
    auto i = active_hash.find(h);
    if (i == active_hash.end())
      return false;
    o = i->second;
    return true;
  }
  bool GetRevertJournal(int64_t h, const uint256& hash, std::vector<uint8_t>& o) const override {
    auto i = durable.find(hash);
    if (i == durable.end() || i->second.height != h)
      return false;
    o = i->second.journal;
    return true;
  }
  bool GetParentHash(const uint256& hash, uint256& o) const override {
    auto i = durable.find(hash);
    if (i == durable.end())
      return false;
    o = i->second.parent;
    return true;
  }
  bool PlacedBlockByHash(const uint256& hash, specie::ledger::PlacedBlock& o) const override {
    if (reorg_before_placed_by_hash) {
      auto f = reorg_before_placed_by_hash;
      reorg_before_placed_by_hash = nullptr;
      f();
    }
    auto i = durable.find(hash);
    if (i == durable.end())
      return false;
    if (by_height_flip) {
      auto p = placed_by_height.find(i->second.height);
      if (p == placed_by_height.end())
        return false;
      o = p->second;
      return true;
    }
    auto ph = placed_by_hash.find(hash);
    if (ph == placed_by_hash.end())
      return false;
    o = ph->second;
    return true;
  }
  bool StateRootByHash(const uint256& hash, Word& o) const override {
    if (reorg_before_state_root_by_hash) {
      auto f = reorg_before_state_root_by_hash;
      reorg_before_state_root_by_hash = nullptr;
      f();
    }
    auto i = durable.find(hash);
    if (i == durable.end())
      return false;
    if (by_height_flip) {
      auto r = root.find(i->second.height);
      if (r == root.end())
        return false;
      o = r->second;
      return true;
    }
    o = i->second.root;
    return true;
  }

  void Append(CoinState& ref, int64_t h, const std::vector<uint8_t>& effects) {
    Word r{};
    std::vector<uint8_t> record;
    specie::ledger::PlacedBlock pb;
    BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(ref, effects, r, record, pb));
    BOOST_REQUIRE(ref.Checkpoint() == CoinStateStatus::OK);
    root[h] = r;
    placed_by_height[h] = pb;
    tip = h;
    const uint256 hash = MakeHash(next_hash_id++);
    uint256 parent{};
    auto pit = active_hash.find(h - 1);
    if (pit != active_hash.end())
      parent = pit->second;
    durable[hash] = BlockRec{h, std::move(record), parent, r};
    placed_by_hash[hash] = pb;
    active_hash[h] = hash;
  }

  void RestoreActive(const uint256& hash) {
    auto it = durable.find(hash);
    BOOST_REQUIRE(it != durable.end());
    const int64_t h = it->second.height;
    active_hash[h] = hash;
    root[h] = it->second.root;
    auto p = placed_by_hash.find(hash);
    BOOST_REQUIRE(p != placed_by_hash.end());
    placed_by_height[h] = p->second;
  }
};

struct TempDir {
  sfs::path p;
  explicit TempDir(const char* tag) : p(sfs::temp_directory_path() / tag) { sfs::remove_all(p); }
  ~TempDir() {
    std::error_code ec;
    sfs::remove_all(p, ec);
  }
};

struct DurRef {
  TempDir d{"pt_durref_oracle"};
  CoinState cs{d.p};
};

struct FlakyCheckpoint : specie::ledger::ICoinState {
  specie::ledger::ICoinState& inner;
  int checkpoint_fails = 0;
  explicit FlakyCheckpoint(specie::ledger::ICoinState& i) : inner(i) {}
  CoinStateStatus ApplyPlaced(const specie::ledger::PlacedBlock& b, Word& r, std::vector<uint8_t>& rec) override {
    return inner.ApplyPlaced(b, r, rec);
  }
  CoinStateStatus RevertPlaced(std::span<const uint8_t> rec, Word& r) override { return inner.RevertPlaced(rec, r); }
  CoinStateStatus ApplyPlacedRecordForward(std::span<const uint8_t> rec, Word& r) override {
    return inner.ApplyPlacedRecordForward(rec, r);
  }
  CoinStateStatus Checkpoint() override {
    if (checkpoint_fails > 0) {
      --checkpoint_fails;
      return CoinStateStatus::IO_ERROR;
    }
    return inner.Checkpoint();
  }
  Word PersistedRoot() const override { return inner.PersistedRoot(); }
  bool Contains(const uint8_t* c) const override { return inner.Contains(c); }
  bool Prove(const uint8_t* c, specie::ledger::MembershipProof& o) const override { return inner.Prove(c, o); }
  bool ProveIndex(uint64_t i, specie::ledger::MembershipProof& o) const override { return inner.ProveIndex(i, o); }
  bool PeekCreates(size_t n, std::vector<uint64_t>& o) const override { return inner.PeekCreates(n, o); }
  Word Root() const override { return inner.Root(); }
  bool Reopen() override { return inner.Reopen(); }
  Consistency CheckConsistency(bool d) override { return inner.CheckConsistency(d); }
};

void LinearChain(FakeChain& chain, int N) {
  DurRef ref_;
  CoinState& ref = ref_.cs;
  for (int h = 1; h <= N; ++h)
    chain.Append(ref, h, InsertEffects(Commitment(h)));
}

}

BOOST_AUTO_TEST_SUITE(producer_trailing)

BOOST_AUTO_TEST_CASE(root_equals_header_by_construction) {
  TempDir dir("pt_construct");
  CoinState trailing(dir.p);
  FakeChain chain;
  LinearChain(chain, 5);
  ProducerTrailing pt(trailing, chain, chain);

  for (int64_t h = 1; h <= 5; ++h) {
    BOOST_REQUIRE(pt.CatchUpTo(h));
    BOOST_CHECK_EQUAL(pt.Height(), h);
    BOOST_CHECK(pt.Root() == chain.root[h]);
  }
  std::vector<StateWitness> ws;
  BOOST_REQUIRE(EmitRealOnly(pt.Engine(), DeleteEffects(Commitment(3)), ws) == EmitStatus::Ok);
  BOOST_REQUIRE(!ws.empty());
  for (const auto& w : ws)
    BOOST_CHECK(Fold(w) == RootW12(chain.root[5]));
}

BOOST_AUTO_TEST_CASE(adopt_catch_up_applies_skipped_heights) {
  TempDir dir("pt_adopt");
  CoinState trailing(dir.p);
  FakeChain chain;
  LinearChain(chain, 5);
  ProducerTrailing pt(trailing, chain, chain);

  BOOST_REQUIRE(pt.CatchUpTo(2));
  BOOST_CHECK_EQUAL(pt.Height(), 2);
  BOOST_REQUIRE(pt.CatchUpTo(4));
  BOOST_CHECK_EQUAL(pt.Height(), 4);
  BOOST_CHECK(pt.Root() == chain.root[4]);

  std::vector<StateWitness> ws;
  BOOST_REQUIRE(EmitRealOnly(pt.Engine(), DeleteEffects(Commitment(2)), ws) == EmitStatus::Ok);
  BOOST_REQUIRE(!ws.empty());
  for (const auto& w : ws)
    BOOST_CHECK(Fold(w) == RootW12(chain.root[4]));
}

BOOST_AUTO_TEST_CASE(catch_up_preserves_per_block_allocator_boundary) {
  const Word A = Commitment(101), B = Commitment(102), C = Commitment(103);

  TempDir refdir("pt_reuse_ref");
  CoinState ref(refdir.p);
  FakeChain chain;
  chain.Append(ref, 1, InsertEffects(A));
  BOOST_REQUIRE(ref.Checkpoint() == CoinStateStatus::OK);
  chain.Append(ref, 2, SpendThenInsert(A, B));
  BOOST_REQUIRE(ref.Checkpoint() == CoinStateStatus::OK);
  chain.Append(ref, 3, InsertEffects(C));
  BOOST_REQUIRE(ref.Checkpoint() == CoinStateStatus::OK);

  TempDir dir("pt_reuse");
  CoinState trailing(dir.p);
  ProducerTrailing pt(trailing, chain, chain);
  BOOST_REQUIRE_MESSAGE(
      pt.CatchUpTo(3),
      "catch-up across a spend-and-reuse sequence must preserve the per-block allocator boundary, not Stall");
  BOOST_CHECK_EQUAL(pt.Height(), 3);
  BOOST_CHECK_MESSAGE(pt.Root() == chain.root[3],
                      "the caught-up root must equal the per-block-checkpointed reference (index 0 reused for C)");
}

BOOST_AUTO_TEST_CASE(reorg_reverts_to_lca_then_catches_up_new_branch) {
  TempDir dir("pt_reorg");
  CoinState trailing(dir.p);
  FakeChain chain;
  LinearChain(chain, 5);
  ProducerTrailing pt(trailing, chain, chain);
  BOOST_REQUIRE(pt.CatchUpTo(5));

  BOOST_REQUIRE(pt.OnReorg(2));
  BOOST_CHECK_EQUAL(pt.Height(), 2);
  BOOST_CHECK(pt.Root() == chain.root[2]);

  DurRef refB_;
  CoinState& refB = refB_.cs;
  Word r{};
  BOOST_REQUIRE(ApplySeed(refB, InsertEffects(Commitment(1)), r) == CoinStateStatus::OK);
  BOOST_REQUIRE(ApplySeed(refB, InsertEffects(Commitment(2)), r) == CoinStateStatus::OK);
  chain.Append(refB, 3, InsertEffects(Commitment(103)));
  chain.Append(refB, 4, InsertEffects(Commitment(104)));

  BOOST_REQUIRE(pt.CatchUpTo(4));
  BOOST_CHECK_EQUAL(pt.Height(), 4);
  BOOST_CHECK(pt.Root() == chain.root[4]);
}

BOOST_AUTO_TEST_CASE(reorg_without_signal_self_reconciles_never_stalls) {
  TempDir dir("pt_reorg_nosignal");
  CoinState trailing(dir.p);
  FakeChain chain;
  LinearChain(chain, 5);
  ProducerTrailing pt(trailing, chain, chain);
  BOOST_REQUIRE(pt.CatchUpTo(5));

  DurRef refB_;
  CoinState& refB = refB_.cs;
  Word r{};
  BOOST_REQUIRE(ApplySeed(refB, InsertEffects(Commitment(1)), r) == CoinStateStatus::OK);
  BOOST_REQUIRE(ApplySeed(refB, InsertEffects(Commitment(2)), r) == CoinStateStatus::OK);
  chain.Append(refB, 3, InsertEffects(Commitment(203)));
  chain.Append(refB, 4, InsertEffects(Commitment(204)));
  chain.Append(refB, 5, InsertEffects(Commitment(205)));

  BOOST_REQUIRE(pt.CatchUpTo(5));
  BOOST_CHECK(pt.State() == ProducerTrailing::Health::Ok);
  BOOST_CHECK_EQUAL(pt.Height(), 5);
  BOOST_CHECK(pt.Root() == chain.root[5]);
}

BOOST_AUTO_TEST_CASE(applyone_reads_are_coherent_under_an_A_B_A_interleave) {
  TempDir dir("pt_reorg_aba");
  CoinState trailing(dir.p);
  FakeChain chain;
  LinearChain(chain, 4);
  ProducerTrailing pt(trailing, chain, chain);
  BOOST_REQUIRE(pt.CatchUpTo(2));
  BOOST_REQUIRE(pt.State() == ProducerTrailing::Health::Ok);

  const uint256 a3 = chain.active_hash.at(3);
  const Word a3_root = chain.root[3];

  chain.reorg_before_state_root_by_hash = [&chain]() {
    DurRef refB_;
    CoinState& refB = refB_.cs;
    Word r{};
    BOOST_REQUIRE(ApplySeed(refB, InsertEffects(Commitment(1)), r) == CoinStateStatus::OK);
    BOOST_REQUIRE(ApplySeed(refB, InsertEffects(Commitment(2)), r) == CoinStateStatus::OK);
    chain.Append(refB, 3, InsertEffects(Commitment(303)));
  };
  chain.reorg_before_placed_by_hash = [&chain, a3]() { chain.RestoreActive(a3); };

  BOOST_REQUIRE(pt.CatchUpTo(3));
  BOOST_CHECK(pt.State() == ProducerTrailing::Health::Ok);
  BOOST_CHECK_EQUAL(pt.Height(), 3);
  BOOST_CHECK(pt.Root() == a3_root);
}

BOOST_AUTO_TEST_CASE(applyone_flip_detects_the_spliced_root) {
  TempDir dir("pt_reorg_aba_flip");
  CoinState trailing(dir.p);
  FakeChain chain;
  LinearChain(chain, 4);
  chain.by_height_flip = true;
  ProducerTrailing pt(trailing, chain, chain);
  BOOST_REQUIRE(pt.CatchUpTo(2));

  chain.reorg_before_state_root_by_hash = [&chain]() {
    DurRef refB_;
    CoinState& refB = refB_.cs;
    Word r{};
    BOOST_REQUIRE(ApplySeed(refB, InsertEffects(Commitment(1)), r) == CoinStateStatus::OK);
    BOOST_REQUIRE(ApplySeed(refB, InsertEffects(Commitment(2)), r) == CoinStateStatus::OK);
    chain.Append(refB, 3, InsertEffects(Commitment(303)));
  };
  const uint256 a3 = chain.active_hash.at(3);
  chain.reorg_before_placed_by_hash = [&chain, a3]() { chain.RestoreActive(a3); };

  pt.CatchUpTo(3);
  BOOST_CHECK_MESSAGE(pt.State() == ProducerTrailing::Health::Stalled,
                      "with height-keyed reads the interleave splices root onto placement — ApplyOne's invariant "
                      "check must catch the mix and Stall (the flip-verification the positive case relies on)");
}

BOOST_AUTO_TEST_CASE(resting_root_check_reads_by_hash_and_does_not_false_stall) {
  TempDir dir("pt_reorg_resting");
  CoinState trailing(dir.p);
  FakeChain chain;
  LinearChain(chain, 4);
  ProducerTrailing pt(trailing, chain, chain);
  BOOST_REQUIRE(pt.CatchUpTo(3));
  BOOST_REQUIRE(pt.State() == ProducerTrailing::Health::Ok);

  chain.reorg_before_state_root_by_hash = [&chain]() {
    DurRef refB_;
    CoinState& refB = refB_.cs;
    Word r{};
    BOOST_REQUIRE(ApplySeed(refB, InsertEffects(Commitment(1)), r) == CoinStateStatus::OK);
    BOOST_REQUIRE(ApplySeed(refB, InsertEffects(Commitment(2)), r) == CoinStateStatus::OK);
    chain.Append(refB, 3, InsertEffects(Commitment(503)));
  };

  pt.CatchUpTo(3);
  BOOST_CHECK_MESSAGE(pt.State() == ProducerTrailing::Health::Ok,
                      "the resting root read is by immutable hash — a mid-read reorg must not false-Stall");
}

BOOST_AUTO_TEST_CASE(resting_root_check_flip_false_stalls) {
  TempDir dir("pt_reorg_resting_flip");
  CoinState trailing(dir.p);
  FakeChain chain;
  LinearChain(chain, 4);
  chain.by_height_flip = true;
  ProducerTrailing pt(trailing, chain, chain);
  BOOST_REQUIRE(pt.CatchUpTo(3));
  BOOST_REQUIRE(pt.State() == ProducerTrailing::Health::Ok);

  chain.reorg_before_state_root_by_hash = [&chain]() {
    DurRef refB_;
    CoinState& refB = refB_.cs;
    Word r{};
    BOOST_REQUIRE(ApplySeed(refB, InsertEffects(Commitment(1)), r) == CoinStateStatus::OK);
    BOOST_REQUIRE(ApplySeed(refB, InsertEffects(Commitment(2)), r) == CoinStateStatus::OK);
    chain.Append(refB, 3, InsertEffects(Commitment(503)));
  };

  pt.CatchUpTo(3);
  BOOST_CHECK_MESSAGE(pt.State() == ProducerTrailing::Health::Stalled,
                      "with height-keyed reads the resting check compares root against an replica — the FALSE Stall "
                      "the immutable read exists to prevent (the flip-verification the positive case relies on)");
}

BOOST_AUTO_TEST_CASE(restart_recovers_without_replay) {
  TempDir dir("pt_restart");
  FakeChain chain;
  LinearChain(chain, 4);
  int64_t persisted = -1;
  uint256 persisted_hash{};
  {
    CoinState trailing(dir.p);
    ProducerTrailing pt(trailing, chain, chain, 0, uint256(), [&](int64_t h, const uint256& hs) {
      persisted = h;
      persisted_hash = hs;
    });
    BOOST_REQUIRE(pt.CatchUpTo(4));
    BOOST_CHECK_EQUAL(persisted, 4);
    BOOST_CHECK(persisted_hash == chain.active_hash[4]);
  }

  CoinState trailing2(dir.p);
  ProducerTrailing pt2(trailing2, chain, chain, persisted, persisted_hash);
  BOOST_CHECK_EQUAL(pt2.Height(), 4);
  BOOST_CHECK(pt2.Root() == chain.root[4]);
  BOOST_REQUIRE(pt2.CatchUpTo(4));
  BOOST_CHECK_EQUAL(pt2.Height(), 4);
}

BOOST_AUTO_TEST_CASE(restart_then_reorg_reverts_from_durable_journals) {
  TempDir dir("pt_restart_reorg");
  FakeChain chain;
  LinearChain(chain, 5);
  int64_t persisted = -1;
  uint256 persisted_hash{};
  {
    CoinState trailing(dir.p);
    ProducerTrailing pt(trailing, chain, chain, 0, uint256(), [&](int64_t h, const uint256& hs) {
      persisted = h;
      persisted_hash = hs;
    });
    BOOST_REQUIRE(pt.CatchUpTo(5));
  }

  DurRef refB_;
  CoinState& refB = refB_.cs;
  Word r{};
  BOOST_REQUIRE(ApplySeed(refB, InsertEffects(Commitment(1)), r) == CoinStateStatus::OK);
  BOOST_REQUIRE(ApplySeed(refB, InsertEffects(Commitment(2)), r) == CoinStateStatus::OK);
  chain.Append(refB, 3, InsertEffects(Commitment(103)));
  chain.Append(refB, 4, InsertEffects(Commitment(104)));
  chain.Append(refB, 5, InsertEffects(Commitment(105)));
  chain.Append(refB, 6, InsertEffects(Commitment(106)));

  CoinState trailing2(dir.p);
  ProducerTrailing pt2(trailing2, chain, chain, persisted, persisted_hash);
  BOOST_REQUIRE_EQUAL(pt2.Height(), 5);

  BOOST_REQUIRE(pt2.OnReorg(2));
  BOOST_CHECK(pt2.State() == ProducerTrailing::Health::Ok);
  BOOST_CHECK_EQUAL(pt2.Height(), 2);
  BOOST_CHECK(pt2.Root() == chain.root[2]);

  BOOST_REQUIRE(pt2.CatchUpTo(6));
  BOOST_CHECK_EQUAL(pt2.Height(), 6);
  BOOST_CHECK(pt2.Root() == chain.root[6]);
}

BOOST_AUTO_TEST_CASE(reorg_past_pruned_journal_stalls) {
  TempDir dir("pt_pruned");
  CoinState trailing(dir.p);
  FakeChain chain;
  LinearChain(chain, 5);
  ProducerTrailing pt(trailing, chain, chain);
  BOOST_REQUIRE(pt.CatchUpTo(5));

  chain.durable.erase(chain.active_hash[3]);
  BOOST_CHECK(!pt.OnReorg(2));
  BOOST_CHECK(pt.State() == ProducerTrailing::Health::Stalled);
}

BOOST_AUTO_TEST_CASE(pin_fails_when_trailing_behind_target) {
  TempDir dir("pt_pin");
  CoinState trailing(dir.p);
  FakeChain chain;
  LinearChain(chain, 5);
  ProducerTrailing pt(trailing, chain, chain);
  BOOST_REQUIRE(pt.CatchUpTo(3));

  Word parent_root{};
  BOOST_REQUIRE(chain.GetStateRoot(4, parent_root));
  BOOST_CHECK(pt.Root() != parent_root);
}

BOOST_AUTO_TEST_CASE(tip_paths_do_not_fold_to_prior_root_but_trailing_do) {
  FakeChain chain;
  LinearChain(chain, 5);

  TempDir tipdir("pt_tip");
  CoinState tip(tipdir.p);
  Word r{};
  for (int h = 1; h <= 5; ++h)
    BOOST_REQUIRE(ApplySeed(tip, InsertEffects(Commitment(h)), r) == CoinStateStatus::OK);

  TempDir tdir("pt_trail");
  CoinState trailing(tdir.p);
  ProducerTrailing pt(trailing, chain, chain);
  BOOST_REQUIRE(pt.CatchUpTo(3));

  const auto dels = DeleteEffects(Commitment(2));
  std::vector<StateWitness> from_tip, from_trailing;
  BOOST_REQUIRE(EmitRealOnly(tip, dels, from_tip) == EmitStatus::Ok);
  BOOST_REQUIRE(EmitRealOnly(pt.Engine(), dels, from_trailing) == EmitStatus::Ok);

  const W12 r3 = RootW12(chain.root[3]);
  BOOST_REQUIRE(!from_tip.empty());
  for (const auto& w : from_tip)
    BOOST_CHECK(Fold(w) != r3);
  BOOST_REQUIRE_EQUAL(from_trailing.size(), from_tip.size());
  for (const auto& w : from_trailing)
    BOOST_CHECK(Fold(w) == r3);
}

BOOST_AUTO_TEST_CASE(failed_checkpoint_retries_not_falsely_caught_up) {
  TempDir dir("pt_flaky");
  CoinState real(dir.p);
  FlakyCheckpoint flaky(real);
  FakeChain chain;
  LinearChain(chain, 3);
  int64_t persisted = -1;
  ProducerTrailing pt(flaky, chain, chain, 0, uint256(), [&](int64_t h, const uint256&) { persisted = h; });

  flaky.checkpoint_fails = 1;
  BOOST_CHECK(!pt.CatchUpTo(3));
  BOOST_CHECK_EQUAL(pt.Height(), 1);
  BOOST_CHECK_EQUAL(persisted, -1);

  BOOST_CHECK(pt.CatchUpTo(3));
  BOOST_CHECK_EQUAL(pt.Height(), 3);
  BOOST_CHECK_EQUAL(persisted, 3);
}

BOOST_AUTO_TEST_SUITE_END()
