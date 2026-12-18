// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the FrontierFollower end to end: a durable trailing CoinState, the IConfirmedChain adapter,
// FrontierState and Prove, driven by a reference-backed fake chain. The follower tracks tip - lag,
// serves a proof that folds to the frontier root, withholds coins that exist only above the
// frontier, and survives a reorg. The window edges (tip == lag, tip == lag + 1, the first block
// above the frontier), status snapshots and a blocked drive are checked. Further cases cover
// recovery after a restart (revert from durable journals, checkpoint crash window, downtime reorg
// rebuild), and that storage faults stall the follower and make it refuse membership service
// rather than answer "coin absent".
#include <node/frontier_follower.hpp>
#include <ledger/coin_state.hpp>
#include <ledger/word_codec.h>
#include <consensus/state_tree.hpp>

#include <leveldb/env.h>
#include <leveldb/status.h>

#include <boost/test/unit_test.hpp>

#include <atomic>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <map>
#include <memory>
#include <vector>

using specie::ledger::CoinState;
using specie::ledger::CoinStateStatus;
using specie::ledger::MembershipProof;
using specie::ledger::Word;
using specie::node::FrontierFollower;
using specie_core::W12;

namespace {
namespace sfs = std::filesystem;
constexpr int64_t LAG = 6;

Word Commitment(uint32_t n) {
  Word c{};
  c[0] = static_cast<uint8_t>(n);
  c[1] = static_cast<uint8_t>(n >> 8);
  c[2] = static_cast<uint8_t>(n >> 16);
  c[3] = static_cast<uint8_t>(n >> 24);
  return c;
}
W12 Fold(const MembershipProof& p) {
  W12 cur = specie::ledger::WordFromBytes(p.leaf.data());
  for (size_t l = 0; l < p.siblings.size(); ++l) {
    const W12 s = specie::ledger::WordFromBytes(p.siblings[l].data());
    cur = ((p.index >> l) & 1u) ? specie_core::h2(s, cur) : specie_core::h2(cur, s);
  }
  return cur;
}
struct TempDir {
  sfs::path p;
  explicit TempDir(const char* t) : p(sfs::temp_directory_path() / t) { sfs::remove_all(p); }
  ~TempDir() {
    std::error_code ec;
    sfs::remove_all(p, ec);
  }
};
uint256 MakeHash(uint32_t id) {
  uint256 h;
  std::memcpy(h.data(), &id, sizeof(id));
  return h;
}

class OpenFaultEnv : public leveldb::EnvWrapper {
  std::atomic<bool> open_fail_{false};

public:
  OpenFaultEnv() : leveldb::EnvWrapper(leveldb::Env::Default()) {}
  void ArmOpenFault(bool on) { open_fail_.store(on); }
  leveldb::Status NewWritableFile(const std::string& f, leveldb::WritableFile** r) override {
    if (open_fail_.load())
      return leveldb::Status::IOError("injected open fault (NewWritableFile)");
    return target()->NewWritableFile(f, r);
  }
  leveldb::Status NewAppendableFile(const std::string& f, leveldb::WritableFile** r) override {
    if (open_fail_.load())
      return leveldb::Status::IOError("injected open fault (NewAppendableFile)");
    return target()->NewAppendableFile(f, r);
  }
};

struct FakeChain {
  TempDir refdir{"specie_frontier_follower_oracle"};
  CoinState ref{refdir.p};
  std::map<int64_t, Word> roots;
  int64_t tip = 0;
  struct BlockRec {
    int64_t height;
    std::vector<uint8_t> journal;
    uint256 parent;
    specie::ledger::PlacedBlock placed;
  };
  std::map<uint256, BlockRec> durable;
  std::map<int64_t, uint256> active_hash;
  uint32_t next_hash_id = 1;
  FakeChain() { roots[0] = ref.Root(); }
  void Extend(uint32_t c) {
    specie::ledger::PlacedBlock b;
    b.coinbase_matured.push_back({Commitment(c), static_cast<uint64_t>(tip)});
    Word r{};
    std::vector<uint8_t> rec;
    BOOST_REQUIRE(ref.ApplyPlaced(b, r, rec) == CoinStateStatus::OK);
    BOOST_REQUIRE(ref.Checkpoint() == CoinStateStatus::OK);
    ++tip;
    roots[tip] = r;
    const uint256 hash = MakeHash(next_hash_id++);
    uint256 parent{};
    auto pit = active_hash.find(tip - 1);
    if (pit != active_hash.end())
      parent = pit->second;
    durable[hash] = BlockRec{tip, std::move(rec), parent, b};
    active_hash[tip] = hash;
  }
  void RewindTo(int64_t lca) {
    while (tip > lca) {
      Word r{};
      BOOST_REQUIRE(ref.RevertPlaced(durable.at(active_hash[tip]).journal, r) == CoinStateStatus::OK);
      BOOST_REQUIRE(ref.Checkpoint() == CoinStateStatus::OK);
      roots.erase(tip);
      active_hash.erase(tip);
      --tip;
    }
  }
  bool GetStateRoot(int64_t h, Word& o) const {
    auto it = roots.find(h);
    if (it == roots.end())
      return false;
    o = it->second;
    return true;
  }
  bool GetBlockHash(int64_t h, uint256& o) const {
    auto it = active_hash.find(h);
    if (it == active_hash.end())
      return false;
    o = it->second;
    return true;
  }
  bool fail_parent_hash = false;
  bool GetParentHash(const uint256& hash, uint256& o) const {
    if (fail_parent_hash)
      return false;
    auto it = durable.find(hash);
    if (it == durable.end())
      return false;
    o = it->second.parent;
    return true;
  }
  bool fail_revert_journal = false;
  bool GetRevertJournal(int64_t h, const uint256& hash, std::vector<uint8_t>& o) const {
    if (fail_revert_journal)
      return false;
    auto it = durable.find(hash);
    if (it == durable.end() || it->second.height != h)
      return false;
    o = it->second.journal;
    return true;
  }
  int64_t hide_placed_height = -1;
  bool PlacedBlockByHash(const uint256& hash, specie::ledger::PlacedBlock& o) const {
    auto hidden = active_hash.find(hide_placed_height);
    if (hidden != active_hash.end() && hidden->second == hash)
      return false;
    auto it = durable.find(hash);
    if (it == durable.end())
      return false;
    o = it->second.placed;
    return true;
  }
};

FrontierFollower::ChainReads ReadsFor(const FakeChain& chain) {
  FrontierFollower::ChainReads r;
  r.tip_height = [&chain] { return chain.tip; };
  r.get_state_root = [&chain](int64_t h, Word& o) { return chain.GetStateRoot(h, o); };
  r.get_block_hash = [&chain](int64_t h, uint256& o) { return chain.GetBlockHash(h, o); };
  r.get_parent_hash = [&chain](const uint256& hash, uint256& o) { return chain.GetParentHash(hash, o); };
  r.get_revert_journal = [&chain](int64_t h, const uint256& hash, std::vector<uint8_t>& o) {
    return chain.GetRevertJournal(h, hash, o);
  };
  r.get_placed_block_by_hash = [&chain](const uint256& hash, specie::ledger::PlacedBlock& o) {
    return chain.PlacedBlockByHash(hash, o);
  };
  return r;
}
}

BOOST_AUTO_TEST_SUITE(frontier_follower_tests)

BOOST_AUTO_TEST_CASE(follows_and_proves_at_the_frontier) {
  FakeChain chain;
  TempDir dir("specie_frontier_follower_a");
  FrontierFollower fol(dir.p, LAG, ReadsFor(chain));

  for (uint32_t c = 1; c <= 20; ++c)
    chain.Extend(c);
  fol.OnConnect();
  BOOST_CHECK_EQUAL(fol.Height(), 14);
  BOOST_CHECK(fol.Healthy());

  MembershipProof p;
  BOOST_REQUIRE(fol.Prove(Commitment(5).data(), p));
  BOOST_CHECK(Fold(p) == specie::ledger::WordFromBytes(chain.roots[14].data()));

  MembershipProof np;
  BOOST_CHECK(!fol.Prove(Commitment(18).data(), np));
}

BOOST_AUTO_TEST_CASE(serves_exactly_the_blocks_at_or_below_the_frontier_at_the_window_edges) {
  FakeChain chain;
  TempDir dir("specie_frontier_follower_edges");
  FrontierFollower fol(dir.p, LAG, ReadsFor(chain));

  for (uint32_t c = 1; c <= static_cast<uint32_t>(LAG); ++c)
    chain.Extend(c);
  fol.OnConnect();
  {
    const auto st = fol.GetStatus();
    BOOST_CHECK(st.healthy);
    BOOST_CHECK_EQUAL(st.height, 0);
    BOOST_CHECK(st.has_root);
    BOOST_CHECK(st.root == chain.roots[0]);
    BOOST_CHECK_EQUAL(st.blocked_at, -1);
    MembershipProof p;
    BOOST_CHECK_MESSAGE(!fol.Prove(Commitment(1).data(), p), "at tip == lag no block is below the frontier yet");
  }

  chain.Extend(LAG + 1);
  fol.OnConnect();
  {
    const auto st = fol.GetStatus();
    BOOST_CHECK_EQUAL(st.height, 1);
    BOOST_CHECK(st.root == chain.roots[1]);
    MembershipProof p;
    BOOST_REQUIRE_MESSAGE(fol.Prove(Commitment(1).data(), p), "block 1 is at the frontier once tip == lag + 1");
    BOOST_CHECK(Fold(p) == specie::ledger::WordFromBytes(chain.roots[1].data()));
    MembershipProof np;
    BOOST_CHECK_MESSAGE(!fol.Prove(Commitment(2).data(), np), "block 2 is still above the frontier");
  }

  for (uint32_t c = LAG + 2; c <= 20; ++c)
    chain.Extend(c);
  fol.OnConnect();
  BOOST_REQUIRE_EQUAL(fol.Height(), 14);
  {
    MembershipProof p;
    BOOST_REQUIRE(fol.Prove(Commitment(14).data(), p));
    BOOST_CHECK(Fold(p) == specie::ledger::WordFromBytes(chain.roots[14].data()));
    MembershipProof np;
    BOOST_CHECK_MESSAGE(!fol.Prove(Commitment(15).data(), np), "the first block above the frontier is withheld");
    const auto st = fol.GetStatus();
    BOOST_CHECK(st.root == chain.roots[14]);
    BOOST_CHECK(fol.Root() == chain.roots[14]);
  }
}

BOOST_AUTO_TEST_CASE(a_missing_block_body_blocks_without_stalling_and_counts_rounds) {
  FakeChain chain;
  TempDir dir("specie_frontier_follower_blocked");
  FrontierFollower fol(dir.p, LAG, ReadsFor(chain));
  for (uint32_t c = 1; c <= 20; ++c)
    chain.Extend(c);
  fol.OnConnect();
  BOOST_REQUIRE_EQUAL(fol.Height(), 14);
  BOOST_REQUIRE_EQUAL(fol.BlockedAt(), -1);

  chain.Extend(21);
  chain.Extend(22);
  chain.hide_placed_height = 15;
  fol.OnConnect();
  BOOST_CHECK(fol.Healthy());
  BOOST_CHECK_EQUAL(fol.Height(), 14);
  BOOST_CHECK_EQUAL(fol.BlockedAt(), 15);
  BOOST_CHECK_EQUAL(fol.BlockedRounds(), 1u);
  fol.OnConnect();
  {
    const auto st = fol.GetStatus();
    BOOST_CHECK(st.healthy);
    BOOST_CHECK_EQUAL(st.height, 14);
    BOOST_CHECK_EQUAL(st.blocked_at, 15);
    BOOST_CHECK_EQUAL(st.blocked_rounds, 2u);
    BOOST_CHECK(st.root == chain.roots[14]);
  }
  MembershipProof p;
  int64_t h = -1;
  BOOST_CHECK(fol.ServeMembership(Commitment(14).data(), p, h) == FrontierFollower::ProofOutcome::Ok);
  BOOST_CHECK_EQUAL(h, 14);

  chain.hide_placed_height = -1;
  fol.OnConnect();
  BOOST_CHECK_EQUAL(fol.Height(), 16);
  BOOST_CHECK_EQUAL(fol.BlockedAt(), -1);
  BOOST_CHECK_EQUAL(fol.BlockedRounds(), 0u);
  BOOST_CHECK(fol.Root() == chain.roots[16]);
}

BOOST_AUTO_TEST_CASE(follows_through_reorg) {
  FakeChain chain;
  TempDir dir("specie_frontier_follower_b");
  FrontierFollower fol(dir.p, LAG, ReadsFor(chain));

  for (uint32_t c = 1; c <= 20; ++c)
    chain.Extend(c);
  fol.OnConnect();
  BOOST_CHECK_EQUAL(fol.Height(), 14);

  chain.RewindTo(10);
  for (uint32_t c = 200; c <= 215; ++c)
    chain.Extend(c);
  fol.OnReorg(10);
  BOOST_CHECK_EQUAL(fol.Height(), 20);
  BOOST_CHECK(fol.Healthy());

  MembershipProof p;
  BOOST_REQUIRE(fol.Prove(Commitment(5).data(), p));
  BOOST_CHECK(Fold(p) == specie::ledger::WordFromBytes(chain.roots[20].data()));
}

BOOST_AUTO_TEST_CASE(reverts_a_checkpointed_frontier_block_after_a_restart) {
  FakeChain chain;
  TempDir dir("specie_frontier_follower_restart");

  {
    FrontierFollower fol(dir.p, LAG, ReadsFor(chain));
    for (uint32_t c = 1; c <= 20; ++c)
      chain.Extend(c);
    fol.OnConnect();
    BOOST_REQUIRE_EQUAL(fol.Height(), 14);
    BOOST_REQUIRE(fol.Healthy());
  }

  FrontierFollower fol(dir.p, LAG, ReadsFor(chain));
  BOOST_REQUIRE_EQUAL(fol.Height(), 14);
  BOOST_REQUIRE(fol.Healthy());

  chain.RewindTo(8);
  for (uint32_t c = 300; c <= 320; ++c)
    chain.Extend(c);
  fol.OnReorg(8);
  BOOST_CHECK_MESSAGE(
      fol.Healthy(),
      "a post-restart reorg reverting a checkpointed frontier block must recover from the durable journals, "
      "not permanently stall");
  const int64_t frontier = chain.tip - LAG;
  BOOST_CHECK_EQUAL(fol.Height(), frontier);

  MembershipProof p;
  BOOST_REQUIRE(fol.Prove(Commitment(5).data(), p));
  BOOST_CHECK(Fold(p) == specie::ledger::WordFromBytes(chain.roots[frontier].data()));
}

BOOST_AUTO_TEST_CASE(reconciles_the_checkpoint_height_crash_window) {
  FakeChain chain;
  TempDir dir("specie_frontier_follower_crashwin");
  {
    FrontierFollower fol(dir.p, LAG, ReadsFor(chain));
    for (uint32_t c = 1; c <= 20; ++c)
      chain.Extend(c);
    fol.OnConnect();
    BOOST_REQUIRE_EQUAL(fol.Height(), 14);
    BOOST_REQUIRE(fol.Healthy());
  }

  {
    std::ofstream f((dir.p / "frontier_height").string(), std::ios::trunc);
    f << "13\n";
  }

  FrontierFollower fol(dir.p, LAG, ReadsFor(chain));
  fol.OnConnect();
  BOOST_CHECK_MESSAGE(
      fol.Healthy(),
      "a crash between the engine checkpoint and the height write must reconcile, not permanently stall");
  BOOST_CHECK_EQUAL(fol.Height(), 14);
  MembershipProof p;
  BOOST_REQUIRE(fol.Prove(Commitment(5).data(), p));
  BOOST_CHECK(Fold(p) == specie::ledger::WordFromBytes(chain.roots[14].data()));
}

BOOST_AUTO_TEST_CASE(rebuilds_when_a_downtime_reorg_abandons_the_engine_branch) {
  FakeChain chain;
  TempDir dir("specie_frontier_follower_rebuild");
  {
    FrontierFollower fol(dir.p, LAG, ReadsFor(chain));
    for (uint32_t c = 1; c <= 20; ++c)
      chain.Extend(c);
    fol.OnConnect();
    BOOST_REQUIRE_EQUAL(fol.Height(), 14);
    BOOST_REQUIRE(fol.Healthy());
  }

  chain.RewindTo(8);
  for (uint32_t c = 500; c <= 519; ++c)
    chain.Extend(c);
  const int64_t frontier = chain.tip - LAG;

  FrontierFollower fol(dir.p, LAG, ReadsFor(chain));
  fol.OnConnect();
  BOOST_CHECK_MESSAGE(fol.Healthy(),
                      "an unreconcilable persisted cursor must trigger a rebuild, not a permanent stall");
  BOOST_CHECK_EQUAL(fol.Height(), frontier);
  MembershipProof p;
  BOOST_REQUIRE(fol.Prove(Commitment(5).data(), p));
  BOOST_CHECK(Fold(p) == specie::ledger::WordFromBytes(chain.roots[frontier].data()));
}

BOOST_AUTO_TEST_CASE(a_missing_cursor_reconciles_against_the_recovered_engine_not_genesis) {
  FakeChain chain;
  TempDir dir("specie_frontier_follower_lostcursor");
  {
    FrontierFollower fol(dir.p, LAG, ReadsFor(chain));
    for (uint32_t c = 1; c <= 20; ++c)
      chain.Extend(c);
    fol.OnConnect();
    BOOST_REQUIRE_EQUAL(fol.Height(), 14);
    BOOST_REQUIRE(fol.Healthy());
  }

  sfs::remove(dir.p / "frontier_height");

  FrontierFollower fol(dir.p, LAG, ReadsFor(chain));
  fol.OnConnect();
  BOOST_CHECK_MESSAGE(
      fol.Healthy(),
      "a missing/zero cursor with a non-genesis engine must reconcile against the engine, not replay from "
      "genesis and stall");
  BOOST_CHECK_EQUAL(fol.Height(), 14);
  MembershipProof p;
  BOOST_REQUIRE(fol.Prove(Commitment(5).data(), p));
  BOOST_CHECK(Fold(p) == specie::ledger::WordFromBytes(chain.roots[14].data()));
}

BOOST_AUTO_TEST_CASE(a_legacy_height_only_checkpoint_resolves_its_hash_then_reverts_a_reorg) {
  FakeChain chain;
  TempDir dir("specie_frontier_follower_legacy");
  {
    FrontierFollower fol(dir.p, LAG, ReadsFor(chain));
    for (uint32_t c = 1; c <= 20; ++c)
      chain.Extend(c);
    fol.OnConnect();
    BOOST_REQUIRE_EQUAL(fol.Height(), 14);
    BOOST_REQUIRE(fol.Healthy());
  }

  {
    std::ofstream f((dir.p / "frontier_height").string(), std::ios::trunc);
    f << "14\n";
  }

  FrontierFollower fol(dir.p, LAG, ReadsFor(chain));
  fol.OnConnect();
  BOOST_REQUIRE(fol.Healthy());
  BOOST_REQUIRE_EQUAL(fol.Height(), 14);

  chain.RewindTo(8);
  for (uint32_t c = 500; c <= 519; ++c)
    chain.Extend(c);
  const int64_t frontier = chain.tip - LAG;
  fol.OnReorg(8);
  BOOST_CHECK_MESSAGE(
      fol.Healthy(),
      "a legacy null cursor must be resolved during reconciliation so a later reorg reverts, not stalls");
  BOOST_CHECK_EQUAL(fol.Height(), frontier);
  MembershipProof p;
  BOOST_REQUIRE(fol.Prove(Commitment(5).data(), p));
  BOOST_CHECK(Fold(p) == specie::ledger::WordFromBytes(chain.roots[frontier].data()));
}

BOOST_AUTO_TEST_CASE(a_stalled_follower_reports_cannot_serve_not_coin_absent) {
  FakeChain chain;
  TempDir dir("specie_frontier_follower_stall_masking");
  FrontierFollower fol(dir.p, LAG, ReadsFor(chain));

  for (uint32_t c = 1; c <= 20; ++c)
    chain.Extend(c);
  fol.OnConnect();
  BOOST_REQUIRE_EQUAL(fol.Height(), 14);
  BOOST_REQUIRE(fol.Healthy());

  {
    MembershipProof live;
    int64_t h = -1;
    BOOST_REQUIRE(fol.ServeMembership(Commitment(5).data(), live, h) == FrontierFollower::ProofOutcome::Ok);
    BOOST_CHECK(live.present);
    BOOST_CHECK_EQUAL(h, 14);
    MembershipProof absent;
    int64_t h2 = -1;
    BOOST_REQUIRE(fol.ServeMembership(Commitment(999).data(), absent, h2) == FrontierFollower::ProofOutcome::Ok);
    BOOST_CHECK(!absent.present);
    BOOST_CHECK_EQUAL(h2, 14);
  }

  chain.Extend(21);
  Word bogus = chain.roots.at(15);
  bogus[0] ^= 0xFF;
  chain.roots[15] = bogus;
  fol.OnConnect();
  BOOST_REQUIRE_MESSAGE(!fol.Healthy(), "the corrupted-root drive must latch Stalled");

  MembershipProof p5;
  int64_t hh5 = 14;
  BOOST_CHECK_MESSAGE(
      fol.ServeMembership(Commitment(5).data(), p5, hh5) == FrontierFollower::ProofOutcome::Stalled,
      "a stalled follower must report Stalled for a previously-live coin, not mask it as present:false");
  MembershipProof p999;
  int64_t hh9 = 14;
  BOOST_CHECK_MESSAGE(
      fol.ServeMembership(Commitment(999).data(), p999, hh9) == FrontierFollower::ProofOutcome::Stalled,
      "a stalled follower must report Stalled for an absent coin, not the indistinguishable present:false");
}

BOOST_AUTO_TEST_CASE(a_failed_revert_read_stalls_the_follower_and_refuses_service) {
  FakeChain chain;
  TempDir dir("specie_frontier_follower_revertfail");
  FrontierFollower fol(dir.p, LAG, ReadsFor(chain));

  for (uint32_t c = 1; c <= 20; ++c)
    chain.Extend(c);
  fol.OnConnect();
  BOOST_REQUIRE_EQUAL(fol.Height(), 14);
  BOOST_REQUIRE(fol.Healthy());
  {
    MembershipProof p;
    int64_t h = -1;
    BOOST_REQUIRE(fol.ServeMembership(Commitment(5).data(), p, h) == FrontierFollower::ProofOutcome::Ok);
    BOOST_REQUIRE(p.present);
  }

  chain.RewindTo(8);
  for (uint32_t c = 300; c <= 320; ++c)
    chain.Extend(c);
  chain.fail_revert_journal = true;
  fol.OnReorg(8);
  BOOST_CHECK_MESSAGE(!fol.Healthy(),
                      "a revert read that comes back absent must latch Stalled (RevertOne's !GetRevertJournal branch)");

  MembershipProof p5;
  int64_t h5 = 14;
  BOOST_CHECK_MESSAGE(
      fol.ServeMembership(Commitment(5).data(), p5, h5) == FrontierFollower::ProofOutcome::Stalled,
      "a stall from a failed revert read must make serving REFUSE (Stalled), not mask it as coin-absent");
}

BOOST_AUTO_TEST_CASE(a_failed_parent_read_after_mutation_stalls_the_follower_and_refuses_service) {
  FakeChain chain;
  TempDir dir("specie_frontier_follower_parentfail");
  FrontierFollower fol(dir.p, LAG, ReadsFor(chain));

  for (uint32_t c = 1; c <= 20; ++c)
    chain.Extend(c);
  fol.OnConnect();
  BOOST_REQUIRE_EQUAL(fol.Height(), 14);
  BOOST_REQUIRE(fol.Healthy());
  {
    MembershipProof p;
    int64_t h = -1;
    BOOST_REQUIRE(fol.ServeMembership(Commitment(5).data(), p, h) == FrontierFollower::ProofOutcome::Ok);
    BOOST_REQUIRE(p.present);
  }

  chain.RewindTo(8);
  for (uint32_t c = 300; c <= 320; ++c)
    chain.Extend(c);
  chain.fail_parent_hash = true;
  fol.OnReorg(8);
  BOOST_CHECK_MESSAGE(
      !fol.Healthy(),
      "a parent-read that comes back absent AFTER RevertPlaced mutated the engine must latch Stalled "
      "(RevertOne's !GetParentHash branch) — not leave health Ok with a half-reverted engine + unmoved cursor");

  MembershipProof live;
  int64_t hl = 14;
  BOOST_CHECK_MESSAGE(fol.ServeMembership(Commitment(5).data(), live, hl) == FrontierFollower::ProofOutcome::Stalled,
                      "stalled by a parent-read fault -> a previously-live coin reports Stalled, not present:false");
  MembershipProof absent;
  int64_t ha = 14;
  BOOST_CHECK_MESSAGE(
      fol.ServeMembership(Commitment(999).data(), absent, ha) == FrontierFollower::ProofOutcome::Stalled,
      "stalled by a parent-read fault -> a never-inserted coin reports Stalled too, not the indistinguishable "
      "present:false");
}

BOOST_AUTO_TEST_CASE(a_failed_open_trailing_engine_is_contained_unavailable_and_never_throws) {
  FakeChain chain;
  for (uint32_t c = 1; c <= 20; ++c)
    chain.Extend(c);

  TempDir dir("specie_frontier_follower_failopen");
  {
    std::ofstream f(dir.p.string(), std::ios::trunc);
    f << "not a directory\n";
  }

  FrontierFollower fol(dir.p, LAG, ReadsFor(chain));
  BOOST_CHECK_MESSAGE(!fol.Healthy(),
                      "a follower whose durable engine failed to open must report healthy:false BEFORE any drive, "
                      "not masquerade as a healthy genesis follower");

  BOOST_CHECK_NO_THROW(fol.OnConnect());
  BOOST_CHECK_NO_THROW(fol.OnReorg(8));
  BOOST_CHECK(!fol.Healthy());

  MembershipProof p;
  int64_t h = -1;
  BOOST_CHECK(fol.ServeMembership(Commitment(5).data(), p, h) == FrontierFollower::ProofOutcome::Stalled);
  BOOST_CHECK(!fol.Prove(Commitment(5).data(), p));
}

BOOST_AUTO_TEST_CASE(a_throw_during_a_drive_is_contained_status_stays_readable) {
  FakeChain chain;
  OpenFaultEnv env;
  TempDir dir("specie_frontier_follower_drivethrow");

  {
    FrontierFollower fol(dir.p, LAG, ReadsFor(chain), &env);
    for (uint32_t c = 1; c <= 20; ++c)
      chain.Extend(c);
    fol.OnConnect();
    BOOST_REQUIRE_EQUAL(fol.Height(), 14);
    BOOST_REQUIRE(fol.Healthy());
  }

  chain.RewindTo(8);
  for (uint32_t c = 500; c <= 519; ++c)
    chain.Extend(c);

  FrontierFollower fol(dir.p, LAG, ReadsFor(chain), &env);
  BOOST_REQUIRE_MESSAGE(fol.Healthy(), "the reconstructed follower must be initially available (engine opened)");

  env.ArmOpenFault(true);
  BOOST_CHECK_NO_THROW(fol.OnConnect());
  env.ArmOpenFault(false);

  BOOST_CHECK(!fol.Healthy());
  const auto st = fol.GetStatus();
  BOOST_CHECK(!st.healthy);
  BOOST_CHECK(!st.has_root);
  BOOST_CHECK_NO_THROW((void)fol.Height());
  BOOST_CHECK_NO_THROW((void)fol.BlockedAt());
  BOOST_CHECK_NO_THROW((void)fol.BlockedRounds());
  MembershipProof p;
  int64_t h = -1;
  BOOST_CHECK(fol.ServeMembership(Commitment(5).data(), p, h) == FrontierFollower::ProofOutcome::Stalled);
}

BOOST_AUTO_TEST_CASE(restart_with_tip_below_checkpoint_rebuilds_onto_active_chain) {
  FakeChain chain;
  TempDir dir("specie_frontier_follower_tip_below_ckpt");
  {
    FrontierFollower fol(dir.p, LAG, ReadsFor(chain));
    for (uint32_t c = 1; c <= 25; ++c)
      chain.Extend(c);
    fol.OnConnect();
    BOOST_REQUIRE_EQUAL(fol.Height(), 19);
    BOOST_REQUIRE(fol.Healthy());
    MembershipProof p15;
    int64_t h15 = -1;
    BOOST_REQUIRE(fol.ServeMembership(Commitment(15).data(), p15, h15) == FrontierFollower::ProofOutcome::Ok);
    BOOST_REQUIRE(p15.present);
  }

  // Rewind the chain below the persisted checkpoint (19) before restarting the follower.
  chain.RewindTo(12);
  FrontierFollower fol(dir.p, LAG, ReadsFor(chain));
  fol.OnConnect();

  const auto st = fol.GetStatus();
  BOOST_CHECK(st.healthy);
  BOOST_CHECK_EQUAL(st.height, 6);
  BOOST_CHECK(st.has_root);
  BOOST_CHECK(st.root == chain.roots[6]);

  MembershipProof p5;
  int64_t h5 = -1;
  BOOST_REQUIRE(fol.ServeMembership(Commitment(5).data(), p5, h5) == FrontierFollower::ProofOutcome::Ok);
  BOOST_CHECK(p5.present);
  BOOST_CHECK_EQUAL(h5, 6);
  BOOST_CHECK(Fold(p5) == specie::ledger::WordFromBytes(chain.roots[6].data()));

  MembershipProof p15;
  int64_t h15 = -1;
  BOOST_REQUIRE(fol.ServeMembership(Commitment(15).data(), p15, h15) == FrontierFollower::ProofOutcome::Ok);
  BOOST_CHECK_MESSAGE(!p15.present, "invalidated-branch coin must not be served after restart below checkpoint");
  BOOST_CHECK_EQUAL(h15, 6);
}

BOOST_AUTO_TEST_SUITE_END()
