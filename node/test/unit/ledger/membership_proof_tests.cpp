// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Byte-exactness tests for CoinState::Prove and ProveIndex, which emit membership proofs.
// A proof is the leaf-to-root sibling path in the index-keyed coin tree. The tests fold each path as a
// light client would, using the consensus hash h2, and require the result to equal the state root, so
// the node-side path extraction matches the proven root. Covered: present and empty slots, an empty
// tree, absent and spent commitments, duplicate commitments, recycled indices, revert, and tampered
// proofs (wrong sibling, wrong or reordered siblings, wrong index, wrong leaf, wrong root), none of
// which may fold to the root. Slot indices are pinned. Runs on the durable engine.
#include <ledger/coin_state.hpp>
#include <ledger/word_codec.h>
#include <consensus/state_tree.hpp>
#include "util/placed_record.hpp"

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <filesystem>
#include <utility>
#include <vector>

using specie::ledger::CoinState;
using specie::ledger::CoinStateStatus;
using specie::ledger::MembershipProof;
using specie::ledger::Word;
using specie_core::W12;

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
  std::vector<uint8_t> e;
  const uint32_t n = 1;
  e.push_back(n & 0xFF);
  e.push_back((n >> 8) & 0xFF);
  e.push_back((n >> 16) & 0xFF);
  e.push_back((n >> 24) & 0xFF);
  e.push_back(tag);
  e.insert(e.end(), c.begin(), c.end());
  return e;
}
std::vector<uint8_t> InsertEffects(const Word& c) {
  return OneOp(c, 0x00);
}
std::vector<uint8_t> DeleteEffects(const Word& c) {
  return OneOp(c, 0x01);
}

CoinStateStatus ApplySeed(CoinState& cs, std::span<const uint8_t> eff, Word& r) {
  std::vector<uint8_t> rec;
  return specie::testutil::ApplyEffectsAsPlaced(cs, eff, r, rec) ? CoinStateStatus::OK : CoinStateStatus::REJECTED;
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
  explicit TempDir(const char* tag) : p(sfs::temp_directory_path() / tag) { sfs::remove_all(p); }
  ~TempDir() {
    std::error_code ec;
    sfs::remove_all(p, ec);
  }
};

}

BOOST_AUTO_TEST_SUITE(membership_proof_tests)

BOOST_AUTO_TEST_CASE(prove_folds_to_root) {
  TempDir dir("specie_memproof_fold");
  CoinState cs(dir.p, 30);

  std::vector<Word> coins;
  for (uint32_t i = 1; i <= 40; ++i) {
    Word c = Commitment(i);
    Word r{};
    BOOST_REQUIRE(ApplySeed(cs, InsertEffects(c), r) == CoinStateStatus::OK);
    coins.push_back(c);
  }
  cs.Checkpoint();
  const W12 root = specie::ledger::WordFromBytes(cs.Root().data());

  for (size_t i = 0; i < coins.size(); ++i) {
    const Word& c = coins[i];
    MembershipProof p;
    BOOST_REQUIRE(cs.Prove(c.data(), p));
    BOOST_CHECK(p.present);
    BOOST_CHECK_EQUAL(p.index, i);
    BOOST_CHECK_EQUAL(p.siblings.size(), 30u);
    BOOST_CHECK(p.leaf == c);
    BOOST_CHECK(Fold(p) == root);
  }
}

BOOST_AUTO_TEST_CASE(prove_index_present_matches_prove) {
  TempDir dir("specie_memproof_pidx_present");
  CoinState cs(dir.p, 30);
  std::vector<Word> coins;
  for (uint32_t i = 1; i <= 40; ++i) {
    Word c = Commitment(i), r{};
    BOOST_REQUIRE(ApplySeed(cs, InsertEffects(c), r) == CoinStateStatus::OK);
    coins.push_back(c);
  }
  const W12 root = specie::ledger::WordFromBytes(cs.Root().data());
  for (const Word& c : coins) {
    MembershipProof byc;
    BOOST_REQUIRE(cs.Prove(c.data(), byc));
    MembershipProof byi;
    BOOST_REQUIRE(cs.ProveIndex(byc.index, byi));
    BOOST_CHECK(byi.present);
    BOOST_CHECK_EQUAL(byi.index, byc.index);
    BOOST_CHECK(byi.leaf == byc.leaf);
    BOOST_CHECK(byi.siblings == byc.siblings);
    BOOST_CHECK(Fold(byi) == root);
  }
}

BOOST_AUTO_TEST_CASE(prove_index_empty_folds_to_root) {
  TempDir dir("specie_memproof_pidx_empty");
  CoinState cs(dir.p, 30);
  const uint32_t N = 40;
  for (uint32_t i = 1; i <= N; ++i) {
    Word c = Commitment(i), r{};
    BOOST_REQUIRE(ApplySeed(cs, InsertEffects(c), r) == CoinStateStatus::OK);
  }
  const Word empty_leaf{};
  const W12 root = specie::ledger::WordFromBytes(cs.Root().data());

  for (uint64_t idx :
       {uint64_t{N}, uint64_t{N + 1}, uint64_t{N + 7}, uint64_t{1} << 10, uint64_t{1} << 20, (uint64_t{1} << 29) - 1}) {
    MembershipProof p;
    BOOST_CHECK_MESSAGE(!cs.ProveIndex(idx, p), "index " << idx << " must be empty");
    BOOST_CHECK(!p.present);
    BOOST_CHECK(p.leaf == empty_leaf);
    BOOST_REQUIRE_EQUAL(p.siblings.size(), 30u);
    BOOST_CHECK_MESSAGE(Fold(p) == root, "empty-slot path at index " << idx << " must fold to Root()");
  }
}

BOOST_AUTO_TEST_CASE(prove_index_empty_tree) {
  TempDir dir("specie_memproof_pidx_emptytree");
  CoinState cs(dir.p, 30);
  const W12 root = specie::ledger::WordFromBytes(cs.Root().data());
  for (uint64_t idx : {uint64_t{0}, uint64_t{5}, uint64_t{1} << 15}) {
    MembershipProof p;
    BOOST_CHECK(!cs.ProveIndex(idx, p));
    BOOST_CHECK(!p.present);
    BOOST_CHECK_EQUAL(p.siblings.size(), 30u);
    BOOST_CHECK(Fold(p) == root);
  }
}

BOOST_AUTO_TEST_CASE(absent_commitment_is_not_present) {
  TempDir dir("specie_memproof_absent");
  CoinState cs(dir.p, 30);
  Word r{};
  BOOST_REQUIRE(ApplySeed(cs, InsertEffects(Commitment(1)), r) == CoinStateStatus::OK);

  MembershipProof p;
  BOOST_CHECK(!cs.Prove(Commitment(999).data(), p));
  BOOST_CHECK(!p.present);
  BOOST_CHECK(p.siblings.empty());
}

BOOST_AUTO_TEST_CASE(spent_coin_drops_out) {
  TempDir dir("specie_memproof_spend");
  CoinState cs(dir.p, 30);
  for (uint32_t i = 1; i <= 5; ++i) {
    Word r{};
    BOOST_REQUIRE(ApplySeed(cs, InsertEffects(Commitment(i)), r) == CoinStateStatus::OK);
  }
  Word r{};
  BOOST_REQUIRE(ApplySeed(cs, DeleteEffects(Commitment(3)), r) == CoinStateStatus::OK);
  cs.Checkpoint();
  const W12 root = specie::ledger::WordFromBytes(cs.Root().data());

  MembershipProof gone;
  BOOST_CHECK(!cs.Prove(Commitment(3).data(), gone));
  BOOST_CHECK(!gone.present);

  MembershipProof slot;
  BOOST_CHECK(!cs.ProveIndex(2, slot));
  BOOST_CHECK(!slot.present);
  BOOST_CHECK(slot.leaf == Word{});
  BOOST_CHECK_MESSAGE(Fold(slot) == root, "the spent slot proves empty against the post-spend root");

  MembershipProof live;
  BOOST_REQUIRE(cs.Prove(Commitment(1).data(), live));
  BOOST_CHECK(Fold(live) == root);
}

BOOST_AUTO_TEST_CASE(multimap_commitment_proves) {
  TempDir dir("specie_memproof_multimap");
  CoinState cs(dir.p, 30);
  const Word dup = Commitment(7);
  Word r{};
  BOOST_REQUIRE(ApplySeed(cs, InsertEffects(dup), r) == CoinStateStatus::OK);
  BOOST_REQUIRE(ApplySeed(cs, InsertEffects(dup), r) == CoinStateStatus::OK);
  BOOST_REQUIRE(ApplySeed(cs, InsertEffects(Commitment(8)), r) == CoinStateStatus::OK);
  cs.Checkpoint();
  const W12 root = specie::ledger::WordFromBytes(cs.Root().data());

  MembershipProof p;
  BOOST_REQUIRE(cs.Prove(dup.data(), p));
  BOOST_CHECK(p.leaf == dup);
  BOOST_CHECK(p.index == 0 || p.index == 1);
  BOOST_CHECK(Fold(p) == root);
  for (uint64_t idx : {uint64_t{0}, uint64_t{1}}) {
    MembershipProof q;
    BOOST_REQUIRE_MESSAGE(cs.ProveIndex(idx, q), "both equal-commitment slots are present, slot " << idx);
    BOOST_CHECK(q.leaf == dup);
    BOOST_CHECK(Fold(q) == root);
  }
}

BOOST_AUTO_TEST_CASE(tampered_proof_does_not_fold) {
  TempDir dir("specie_memproof_tamper");
  CoinState cs(dir.p, 30);
  for (uint32_t i = 1; i <= 12; ++i) {
    Word r{};
    BOOST_REQUIRE(ApplySeed(cs, InsertEffects(Commitment(i)), r) == CoinStateStatus::OK);
  }
  cs.Checkpoint();
  const W12 root = specie::ledger::WordFromBytes(cs.Root().data());

  MembershipProof good;
  BOOST_REQUIRE(cs.Prove(Commitment(5).data(), good));
  BOOST_REQUIRE(Fold(good) == root);
  BOOST_REQUIRE_EQUAL(good.index, 4u);
  BOOST_CHECK_MESSAGE(good.siblings[0] == Commitment(6), "the level-0 sibling of slot 4 is the leaf in slot 5");

  MembershipProof t1 = good;
  t1.siblings[0][0] ^= 0xFF;
  BOOST_CHECK(Fold(t1) != root);
  MembershipProof t2 = good;
  t2.siblings[29][7] ^= 0x01;
  BOOST_CHECK(Fold(t2) != root);
  MembershipProof t3 = good;
  t3.index ^= 1u;
  BOOST_CHECK(Fold(t3) != root);
  MembershipProof t4 = good;
  t4.leaf = Commitment(6);
  BOOST_CHECK(Fold(t4) != root);
  MembershipProof f = good;
  f.leaf = Commitment(6);
  BOOST_CHECK(Fold(f) != root);
  MembershipProof t5 = good;
  t5.index ^= uint64_t{1} << 20;
  BOOST_CHECK_MESSAGE(Fold(t5) != root, "a high index bit flipped does not fold to the root");
  MembershipProof t6 = good;
  std::swap(t6.siblings[0], t6.siblings[1]);
  BOOST_CHECK_MESSAGE(Fold(t6) != root, "siblings out of order do not fold to the root");
  MembershipProof good6;
  BOOST_REQUIRE(cs.Prove(Commitment(6).data(), good6));
  BOOST_CHECK(Fold(good6) == root);
  BOOST_CHECK_MESSAGE(good6.siblings[0] == Commitment(5), "the level-0 sibling of slot 5 is the leaf in slot 4");

  // Wrong root: the proof does not verify against a later root of the same tree.
  Word r{};
  BOOST_REQUIRE(ApplySeed(cs, InsertEffects(Commitment(13)), r) == CoinStateStatus::OK);
  const W12 later = specie::ledger::WordFromBytes(cs.Root().data());
  BOOST_REQUIRE(later != root);
  BOOST_CHECK_MESSAGE(Fold(good) != later, "a proof against the older root does not verify against the newer root");
  MembershipProof fresh;
  BOOST_REQUIRE(cs.Prove(Commitment(5).data(), fresh));
  BOOST_CHECK(Fold(fresh) == later);
}

BOOST_AUTO_TEST_CASE(edge_and_recycled_indices) {
  {
    TempDir dir("specie_memproof_single");
    CoinState cs(dir.p, 30);
    Word r{};
    BOOST_REQUIRE(ApplySeed(cs, InsertEffects(Commitment(1)), r) == CoinStateStatus::OK);
    cs.Checkpoint();
    MembershipProof p;
    BOOST_REQUIRE(cs.Prove(Commitment(1).data(), p));
    BOOST_CHECK_EQUAL(p.index, 0u);
    BOOST_CHECK(Fold(p) == specie::ledger::WordFromBytes(cs.Root().data()));
  }
  {
    TempDir dir("specie_memproof_recycle");
    CoinState cs(dir.p, 30);
    for (uint32_t i = 1; i <= 3; ++i) {
      Word r{};
      BOOST_REQUIRE(ApplySeed(cs, InsertEffects(Commitment(i)), r) == CoinStateStatus::OK);
    }
    cs.Checkpoint();
    Word r{};
    BOOST_REQUIRE(ApplySeed(cs, DeleteEffects(Commitment(2)), r) == CoinStateStatus::OK);
    cs.Checkpoint();
    BOOST_REQUIRE(ApplySeed(cs, InsertEffects(Commitment(99)), r) == CoinStateStatus::OK);
    cs.Checkpoint();
    MembershipProof p;
    BOOST_REQUIRE(cs.Prove(Commitment(99).data(), p));
    BOOST_CHECK_MESSAGE(p.index == 1u, "the freed slot 1 is recycled for the next create, got " << p.index);
    BOOST_CHECK(Fold(p) == specie::ledger::WordFromBytes(cs.Root().data()));
  }
}

BOOST_AUTO_TEST_CASE(prove_consistent_after_revert) {
  TempDir dir("specie_memproof_revert");
  CoinState cs(dir.p, 30);
  std::vector<uint8_t> rec3;
  Word root_after_2{};
  for (uint32_t i = 1; i <= 3; ++i) {
    Word r{};
    std::vector<uint8_t> rec;
    BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(cs, InsertEffects(Commitment(i)), r, rec));
    if (i == 2)
      root_after_2 = r;
    if (i == 3)
      rec3 = rec;
  }
  Word r{};
  BOOST_REQUIRE(cs.RevertPlaced(rec3, r) == CoinStateStatus::OK);
  BOOST_CHECK_MESSAGE(r == root_after_2 && cs.Root() == root_after_2, "revert restores the root before block 3");
  const W12 root = specie::ledger::WordFromBytes(cs.Root().data());
  MembershipProof slot2;
  BOOST_CHECK(!cs.ProveIndex(2, slot2));
  BOOST_CHECK_MESSAGE(Fold(slot2) == root, "the reverted slot proves empty against the restored root");

  MembershipProof gone;
  BOOST_CHECK(!cs.Prove(Commitment(3).data(), gone));
  MembershipProof live;
  BOOST_REQUIRE(cs.Prove(Commitment(1).data(), live));
  BOOST_CHECK(Fold(live) == root);
}

BOOST_AUTO_TEST_SUITE_END()
