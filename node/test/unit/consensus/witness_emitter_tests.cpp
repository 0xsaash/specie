// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the witness emitter, which builds a block bundle's state-witness stream from the block's
// effects buffer, given a view of the coin state before the block (R_{H-1}).
// Every emitted witness path is folded independently with the vendored two-to-one hash and must
// reproduce the view's authoritative Root(), so the check is not circular against the prover's output.
// Also covers ring slots, bridge register/lock/release witnesses (registry paths, nullifier splices,
// previous-opening predecessors), bundle assembly, and the typed failure statuses for malformed or
// absent inputs.

#include <consensus/fold/witness_emitter.hpp>
#include <chainstate/block_transition.hpp>
#include <consensus/consensus_constants.h>
#include <ledger/coin_state.hpp>
#include "util/placed_record.hpp"
#include <ledger/word_codec.h>
#include <consensus/ring.hpp>
#include <consensus/state_tree.hpp>
#include <consensus/registry_tree.hpp>
#include <consensus/nullifier_tree.hpp>
#include <array>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <filesystem>
#include <string>
#include <unistd.h>
#include <vector>

using namespace specie::consensus::fold;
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

std::vector<uint8_t> Effects(const std::vector<std::pair<uint8_t, Word>>& ops) {
  std::vector<uint8_t> e;
  const uint32_t n = static_cast<uint32_t>(ops.size());
  e.push_back(n & 0xFF);
  e.push_back((n >> 8) & 0xFF);
  e.push_back((n >> 16) & 0xFF);
  e.push_back((n >> 24) & 0xFF);
  for (const auto& [tag, c] : ops) {
    e.push_back(tag);
    e.insert(e.end(), c.begin(), c.end());
  }
  return e;
}

EmitStatus EmitRealOnly(const specie::ledger::ICoinState& vw,
                        std::span<const uint8_t> eff,
                        std::vector<StateWitness>& out) {
  const uint32_t count =
      eff.size() >= 4 ? (uint32_t(eff[0]) | uint32_t(eff[1]) << 8 | uint32_t(eff[2]) << 16 | uint32_t(eff[3]) << 24)
                      : 0;
  return BuildStateWitnesses(vw, eff, 0, count, out);
}

W12 Fold(const StateWitness& s) {
  W12 cur = specie::ledger::WordFromBytes(s.leaf.data());
  for (size_t l = 0; l < s.siblings.size(); ++l) {
    const W12 sib = specie::ledger::WordFromBytes(s.siblings[l].data());
    cur = ((s.index >> l) & 1u) ? specie_core::h2(sib, cur) : specie_core::h2(cur, sib);
  }
  return cur;
}

W12 RingFold(const RingSlot& rs) {
  W12 cur = specie::ledger::WordFromBytes(rs.leaf_old.data());
  uint32_t idx = rs.index;
  for (const Word& sib : rs.siblings) {
    const W12 s = specie::ledger::WordFromBytes(sib.data());
    cur = (idx & 1u) ? specie_core::h2(s, cur) : specie_core::h2(cur, s);
    idx >>= 1;
  }
  return cur;
}

specie_core::W12 CbLeaf(uint64_t amount, uint8_t owner_seed, uint8_t salt_seed) {
  Word owner{}, salt{}, c{};
  owner[0] = owner_seed;
  salt[0] = salt_seed;
  BOOST_REQUIRE(specie::tx::Commitment(amount, owner, salt, c));
  return specie::ledger::WordFromBytes(c.data());
}

// The pid suffix keeps concurrent test processes out of each other's directories.
struct TempDir {
  sfs::path p;
  explicit TempDir(const std::string& tag) : p(sfs::temp_directory_path() / (tag + "_" + std::to_string(::getpid()))) {
    sfs::remove_all(p);
  }
  ~TempDir() {
    std::error_code ec;
    sfs::remove_all(p, ec);
  }
};

void SeedCoins(CoinState& view, uint32_t n) {
  std::vector<std::pair<uint8_t, Word>> ins;
  for (uint32_t i = 1; i <= n; ++i)
    ins.push_back({0, Commitment(i)});
  Word root;
  std::vector<uint8_t> rec;
  BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(view, Effects(ins), root, rec));
}

}

BOOST_AUTO_TEST_SUITE(witness_emitter)

BOOST_AUTO_TEST_CASE(delete_witnesses_fold_to_view_root) {
  TempDir dir("specie_witemit_fold");
  CoinState view(dir.p);
  SeedCoins(view, 6);
  const W12 root = specie::ledger::WordFromBytes(view.Root().data());

  const std::vector<std::pair<uint8_t, Word>> dels = {{1, Commitment(4)},
                                                      {1, Commitment(1)},
                                                      {1, Commitment(6)},
                                                      {1, Commitment(3)}};
  std::vector<StateWitness> out;
  BOOST_REQUIRE(EmitRealOnly(view, Effects(dels), out) == EmitStatus::Ok);
  BOOST_REQUIRE_EQUAL(out.size(), dels.size());

  for (const StateWitness& s : out) {
    BOOST_CHECK_EQUAL(s.op_tag, 1);
    BOOST_CHECK_EQUAL(s.siblings.size(), size_t{specie::consensus::TREE_DEPTH});
    BOOST_CHECK_MESSAGE(Fold(s) == root, "emitted delete path must fold to the view root at index " << s.index);
  }
}

BOOST_AUTO_TEST_CASE(emitter_honors_the_supplied_view) {
  TempDir d1("specie_witemit_v1"), d2("specie_witemit_v2");
  CoinState v1(d1.p);
  SeedCoins(v1, 3);
  CoinState v2(d2.p);
  SeedCoins(v2, 5);
  BOOST_REQUIRE(v1.Root() != v2.Root());

  const auto dels = std::vector<std::pair<uint8_t, Word>>{{1, Commitment(2)}};
  std::vector<StateWitness> o1, o2;
  BOOST_REQUIRE(EmitRealOnly(v1, Effects(dels), o1) == EmitStatus::Ok);
  BOOST_REQUIRE(EmitRealOnly(v2, Effects(dels), o2) == EmitStatus::Ok);
  BOOST_CHECK(Fold(o1[0]) == specie::ledger::WordFromBytes(v1.Root().data()));
  BOOST_CHECK(Fold(o2[0]) == specie::ledger::WordFromBytes(v2.Root().data()));
}

BOOST_AUTO_TEST_CASE(inserts_only_fold_to_view_root) {
  TempDir dir("specie_witemit_ins_only");
  CoinState view(dir.p);
  SeedCoins(view, 5);
  const W12 root = specie::ledger::WordFromBytes(view.Root().data());
  const Word empty_leaf{};

  const auto ops = std::vector<std::pair<uint8_t, Word>>{{0, Commitment(90)}, {0, Commitment(91)}};
  std::vector<StateWitness> out;
  BOOST_REQUIRE(EmitRealOnly(view, Effects(ops), out) == EmitStatus::Ok);
  BOOST_REQUIRE_EQUAL(out.size(), 2u);
  BOOST_CHECK_EQUAL(out[0].index, 5u);
  BOOST_CHECK_EQUAL(out[1].index, 6u);
  for (const StateWitness& s : out) {
    BOOST_CHECK_EQUAL(s.op_tag, 0);
    BOOST_CHECK(s.leaf == empty_leaf);
    BOOST_CHECK_EQUAL(s.siblings.size(), size_t{specie::consensus::TREE_DEPTH});
    BOOST_CHECK_MESSAGE(Fold(s) == root, "insert empty-slot path must fold to the view root at index " << s.index);
  }
}

BOOST_AUTO_TEST_CASE(mixed_insert_delete_fold_to_view_root) {
  TempDir dir("specie_witemit_mixed");
  CoinState view(dir.p);
  SeedCoins(view, 4);
  const W12 root = specie::ledger::WordFromBytes(view.Root().data());

  const auto ops = std::vector<std::pair<uint8_t, Word>>{{0, Commitment(99)},
                                                         {1, Commitment(2)},
                                                         {0, Commitment(100)},
                                                         {1, Commitment(1)}};
  std::vector<StateWitness> out;
  BOOST_REQUIRE(EmitRealOnly(view, Effects(ops), out) == EmitStatus::Ok);
  BOOST_REQUIRE_EQUAL(out.size(), 4u);

  MembershipProof p1, p2;
  BOOST_REQUIRE(view.Prove(Commitment(1).data(), p1));
  BOOST_REQUIRE(view.Prove(Commitment(2).data(), p2));
  for (const StateWitness& s : out) {
    BOOST_CHECK_MESSAGE(Fold(s) == root, "every path folds to the one view root, index " << s.index);
    if (s.op_tag == 0) {
      BOOST_CHECK(s.index != p1.index);
      BOOST_CHECK(s.index != p2.index);
    }
  }
  BOOST_CHECK_EQUAL(out[0].index, 4u);
  BOOST_CHECK_EQUAL(out[2].index, 5u);
}

BOOST_AUTO_TEST_CASE(deferred_free_create_gets_fresh_not_spent_slot) {
  TempDir dir("specie_witemit_deferred");
  CoinState view(dir.p);
  SeedCoins(view, 4);
  std::vector<uint64_t> ids;
  BOOST_REQUIRE(view.PeekCreates(1, ids));
  BOOST_REQUIRE_EQUAL(ids.size(), 1u);
  BOOST_CHECK_EQUAL(ids[0], 4u);

  const auto ops = std::vector<std::pair<uint8_t, Word>>{{1, Commitment(1)}, {0, Commitment(99)}};
  std::vector<StateWitness> out;
  BOOST_REQUIRE(EmitRealOnly(view, Effects(ops), out) == EmitStatus::Ok);
  BOOST_REQUIRE_EQUAL(out.size(), 2u);
  BOOST_CHECK_EQUAL(out[1].op_tag, 0);
  BOOST_CHECK_EQUAL(out[1].index, 4u);
}

BOOST_AUTO_TEST_CASE(pre_block_recycle_create_gets_freed_slot) {
  TempDir dir("specie_witemit_recycle");
  CoinState view(dir.p);
  SeedCoins(view, 4);
  Word r{};
  std::vector<uint8_t> rec;
  BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(view, Effects({{1, Commitment(1)}}), r, rec));
  BOOST_REQUIRE(view.Checkpoint() == CoinStateStatus::OK);
  std::vector<uint64_t> ids;
  BOOST_REQUIRE(view.PeekCreates(1, ids));
  BOOST_CHECK_EQUAL(ids[0], 0u);
}

BOOST_AUTO_TEST_CASE(peek_creates_predicts_insert_slots_in_a_mixed_block) {
  TempDir dir("specie_witemit_peekdiff");
  CoinState view(dir.p);
  SeedCoins(view, 4);
  const auto ops = std::vector<std::pair<uint8_t, Word>>{{1, Commitment(2)},
                                                         {0, Commitment(99)},
                                                         {0, Commitment(100)},
                                                         {1, Commitment(1)}};

  const std::vector<uint64_t> expected{4, 5};

  std::vector<uint64_t> peeked;
  BOOST_REQUIRE(view.PeekCreates(2, peeked));
  BOOST_CHECK(peeked == expected);
  Word root{};
  std::vector<uint8_t> rec;
  BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(view, Effects(ops), root, rec));

  MembershipProof p99, p100;
  BOOST_REQUIRE(view.Prove(Commitment(99).data(), p99));
  BOOST_REQUIRE(view.Prove(Commitment(100).data(), p100));
  const std::vector<uint64_t> landed{p99.index, p100.index};
  BOOST_CHECK(landed == expected);
}

BOOST_AUTO_TEST_CASE(insert_now_emits_a_witness) {
  TempDir dir("specie_witemit_ins");
  CoinState view(dir.p);
  SeedCoins(view, 2);
  std::vector<StateWitness> out;
  const auto ops = std::vector<std::pair<uint8_t, Word>>{{0, Commitment(99)}, {1, Commitment(1)}};
  BOOST_REQUIRE(EmitRealOnly(view, Effects(ops), out) == EmitStatus::Ok);
  BOOST_CHECK_EQUAL(out.size(), 2u);
}

BOOST_AUTO_TEST_CASE(absent_delete_is_proof_unavailable) {
  TempDir dir("specie_witemit_absent");
  CoinState view(dir.p);
  SeedCoins(view, 2);
  std::vector<StateWitness> out;
  const auto dels = std::vector<std::pair<uint8_t, Word>>{{1, Commitment(77)}};
  BOOST_CHECK(EmitRealOnly(view, Effects(dels), out) == EmitStatus::ProofUnavailable);
}

BOOST_AUTO_TEST_CASE(malformed_effects_rejected) {
  TempDir dir("specie_witemit_malformed");
  CoinState view(dir.p);
  SeedCoins(view, 1);
  std::vector<StateWitness> out;
  std::vector<uint8_t> e = Effects({{1, Commitment(1)}});
  e.pop_back();
  BOOST_CHECK(EmitRealOnly(view, e, out) == EmitStatus::MalformedEffects);
  std::vector<uint8_t> tiny = {0x01};
  BOOST_CHECK(EmitRealOnly(view, tiny, out) == EmitStatus::MalformedEffects);
}

BOOST_AUTO_TEST_CASE(recorded_non_policy_insert_witnesses_the_recorded_slot) {
  TempDir dir("specie_witemit_nonpolicy");
  CoinState view(dir.p);
  SeedCoins(view, 5);
  const W12 root = specie::ledger::WordFromBytes(view.Root().data());

  const auto eff = Effects({{0, Commitment(99)}});
  const std::vector<uint64_t> recorded = {40};

  std::vector<StateWitness> out;
  BOOST_REQUIRE(BuildStateWitnesses(view, eff, 0, 1, out, recorded) == EmitStatus::Ok);
  BOOST_REQUIRE_EQUAL(out.size(), 1u);
  BOOST_CHECK_EQUAL(out[0].op_tag, 0);
  BOOST_CHECK_EQUAL(out[0].index, 40u);
  BOOST_CHECK_MESSAGE(Fold(out[0]) == root, "the recorded empty-slot path folds to the view root");

  std::vector<StateWitness> policy;
  BOOST_REQUIRE(BuildStateWitnesses(view, eff, 0, 1, policy, {}) == EmitStatus::Ok);
  BOOST_CHECK_EQUAL(policy[0].index, 5u);
  BOOST_CHECK(policy[0].index != out[0].index);
}

BOOST_AUTO_TEST_CASE(recorded_delete_disambiguates_equal_commitments_at_distinct_indices) {
  TempDir dir("specie_witemit_equalcommit");
  CoinState view(dir.p);
  const Word dup = Commitment(7);
  Word root_w;
  std::vector<uint8_t> rec;
  BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(view, Effects({{0, dup}, {0, dup}}), root_w, rec));
  const W12 root = specie::ledger::WordFromBytes(view.Root().data());

  const auto eff = Effects({{1, dup}});
  const std::vector<uint64_t> recorded = {1};

  std::vector<StateWitness> out;
  BOOST_REQUIRE(BuildStateWitnesses(view, eff, 0, 1, out, recorded) == EmitStatus::Ok);
  BOOST_REQUIRE_EQUAL(out.size(), 1u);
  BOOST_CHECK_EQUAL(out[0].op_tag, 1);
  BOOST_CHECK_EQUAL(out[0].index, 1u);
  BOOST_CHECK_MESSAGE(out[0].leaf == dup, "the recorded slot actually holds the coin being spent");
  BOOST_CHECK_MESSAGE(Fold(out[0]) == root, "the recorded present-leaf path folds to the view root");

  std::vector<StateWitness> policy;
  BOOST_REQUIRE(BuildStateWitnesses(view, eff, 0, 1, policy, {}) == EmitStatus::Ok);
  BOOST_CHECK_EQUAL(policy[0].index, 0u);
  BOOST_CHECK(policy[0].index != out[0].index);
}

BOOST_AUTO_TEST_CASE(recorded_indices_length_mismatch_is_malformed) {
  TempDir dir("specie_witemit_idxlen");
  CoinState view(dir.p);
  SeedCoins(view, 3);
  std::vector<StateWitness> out;
  const auto eff = Effects({{1, Commitment(1)}, {1, Commitment(2)}});
  const std::vector<uint64_t> too_few = {0};
  BOOST_CHECK(BuildStateWitnesses(view, eff, 0, 2, out, too_few) == EmitStatus::MalformedEffects);
}

BOOST_AUTO_TEST_CASE(ring_slot_folds_to_ring_root) {
  specie_core::CoinbaseRing ring(3);
  ring.push(2, {CbLeaf(50, 7, 1)});
  ring.push(5, {CbLeaf(50, 9, 2)});
  const W12 root = ring.root();

  for (uint64_t h : {uint64_t{0}, uint64_t{2}, uint64_t{5}, uint64_t{7}, uint64_t{10}, uint64_t{13}}) {
    const RingSlot rs = BuildRingSlotWitness(ring, h);
    BOOST_CHECK_EQUAL(rs.index, static_cast<uint32_t>(h % 8));
    BOOST_CHECK_EQUAL(rs.siblings.size(), 3u);
    BOOST_CHECK_MESSAGE(RingFold(rs) == root, "ring slot for height " << h << " must fold to Q");
  }
}

BOOST_AUTO_TEST_CASE(maturation_preimage_recomputes_to_leaf_old) {
  specie_core::CoinbaseRing ring(3);
  const uint64_t amount = 50;
  Word owner{}, salt{};
  owner[0] = 7;
  salt[0] = 1;
  Word commitment{};
  BOOST_REQUIRE(specie::tx::Commitment(amount, owner, salt, commitment));
  ring.push(2, {specie::ledger::WordFromBytes(commitment.data())});

  const RingSlot rs = BuildRingSlotWitness(ring, 2);
  const W12 c = specie::ledger::WordFromBytes(commitment.data());
  BOOST_CHECK(specie::ledger::WordFromBytes(rs.leaf_old.data()) ==
              specie_core::CoinbaseRing::leaf_of(std::vector<W12>{c}));

  Word recomputed{};
  BOOST_REQUIRE(specie::tx::Commitment(amount, owner, salt, recomputed));
  BOOST_CHECK(specie::ledger::WordFromBytes(rs.leaf_old.data()) ==
              specie_core::CoinbaseRing::leaf_of(std::vector<W12>{specie::ledger::WordFromBytes(recomputed.data())}));
}

BOOST_AUTO_TEST_CASE(empty_ring_slot_folds_to_root) {
  specie_core::CoinbaseRing ring(3);
  const RingSlot rs = BuildRingSlotWitness(ring, 3);
  BOOST_CHECK(specie::ledger::WordFromBytes(rs.leaf_old.data()) ==
              specie_core::CoinbaseRing::leaf_of(std::vector<W12>{}));
  BOOST_CHECK(RingFold(rs) == ring.root());
}

BOOST_AUTO_TEST_CASE(full_v1_bundle_composes_and_round_trips) {
  TempDir dir("specie_witemit_capstone");
  CoinState view(dir.p);
  SeedCoins(view, 4);

  WitnessBundle b;
  b.ring_depth = 3;

  const auto ops = std::vector<std::pair<uint8_t, Word>>{{0, Commitment(99)}, {1, Commitment(2)}};
  BOOST_REQUIRE(EmitRealOnly(view, Effects(ops), b.state) == EmitStatus::Ok);
  BOOST_REQUIRE_EQUAL(b.state.size(), 2u);

  const uint64_t height = 10;
  const uint64_t amount = 50;
  Word owner{}, salt{};
  owner[0] = 3;
  salt[0] = 4;
  Word cb{};
  BOOST_REQUIRE(specie::tx::Commitment(amount, owner, salt, cb));
  specie_core::CoinbaseRing ring(3);
  ring.push(ring.slot_of(height), {specie::ledger::WordFromBytes(cb.data())});
  b.ring = BuildRingSlotWitness(ring, height);
  b.matured.push_back({amount, owner, salt});

  const std::vector<uint8_t> wire = EncodeWitnessBundle(b);
  WitnessBundle out;
  BOOST_REQUIRE(DecodeWitnessBundle(wire, 3, out) == BundleDecodeStatus::Ok);
  BOOST_CHECK_EQUAL(out.state.size(), 2u);
  BOOST_CHECK_EQUAL(out.ring.siblings.size(), 3u);
  BOOST_REQUIRE_EQUAL(out.matured.size(), 1u);
  BOOST_CHECK_EQUAL(out.matured[0].amount, amount);
  BOOST_CHECK(EncodeWitnessBundle(out) == wire);
}

BOOST_AUTO_TEST_CASE(assemble_pin_mismatch_is_bundle_stale) {
  TempDir dir("specie_assemble_stale");
  CoinState view(dir.p);
  SeedCoins(view, 3);
  specie_core::CoinbaseRing ring(3);
  Word wrong_parent{};
  wrong_parent[0] = 0xAB;
  std::vector<uint8_t> wire;
  const auto st = AssembleWitnessBundle(view,
                                        wrong_parent,
                                        Effects({{1, Commitment(1)}}),
                                        BuildRingSlotWitness(ring, 3),
                                        {},
                                        1,
                                        128,
                                        wire);
  BOOST_CHECK(st == AssembleStatus::BundleStale);
  BOOST_CHECK(wire.empty());
}

BOOST_AUTO_TEST_CASE(assemble_emit_error_on_bad_effects) {
  TempDir dir("specie_assemble_emiterr");
  CoinState view(dir.p);
  SeedCoins(view, 2);
  specie_core::CoinbaseRing ring(3);
  std::vector<uint8_t> wire;
  const auto st = AssembleWitnessBundle(view,
                                        view.Root(),
                                        Effects({{1, Commitment(77)}}),
                                        BuildRingSlotWitness(ring, 3),
                                        {},
                                        1,
                                        128,
                                        wire);
  BOOST_CHECK(st == AssembleStatus::EmitError);
  BOOST_CHECK(wire.empty());
}

BOOST_AUTO_TEST_CASE(assemble_happy_path_encodes_a_decodable_bundle) {
  TempDir dir("specie_assemble_ok");
  CoinState view(dir.p);
  SeedCoins(view, 4);

  const uint64_t height = 10;
  const uint64_t amount = 50;
  Word owner{}, salt{};
  owner[0] = 3;
  salt[0] = 4;
  Word cb{};
  BOOST_REQUIRE(specie::tx::Commitment(amount, owner, salt, cb));
  specie_core::CoinbaseRing ring(3);
  ring.push(ring.slot_of(height), {specie::ledger::WordFromBytes(cb.data())});

  const std::vector<CoinbasePreimage> matured = {{amount, owner, salt}};
  std::vector<uint8_t> wire;
  const auto st = AssembleWitnessBundle(view,
                                        view.Root(),
                                        Effects({{1, Commitment(2)}}),
                                        BuildRingSlotWitness(ring, height),
                                        matured,
                                        1,
                                        128,
                                        wire);
  BOOST_REQUIRE(st == AssembleStatus::Ok);
  BOOST_REQUIRE(!wire.empty());

  WitnessBundle out;
  BOOST_CHECK(DecodeWitnessBundle(wire, 3, out) == BundleDecodeStatus::Ok);
  BOOST_CHECK_EQUAL(out.state.size(), 1023u);
  BOOST_CHECK_EQUAL(out.ring.siblings.size(), 3u);
  BOOST_REQUIRE_EQUAL(out.matured.size(), 1u);
  BOOST_CHECK_EQUAL(out.matured[0].amount, amount);
  BOOST_CHECK(EncodeWitnessBundle(out) == wire);
}

BOOST_AUTO_TEST_CASE(bridge_last_op_is_omitted_from_stream1_without_shifting_any_witness) {
  using specie::chainstate::TransitionOp;
  using namespace specie::consensus;

  auto Op = [](uint32_t type, const Word& c, uint32_t idx) {
    TransitionOp o{};
    o.op_type = type;
    o.commitment = c;
    o.index = idx;
    return o;
  };
  const std::vector<TransitionOp> plain = {
      Op(OP_INPUT_DELETE, Commitment(2), 2),
      Op(OP_OUTPUT_INSERT, Commitment(99), 5),
  };
  std::vector<TransitionOp> bridge_last = plain;
  bridge_last.push_back(Op(OP_BRIDGE_LOCK_RESERVE, Commitment(0x7A), 0));
  const std::vector<TransitionOp> bridge_mid = {
      Op(OP_INPUT_DELETE, Commitment(2), 2),
      Op(OP_BRIDGE_LOCK_RESERVE, Commitment(0x7A), 0),
      Op(OP_OUTPUT_INSERT, Commitment(99), 5),
  };

  std::vector<uint8_t> e_plain, e_last, e_mid;
  specie::chainstate::SerializeEffects(plain, e_plain);
  specie::chainstate::SerializeEffects(bridge_last, e_last);
  specie::chainstate::SerializeEffects(bridge_mid, e_mid);
  BOOST_CHECK_MESSAGE(
      e_last == e_plain,
      "a trailing bridge op contributes NOTHING to stream 1 — the S-stream is byte-identical with it omitted");
  BOOST_CHECK_MESSAGE(
      e_mid == e_plain,
      "SerializeEffects filters on op TYPE, not position — it cannot witness a misplaced bridge op, so the "
      "bridge-LAST position rule (not this function) is what keeps the fold's segment layout aligned");

  std::vector<uint64_t> i_plain, i_last;
  specie::chainstate::SerializeEffectIndices(plain, i_plain);
  specie::chainstate::SerializeEffectIndices(bridge_last, i_last);
  BOOST_CHECK_MESSAGE(i_last == i_plain, "and the recorded placement indices are unshifted by the trailing op");

  TempDir dir("specie_witemit_bridgelast");
  CoinState view(dir.p);
  SeedCoins(view, 4);
  std::vector<StateWitness> ws;
  BOOST_REQUIRE(EmitRealOnly(view, e_last, ws) == EmitStatus::Ok);
  BOOST_REQUIRE_EQUAL(ws.size(), 2u);
  const W12 root = specie::ledger::WordFromBytes(view.Root().data());
  for (const StateWitness& w : ws)
    BOOST_CHECK_MESSAGE(Fold(w) == root, "each bridge-last S-stream witness folds to the view's R_{H-1} root");

  static_assert(MAX_BRIDGE_PROOFS == 32, "K=32 regime");
}

BOOST_AUTO_TEST_CASE(bridge_lasts_omitted_segment_maps_to_a_correct_untouched_padding_witness) {
  using specie::chainstate::TransitionOp;
  using namespace specie::consensus;

  auto Op = [](uint32_t type, const Word& c, uint32_t idx) {
    TransitionOp o{};
    o.op_type = type;
    o.commitment = c;
    o.index = idx;
    return o;
  };
  const std::vector<TransitionOp> plain = {
      Op(OP_INPUT_DELETE, Commitment(2), 2),
      Op(OP_OUTPUT_INSERT, Commitment(99), 5),
  };

  struct Variant {
    const char* name;
    uint32_t bridge_op;
  };
  const Variant variants[] = {
      {"no-bridge", 0},
      {"lock-last", OP_BRIDGE_LOCK_RESERVE},
      {"register-last", OP_BRIDGE_REGISTER},
  };

  auto SameStream = [](const std::vector<StateWitness>& a, const std::vector<StateWitness>& b) {
    if (a.size() != b.size())
      return false;
    for (size_t i = 0; i < a.size(); ++i)
      if (a[i].op_tag != b[i].op_tag || a[i].index != b[i].index || a[i].leaf != b[i].leaf ||
          a[i].siblings != b[i].siblings)
        return false;
    return true;
  };

  std::vector<StateWitness> baseline;
  for (const Variant& v : variants) {
    std::vector<TransitionOp> ops = plain;
    if (v.bridge_op != 0)
      ops.push_back(Op(v.bridge_op, Commitment(0x7A), 0));

    std::vector<uint8_t> eff;
    specie::chainstate::SerializeEffects(ops, eff);

    TempDir dir(std::string("specie_witemit_pad_").append(v.name));
    CoinState view(dir.p);
    SeedCoins(view, 4);

    constexpr uint64_t kExpectedNextUnused = 5;
    specie::ledger::MembershipProof empty_mp;
    (void)view.ProveIndex(kExpectedNextUnused, empty_mp);
    BOOST_REQUIRE(!empty_mp.present && empty_mp.index == kExpectedNextUnused);

    const uint64_t n_coinbase = 1;
    const uint64_t count = 2;
    const uint64_t n_real = n_coinbase + count;
    const uint64_t max_segs = n_real + 4;

    std::vector<StateWitness> ws;
    BOOST_REQUIRE_MESSAGE(BuildStateWitnesses(view, eff, n_coinbase, max_segs, ws) == EmitStatus::Ok, v.name);
    BOOST_REQUIRE_EQUAL(ws.size(), max_segs);

    const StateWitness& first_pad = ws[n_real];
    BOOST_CHECK_MESSAGE(
        first_pad.index == kExpectedNextUnused,
        v.name << ": the first padding entry (the omitted bridge op's segment) must carry the next-unused index");
    BOOST_CHECK_MESSAGE(first_pad.leaf == empty_mp.leaf,
                        v.name << ": and the EMPTY leaf — an untouched empty-slot placeholder, not a stale commitment");
    BOOST_CHECK_MESSAGE(first_pad.siblings.size() == empty_mp.siblings.size(), v.name << ": full-depth path");
    const W12 root = specie::ledger::WordFromBytes(view.Root().data());
    BOOST_CHECK_MESSAGE(Fold(first_pad) == root,
                        v.name << ": and a VALID path — the empty-slot proof folds to the R_{H-1} view root");

    for (uint64_t j = n_real; j < max_segs; ++j)
      BOOST_CHECK_MESSAGE(ws[j].index == kExpectedNextUnused && Fold(ws[j]) == root,
                          v.name << ": every padding seg is an untouched empty-slot proof at the next-unused index");

    if (v.bridge_op == 0)
      baseline = ws;
    else
      BOOST_CHECK_MESSAGE(
          SameStream(ws, baseline),
          v.name << ": the padded S-stream is identical to the no-bridge block — the bridge op added nothing");
  }
}

BOOST_AUTO_TEST_CASE(recorded_placement_pads_at_the_real_next_free_slot_not_the_policy_prediction) {
  struct Case {
    uint64_t recorded_insert;
    uint64_t expected_pad;
    const char* name;
  };
  const Case cases[] = {
      {10, 4, "sparse-hole"},
      {5, 4, "collision-at-policy"},
      {4, 5, "policy-equivalent"},
  };

  for (const Case& c : cases) {
    TempDir dir(std::string("specie_witemit_sparse_").append(c.name));
    CoinState view(dir.p);
    SeedCoins(view, 4);

    const std::vector<uint8_t> eff = Effects({{0, Commitment(99)}});
    const std::vector<uint64_t> idx = {c.recorded_insert};

    const uint64_t n_coinbase = 1, count = 1, n_real = n_coinbase + count;
    const uint64_t max_segs = n_real + 3;
    std::vector<StateWitness> ws;
    BOOST_REQUIRE_MESSAGE(BuildStateWitnesses(view, eff, n_coinbase, max_segs, ws, idx) == EmitStatus::Ok, c.name);
    BOOST_REQUIRE_EQUAL(ws.size(), max_segs);

    BOOST_CHECK_MESSAGE(ws[n_coinbase].index == c.recorded_insert,
                        c.name << ": the insert witness authenticates the recorded slot");

    const W12 root = specie::ledger::WordFromBytes(view.Root().data());
    for (uint64_t j = n_real; j < max_segs; ++j) {
      BOOST_CHECK_MESSAGE(ws[j].index == c.expected_pad,
                          c.name << ": padding seg must prove the real next-free slot " << c.expected_pad << ", got "
                                 << ws[j].index);
      BOOST_CHECK_MESSAGE(
          ws[j].index != c.recorded_insert,
          c.name << ": an INACTIVE padding seg must never double-book an ACTIVE recorded insert's slot");
      BOOST_CHECK_MESSAGE(Fold(ws[j]) == root, c.name << ": and the padding path still folds to the R_{H-1} view root");
    }
  }
}

BOOST_AUTO_TEST_CASE(recorded_delete_slot_holding_a_different_commitment_is_proof_unavailable) {
  TempDir dir("specie_witemit_rec_del_mismatch");
  CoinState view(dir.p);
  SeedCoins(view, 4);

  const std::vector<uint8_t> eff = Effects({{1, Commitment(2)}});
  const std::vector<uint64_t> idx = {0};
  std::vector<StateWitness> ws;
  BOOST_CHECK_MESSAGE(
      BuildStateWitnesses(view, eff, 0, 1, ws, idx) == EmitStatus::ProofUnavailable,
      "a recorded delete slot that does not hold the op's commitment must fail ProofUnavailable, not witness the "
      "wrong leaf");
}

BOOST_AUTO_TEST_CASE(coinbase_placeholder_index_is_the_pre_insert_next_free_with_inserts_present) {
  TempDir dir("specie_witemit_cb_idx");
  CoinState view(dir.p);
  SeedCoins(view, 4);

  const std::vector<uint8_t> eff = Effects({{0, Commitment(99)}});
  const uint64_t n_coinbase = 1, count = 1, n_real = n_coinbase + count;
  std::vector<StateWitness> ws;
  BOOST_REQUIRE(BuildStateWitnesses(view, eff, n_coinbase, n_real + 2, ws) == EmitStatus::Ok);

  BOOST_CHECK_MESSAGE(
      ws[0].index == 4u,
      "the coinbase placeholder proves the next-free slot BEFORE this block's inserts (i_first == 4), not the "
      "post-insert i_last");
  BOOST_CHECK_EQUAL(ws[1].index, 4u);
  BOOST_CHECK_EQUAL(ws[n_real].index, 5u);
  const W12 root = specie::ledger::WordFromBytes(view.Root().data());
  BOOST_CHECK(Fold(ws[0]) == root);
}

BOOST_AUTO_TEST_CASE(real_segs_exceeding_max_segs_is_alloc_exhausted) {
  TempDir dir("specie_witemit_allocx");
  CoinState view(dir.p);
  SeedCoins(view, 4);
  const std::vector<uint8_t> eff = Effects({{0, Commitment(99)}});
  std::vector<StateWitness> ws;
  BOOST_CHECK(BuildStateWitnesses(view, eff, 1, 1, ws) == EmitStatus::AllocExhausted);
}

// n_coinbase=1, deletes and an insert at recorded slots, and two non-S placeholders. Expected stream,
// derived from the seeded layout (slots 0..3 hold commitments 1..4, next free is 4):
//   cb placeholder @4, delete @1, placeholder @4, insert @6, delete @0, placeholder @4, padding @4.
BOOST_AUTO_TEST_CASE(assemble_with_coinbase_recorded_indices_and_placeholders_pins_the_state_stream) {
  TempDir dir("specie_assemble_mixed");
  CoinState view(dir.p);
  SeedCoins(view, 4);
  const W12 root = specie::ledger::WordFromBytes(view.Root().data());

  const std::vector<uint8_t> eff = Effects({{1, Commitment(2)}, {0, Commitment(99)}, {1, Commitment(1)}});
  const std::vector<uint64_t> idx = {1, 6, 0};
  const std::vector<uint32_t> non_s = {1, 3};
  const uint64_t load_class = 1;
  const uint64_t max_segs = 8 * load_class - 1;

  const uint64_t height = 10;
  const uint64_t amount = 50;
  Word owner{}, salt{}, cb{};
  owner[0] = 3;
  salt[0] = 4;
  BOOST_REQUIRE(specie::tx::Commitment(amount, owner, salt, cb));
  specie_core::CoinbaseRing ring(3);
  ring.push(ring.slot_of(height), {specie::ledger::WordFromBytes(cb.data())});
  const std::vector<CoinbasePreimage> matured = {{amount, owner, salt}};

  std::vector<uint8_t> wire;
  BOOST_REQUIRE(AssembleWitnessBundle(view,
                                      view.Root(),
                                      eff,
                                      BuildRingSlotWitness(ring, height),
                                      matured,
                                      1,
                                      load_class,
                                      wire,
                                      {},
                                      idx,
                                      non_s) == AssembleStatus::Ok);
  WitnessBundle dec;
  BOOST_REQUIRE(DecodeWitnessBundle(wire, 3, dec) == BundleDecodeStatus::Ok);
  BOOST_REQUIRE_EQUAL(dec.state.size(), max_segs);

  struct Want {
    uint8_t tag;
    uint64_t index;
    Word leaf;
  };
  const Word empty{};
  const Want want[] = {
      {0, 4, empty},
      {1, 1, Commitment(2)},
      {0, 4, empty},
      {0, 6, empty},
      {1, 0, Commitment(1)},
      {0, 4, empty},
      {0, 4, empty},
  };
  // The wire carries no op tag for state witnesses, so tags are checked on the emitter's own output.
  std::vector<StateWitness> direct;
  BOOST_REQUIRE(BuildStateWitnesses(view, eff, 1, max_segs, direct, idx, non_s) == EmitStatus::Ok);
  BOOST_REQUIRE_EQUAL(direct.size(), dec.state.size());
  for (size_t i = 0; i < max_segs; ++i) {
    BOOST_CHECK_MESSAGE(direct[i].op_tag == want[i].tag, "seg " << i << " tag " << int(direct[i].op_tag));
    BOOST_CHECK_MESSAGE(dec.state[i].index == want[i].index,
                        "seg " << i << " idx " << dec.state[i].index << ", want " << want[i].index);
    BOOST_CHECK_MESSAGE(dec.state[i].leaf == want[i].leaf, "seg " << i << " leaf");
    BOOST_CHECK_MESSAGE(Fold(dec.state[i]) == root, "seg " << i << " folds to the parent root");
    BOOST_CHECK_MESSAGE(direct[i].index == dec.state[i].index && direct[i].leaf == dec.state[i].leaf &&
                            direct[i].siblings == dec.state[i].siblings,
                        "seg " << i << " differs from the direct BuildStateWitnesses output");
  }
  BOOST_REQUIRE_EQUAL(dec.matured.size(), 1u);
  BOOST_CHECK(dec.matured[0].owner == owner && dec.matured[0].salt == salt && dec.matured[0].amount == amount);
}

BOOST_AUTO_TEST_CASE(recorded_insert_into_an_occupied_slot_is_proof_unavailable) {
  TempDir dir("specie_witemit_rec_ins_occupied");
  CoinState view(dir.p);
  SeedCoins(view, 4);
  const std::vector<uint64_t> idx = {2};
  std::vector<StateWitness> ws;
  BOOST_CHECK(BuildStateWitnesses(view, Effects({{0, Commitment(99)}}), 0, 1, ws, idx) == EmitStatus::ProofUnavailable);
}

BOOST_AUTO_TEST_CASE(unknown_tag_and_bad_placeholder_positions_are_malformed) {
  TempDir dir("specie_witemit_malformed_tag");
  CoinState view(dir.p);
  SeedCoins(view, 4);
  std::vector<StateWitness> ws;
  BOOST_CHECK(BuildStateWitnesses(view, Effects({{2, Commitment(1)}}), 0, 4, ws) == EmitStatus::MalformedEffects);
  BOOST_CHECK(BuildStateWitnesses(view, Effects({{0xFF, Commitment(1)}}), 0, 4, ws) == EmitStatus::MalformedEffects);

  const auto eff = Effects({{1, Commitment(1)}, {1, Commitment(2)}});
  {
    const std::vector<uint32_t> ok = {0, 2};
    BOOST_REQUIRE_MESSAGE(BuildStateWitnesses(view, eff, 0, 8, ws, {}, ok) == EmitStatus::Ok,
                          "control: monotone positions within [0, count] are accepted");
  }
  {
    const std::vector<uint32_t> non_monotone = {2, 1};
    BOOST_CHECK(BuildStateWitnesses(view, eff, 0, 8, ws, {}, non_monotone) == EmitStatus::MalformedEffects);
  }
  {
    const std::vector<uint32_t> past_end = {3};
    BOOST_CHECK(BuildStateWitnesses(view, eff, 0, 8, ws, {}, past_end) == EmitStatus::MalformedEffects);
  }
}

BOOST_AUTO_TEST_CASE(assemble_load_class_zero_is_emit_error_with_empty_wire) {
  TempDir dir("specie_assemble_class0");
  CoinState view(dir.p);
  SeedCoins(view, 2);
  specie_core::CoinbaseRing ring(3);
  std::vector<uint8_t> wire{1, 2, 3};
  BOOST_CHECK(AssembleWitnessBundle(view,
                                    view.Root(),
                                    Effects({{1, Commitment(1)}}),
                                    BuildRingSlotWitness(ring, 3),
                                    {},
                                    1,
                                    0,
                                    wire) == AssembleStatus::EmitError);
  BOOST_CHECK(wire.empty());
}

BOOST_AUTO_TEST_SUITE_END()

namespace {
using specie_core::RegistryTree;
using specie_core::NullifierTree;

W12 ToW12(const Word& w) {
  return specie::ledger::WordFromBytes(w.data());
}

std::vector<W12> SibsToW12(const std::vector<Word>& s) {
  std::vector<W12> o;
  o.reserve(s.size());
  for (const Word& w : s)
    o.push_back(ToW12(w));
  return o;
}

RegistryTree::Entry ToRegEntry(const RegEntry& e) {
  RegistryTree::Entry o;
  o.chain_id = ToW12(e.chain_id);
  o.anchor_state = ToW12(e.anchor_state);
  o.mono = e.mono;
  o.balance = e.balance;
  o.next_index = e.next_index;
  o.next_value = ToW12(e.next_value);
  return o;
}

bool RegPathAuthenticates(const RegPath& p, const W12& root) {
  const W12 leaf = RegistryTree::leaf_hash(ToRegEntry(p.entry));
  return RegistryTree::root_from_path(p.index, leaf, SibsToW12(p.siblings)) == root;
}

void CheckRegSplicePrevAuthenticatesR1(const RegistryTree& r0, const RegSplice& sp, const W12& new_chain_id) {
  RegistryTree r1 = r0;
  RegistryTree::Entry low = r0.leaves.at(sp.low.index);
  low.next_index = sp.new_index;
  low.next_value = new_chain_id;
  r1.leaves[sp.low.index] = low;
  const W12 R1 = r1.root();
  BOOST_CHECK_MESSAGE(R1 != r0.root(), "R1 is the distinct post-repoint intermediate, not R0");
  const uint64_t prev_idx = sp.new_index - 1;
  BOOST_REQUIRE_EQUAL(sp.prev.siblings.size(), static_cast<size_t>(30));
  BOOST_CHECK(ToW12(sp.prev.leaf) == RegistryTree::leaf_hash(r1.leaves.at(prev_idx)));
  BOOST_CHECK_MESSAGE(RegistryTree::root_from_path(prev_idx, ToW12(sp.prev.leaf), SibsToW12(sp.prev.siblings)) == R1,
                      "prev path authenticates against the intermediate root (not /wrong-slot)");
}
void CheckNullSplicePrevAuthenticatesR1(const NullifierTree& r0, const NullSplice& sp, const W12& new_key) {
  NullifierTree r1 = r0;
  NullifierTree::Leaf low = r0.leaves.at(sp.low.low_index);
  low.next_index = sp.new_index;
  low.next_value = new_key;
  r1.leaves[sp.low.low_index] = low;
  const W12 R1 = r1.root();
  BOOST_CHECK_MESSAGE(R1 != r0.root(), "R1 is the distinct post-repoint intermediate, not R0");
  const uint64_t prev_idx = sp.new_index - 1;
  BOOST_REQUIRE_EQUAL(sp.prev.siblings.size(), static_cast<size_t>(30));
  BOOST_CHECK(ToW12(sp.prev.leaf) == NullifierTree::leaf_hash(r1.leaves.at(prev_idx)));
  BOOST_CHECK_MESSAGE(NullifierTree::root_from_path(prev_idx, ToW12(sp.prev.leaf), SibsToW12(sp.prev.siblings)) == R1,
                      "prev path authenticates against the intermediate root (not /wrong-slot)");
}

std::array<Word, 7> ParamWords(uint32_t seed) {
  std::array<Word, 7> pw{};
  for (uint32_t i = 0; i < 7; ++i)
    pw[i] = Commitment(seed * 100 + i + 1);
  return pw;
}
}

BOOST_AUTO_TEST_SUITE(witness_emitter_bridge)

BOOST_AUTO_TEST_CASE(lock_regpath_authenticates) {
  RegistryTree reg;
  NullifierTree nul;
  const std::array<Word, 7> pw = ParamWords(1);
  std::vector<W12> pwv;
  for (const Word& w : pw)
    pwv.push_back(ToW12(w));
  const W12 chain_id = RegistryTree::chain_id_fold(pwv);
  reg.register_chain(chain_id, ToW12(pw[3]));

  BridgeOpInput in;
  in.op = BridgeOpTag::Lock;
  in.chain_id = specie::ledger::WordToBytes(chain_id);
  BridgeWitness bw;
  BOOST_REQUIRE(BuildBridgeWitness(reg, nul, in, bw) == BridgeEmitStatus::Ok);
  BOOST_CHECK(bw.op_tag == BridgeOpTag::Lock);
  BOOST_CHECK(RegPathAuthenticates(bw.reg, reg.root()));

  WitnessBundle b;
  b.ring_depth = 3;
  b.ring.siblings = std::vector<Word>(3, Word{});
  b.bridges = {bw};
  const std::vector<uint8_t> wire = EncodeWitnessBundle(b);
  WitnessBundle out;
  BOOST_REQUIRE(DecodeWitnessBundle(wire, 3, out) == BundleDecodeStatus::Ok);
  BOOST_REQUIRE_EQUAL(out.bridges.size(), 1u);
  BOOST_CHECK(out.bridges[0].op_tag == BridgeOpTag::Lock);
  BOOST_CHECK(EncodeWitnessBundle(out) == wire);
}

BOOST_AUTO_TEST_CASE(lock_unregistered_chain_rejected) {
  RegistryTree reg;
  NullifierTree nul;
  BridgeOpInput in;
  in.op = BridgeOpTag::Lock;
  in.chain_id = Commitment(0xABCD);
  BridgeWitness bw;
  BOOST_CHECK(BuildBridgeWitness(reg, nul, in, bw) == BridgeEmitStatus::NotRegistered);
}

BOOST_AUTO_TEST_CASE(register_regsplice_authenticates) {
  RegistryTree reg;
  NullifierTree nul;
  const std::array<Word, 7> pw0 = ParamWords(2);
  std::vector<W12> pwv0;
  for (const Word& w : pw0)
    pwv0.push_back(ToW12(w));
  reg.register_chain(RegistryTree::chain_id_fold(pwv0), ToW12(pw0[3]));
  const W12 r0 = reg.root();

  const std::array<Word, 7> pw = ParamWords(3);
  std::vector<W12> pwv;
  for (const Word& w : pw)
    pwv.push_back(ToW12(w));
  const W12 chain_id = RegistryTree::chain_id_fold(pwv);
  BridgeOpInput in;
  in.op = BridgeOpTag::Register;
  in.chain_id = specie::ledger::WordToBytes(chain_id);
  BridgeWitness bw;
  BOOST_REQUIRE(BuildBridgeWitness(reg, nul, in, bw) == BridgeEmitStatus::Ok);
  BOOST_CHECK(bw.op_tag == BridgeOpTag::Register);
  BOOST_CHECK(RegPathAuthenticates(bw.reg_splice.low, r0));

  RegistryTree after = reg;
  const uint64_t new_idx = after.register_chain(chain_id, ToW12(pw[3]));
  BOOST_REQUIRE_EQUAL(new_idx, bw.reg_splice.new_index);
  const W12 new_leaf = RegistryTree::leaf_hash(after.leaves.at(new_idx));
  BOOST_CHECK(RegistryTree::root_from_path(new_idx, new_leaf, SibsToW12(bw.reg_splice.new_siblings)) == after.root());

  CheckRegSplicePrevAuthenticatesR1(reg, bw.reg_splice, chain_id);
}

BOOST_AUTO_TEST_CASE(register_prev_opening_sentinel_predecessor_authenticates_r1) {
  RegistryTree reg;
  NullifierTree nul;
  const std::array<Word, 7> pw = ParamWords(30);
  std::vector<W12> pwv;
  for (const Word& w : pw)
    pwv.push_back(ToW12(w));
  const W12 chain_id = RegistryTree::chain_id_fold(pwv);
  BridgeOpInput in;
  in.op = BridgeOpTag::Register;
  in.chain_id = specie::ledger::WordToBytes(chain_id);
  BridgeWitness bw;
  BOOST_REQUIRE(BuildBridgeWitness(reg, nul, in, bw) == BridgeEmitStatus::Ok);
  BOOST_REQUIRE_EQUAL(bw.reg_splice.new_index, 1u);
  CheckRegSplicePrevAuthenticatesR1(reg, bw.reg_splice, chain_id);
}

BOOST_AUTO_TEST_CASE(register_duplicate_chain_rejected) {
  RegistryTree reg;
  NullifierTree nul;
  const std::array<Word, 7> pw = ParamWords(4);
  std::vector<W12> pwv;
  for (const Word& w : pw)
    pwv.push_back(ToW12(w));
  const W12 chain_id = RegistryTree::chain_id_fold(pwv);
  reg.register_chain(chain_id, ToW12(pw[3]));

  BridgeOpInput in;
  in.op = BridgeOpTag::Register;
  in.chain_id = specie::ledger::WordToBytes(chain_id);
  BridgeWitness bw;
  BOOST_CHECK(BuildBridgeWitness(reg, nul, in, bw) == BridgeEmitStatus::DuplicateChain);
}

BOOST_AUTO_TEST_CASE(release_regpath_and_nullsplice_authenticate) {
  RegistryTree reg;
  NullifierTree nul;
  const std::array<Word, 7> pw = ParamWords(5);
  std::vector<W12> pwv;
  for (const Word& w : pw)
    pwv.push_back(ToW12(w));
  const W12 chain_id = RegistryTree::chain_id_fold(pwv);
  reg.register_chain(chain_id, ToW12(pw[3]));

  const Word nf = Commitment(0x5151);
  BridgeOpInput in;
  in.op = BridgeOpTag::Release;
  in.chain_id = specie::ledger::WordToBytes(chain_id);
  in.nf = nf;
  BridgeWitness bw;
  BOOST_REQUIRE(BuildBridgeWitness(reg, nul, in, bw) == BridgeEmitStatus::Ok);
  BOOST_CHECK(bw.op_tag == BridgeOpTag::Release);
  BOOST_CHECK(RegPathAuthenticates(bw.reg, reg.root()));

  const W12 null_r0 = nul.root();
  const NullifierTree::Leaf low{ToW12(bw.null_splice.low.low_key),
                                bw.null_splice.low.low_next_index,
                                ToW12(bw.null_splice.low.low_next_value)};
  BOOST_CHECK(NullifierTree::root_from_path(bw.null_splice.low.low_index,
                                            NullifierTree::leaf_hash(low),
                                            SibsToW12(bw.null_splice.low.siblings)) == null_r0);

  NullifierTree after = nul;
  const uint64_t new_idx = after.insert(chain_id, ToW12(nf));
  BOOST_REQUIRE_EQUAL(new_idx, bw.null_splice.new_index);
  const W12 new_leaf = NullifierTree::leaf_hash(after.leaves.at(new_idx));
  BOOST_CHECK(NullifierTree::root_from_path(new_idx, new_leaf, SibsToW12(bw.null_splice.new_siblings)) == after.root());

  CheckNullSplicePrevAuthenticatesR1(nul, bw.null_splice, NullifierTree::nf_key(chain_id, ToW12(nf)));
}

BOOST_AUTO_TEST_CASE(release_prev_opening_populated_predecessor_authenticates_r1) {
  RegistryTree reg;
  NullifierTree nul;
  const std::array<Word, 7> pw = ParamWords(31);
  std::vector<W12> pwv;
  for (const Word& w : pw)
    pwv.push_back(ToW12(w));
  const W12 chain_id = RegistryTree::chain_id_fold(pwv);
  reg.register_chain(chain_id, ToW12(pw[3]));
  nul.insert(chain_id, ToW12(Commitment(0x6161)));
  const Word nf = Commitment(0x6262);
  BridgeOpInput in;
  in.op = BridgeOpTag::Release;
  in.chain_id = specie::ledger::WordToBytes(chain_id);
  in.nf = nf;
  BridgeWitness bw;
  BOOST_REQUIRE(BuildBridgeWitness(reg, nul, in, bw) == BridgeEmitStatus::Ok);
  BOOST_REQUIRE_EQUAL(bw.null_splice.new_index, 2u);
  CheckNullSplicePrevAuthenticatesR1(nul, bw.null_splice, NullifierTree::nf_key(chain_id, ToW12(nf)));
}

BOOST_AUTO_TEST_CASE(register_prev_opening_absent_predecessor_fails_closed) {
  RegistryTree reg;
  NullifierTree nul;
  const std::array<Word, 7> pw0 = ParamWords(60);
  std::vector<W12> pwv0;
  for (const Word& w : pw0)
    pwv0.push_back(ToW12(w));
  reg.register_chain(RegistryTree::chain_id_fold(pwv0), ToW12(pw0[3]));
  BOOST_REQUIRE_EQUAL(reg.H, 2u);
  reg.H = 3;

  const std::array<Word, 7> pw = ParamWords(61);
  std::vector<W12> pwv;
  for (const Word& w : pw)
    pwv.push_back(ToW12(w));
  BridgeOpInput in;
  in.op = BridgeOpTag::Register;
  in.chain_id = specie::ledger::WordToBytes(RegistryTree::chain_id_fold(pwv));
  BridgeWitness bw;
  BOOST_CHECK_MESSAGE(
      BuildBridgeWitness(reg, nul, in, bw) == BridgeEmitStatus::TreeError,
      "an absent new_idx−1 predecessor must fail closed (TreeError), never emit against a default Entry");
}

BOOST_AUTO_TEST_CASE(release_prev_opening_absent_predecessor_fails_closed) {
  RegistryTree reg;
  NullifierTree nul;
  const std::array<Word, 7> pw = ParamWords(62);
  std::vector<W12> pwv;
  for (const Word& w : pw)
    pwv.push_back(ToW12(w));
  const W12 chain_id = RegistryTree::chain_id_fold(pwv);
  reg.register_chain(chain_id, ToW12(pw[3]));
  nul.insert(chain_id, ToW12(Commitment(0x7001)));
  BOOST_REQUIRE_EQUAL(nul.H, 2u);
  nul.H = 3;

  BridgeOpInput in;
  in.op = BridgeOpTag::Release;
  in.chain_id = specie::ledger::WordToBytes(chain_id);
  in.nf = Commitment(0x7002);
  BridgeWitness bw;
  BOOST_CHECK_MESSAGE(
      BuildBridgeWitness(reg, nul, in, bw) == BridgeEmitStatus::TreeError,
      "an absent new_idx−1 predecessor must fail closed (TreeError), never emit against a default Leaf");
}

BOOST_AUTO_TEST_CASE(v3_register_prev_opening_round_trips_through_the_codec) {
  RegistryTree reg;
  NullifierTree nul;
  const std::array<Word, 7> pw0 = ParamWords(20);
  std::vector<W12> pwv0;
  for (const Word& w : pw0)
    pwv0.push_back(ToW12(w));
  reg.register_chain(RegistryTree::chain_id_fold(pwv0), ToW12(pw0[3]));

  const std::array<Word, 7> pw = ParamWords(21);
  std::vector<W12> pwv;
  for (const Word& w : pw)
    pwv.push_back(ToW12(w));
  BridgeOpInput in;
  in.op = BridgeOpTag::Register;
  in.chain_id = specie::ledger::WordToBytes(RegistryTree::chain_id_fold(pwv));
  BridgeWitness bw;
  BOOST_REQUIRE(BuildBridgeWitness(reg, nul, in, bw) == BridgeEmitStatus::Ok);
  BOOST_REQUIRE_EQUAL(bw.reg_splice.prev.siblings.size(), static_cast<size_t>(30));

  WitnessBundle b;
  b.ring_depth = 3;
  specie_core::CoinbaseRing ring(3);
  b.ring = BuildRingSlotWitness(ring, 10);
  b.bridges = {bw};

  const std::vector<uint8_t> wire = EncodeWitnessBundle(b);
  WitnessBundle out;
  BOOST_REQUIRE(DecodeWitnessBundle(wire, 3, out) == BundleDecodeStatus::Ok);
  BOOST_REQUIRE(out.bridges.size() == 1 && out.bridges[0].op_tag == BridgeOpTag::Register);
  BOOST_CHECK(out.bridges[0].reg_splice.prev.leaf == bw.reg_splice.prev.leaf);
  BOOST_CHECK(out.bridges[0].reg_splice.prev.siblings == bw.reg_splice.prev.siblings);
  BOOST_CHECK_MESSAGE(EncodeWitnessBundle(out) == wire, "re-encode is byte-identical (prev tail included)");
}

BOOST_AUTO_TEST_CASE(release_duplicate_nullifier_rejected) {
  RegistryTree reg;
  NullifierTree nul;
  const std::array<Word, 7> pw = ParamWords(6);
  std::vector<W12> pwv;
  for (const Word& w : pw)
    pwv.push_back(ToW12(w));
  const W12 chain_id = RegistryTree::chain_id_fold(pwv);
  reg.register_chain(chain_id, ToW12(pw[3]));

  const Word nf = Commitment(0x6262);
  nul.insert(chain_id, ToW12(nf));

  BridgeOpInput in;
  in.op = BridgeOpTag::Release;
  in.chain_id = specie::ledger::WordToBytes(chain_id);
  in.nf = nf;
  BridgeWitness bw;
  BOOST_CHECK(BuildBridgeWitness(reg, nul, in, bw) == BridgeEmitStatus::DuplicateNf);
}

// A block may carry K bridge ops, and each op's witness must open the registry and nullifier trees
// as the ops before it in the block left them. The sequence builder is checked op by op against a
// single-op emission over trees this test advances itself, starting from a non-empty entering state,
// across three chains, with a nullifier reused on a second chain (allowed: nullifiers are per chain).
// A 33rd op, a duplicate nullifier or a reserve underflow at op 32 fails the whole sequence and
// leaves no partial output; bundle assembly takes K bridge witnesses and refuses K+1.
BOOST_AUTO_TEST_CASE(sequence_of_k_ops_over_three_chains_matches_op_by_op_emission) {
  const size_t K = static_cast<size_t>(specie::consensus::MAX_BRIDGE_PROOFS);
  BOOST_REQUIRE_EQUAL(K, 32u);

  std::array<W12, 3> cid{};
  std::array<Word, 3> anc{};
  for (uint32_t c = 0; c < 3; ++c) {
    const std::array<Word, 7> pw = ParamWords(40 + c);
    std::vector<W12> pwv;
    for (const Word& w : pw)
      pwv.push_back(ToW12(w));
    cid[c] = RegistryTree::chain_id_fold(pwv);
    anc[c] = pw[3];
  }
  RegistryTree reg;
  NullifierTree nul;
  BOOST_REQUIRE(reg.register_chain(cid[0], ToW12(anc[0])) != UINT64_MAX);
  BOOST_REQUIRE(reg.credit(cid[0], 1'000'000) == RegistryTree::Err::Ok);
  BOOST_REQUIRE(nul.insert(cid[0], ToW12(Commitment(0x6FFF))) != UINT64_MAX);
  const W12 reg_root0 = reg.root();
  const W12 nul_root0 = nul.root();

  auto op_of = [&](BridgeOpTag tag, size_t c, uint64_t amount, const Word& nf) {
    BridgeOpInput in;
    in.op = tag;
    in.chain_id = specie::ledger::WordToBytes(cid[c]);
    in.amount = amount;
    in.nf = nf;
    in.anchor_state = anc[c];
    return in;
  };
  std::vector<BridgeOpInput> ops;
  ops.push_back(op_of(BridgeOpTag::Register, 1, 0, Word{}));
  ops.push_back(op_of(BridgeOpTag::Register, 2, 0, Word{}));
  std::array<uint64_t, 3> bal{1'000'000, 0, 0};
  Word first_a_nf{};
  bool reused = false;
  for (size_t i = 2; i < K; ++i) {
    const size_t c = i % 3;
    if (i % 2 == 1 && bal[c] >= 10'000) {
      Word nf = Commitment(0x7000 + static_cast<uint32_t>(i));
      if (c == 0 && first_a_nf == Word{})
        first_a_nf = nf;
      else if (c != 0 && !reused && first_a_nf != Word{}) {
        nf = first_a_nf;
        reused = true;
      }
      ops.push_back(op_of(BridgeOpTag::Release, c, 10'000, nf));
      bal[c] -= 10'000;
    } else {
      ops.push_back(op_of(BridgeOpTag::Lock, c, 50'000, Word{}));
      bal[c] += 50'000;
    }
  }
  BOOST_REQUIRE_EQUAL(ops.size(), K);
  BOOST_REQUIRE(reused);
  BOOST_REQUIRE(ops.back().op == BridgeOpTag::Release);

  auto enc1 = [](const BridgeWitness& w) {
    WitnessBundle b;
    b.ring_depth = 3;
    b.ring.siblings = std::vector<Word>(3, Word{});
    b.bridges = {w};
    return EncodeWitnessBundle(b);
  };

  std::vector<BridgeWitness> seq(3);
  BOOST_REQUIRE(BuildBridgeWitnessSequence(reg, nul, ops, seq) == BridgeEmitStatus::Ok);
  BOOST_REQUIRE_EQUAL(seq.size(), K);
  BOOST_CHECK(reg.root() == reg_root0);
  BOOST_CHECK(nul.root() == nul_root0);

  RegistryTree sreg = reg;
  NullifierTree snul = nul;
  size_t releases = 0;
  for (size_t i = 0; i < K; ++i) {
    BridgeWitness one;
    BOOST_REQUIRE(BuildBridgeWitness(sreg, snul, ops[i], one) == BridgeEmitStatus::Ok);
    BOOST_CHECK_MESSAGE(enc1(seq[i]) == enc1(one),
                        "op " << i << " was not opened against the trees ops 0.." << i << " left");
    const W12 c = ToW12(ops[i].chain_id);
    switch (ops[i].op) {
    case BridgeOpTag::Register:
      BOOST_REQUIRE(sreg.register_chain(c, ToW12(ops[i].anchor_state)) != UINT64_MAX);
      break;
    case BridgeOpTag::Lock:
      BOOST_CHECK(RegPathAuthenticates(seq[i].reg, sreg.root()));
      BOOST_REQUIRE(sreg.credit(c, ops[i].amount) == RegistryTree::Err::Ok);
      break;
    case BridgeOpTag::Release:
      BOOST_CHECK(RegPathAuthenticates(seq[i].reg, sreg.root()));
      BOOST_REQUIRE(snul.insert(c, ToW12(ops[i].nf)) != UINT64_MAX);
      BOOST_REQUIRE(sreg.debit(c, ops[i].amount) == RegistryTree::Err::Ok);
      ++releases;
      break;
    }
  }
  BOOST_CHECK_GE(releases, 10u);
  {
    // The last chain-0 release can be opened against the entering trees (chain 0 is registered there
    // and its nullifier is fresh), but the ops before it move chain 0's reserve and the tree shape, so
    // the sequence witness must differ from the entering-tree one.
    size_t last_c0_rel = K;
    for (size_t i = 0; i < K; ++i)
      if (ops[i].op == BridgeOpTag::Release && ToW12(ops[i].chain_id) == cid[0])
        last_c0_rel = i;
    BOOST_REQUIRE(last_c0_rel < K && last_c0_rel > 2);
    BridgeWitness stale;
    BOOST_REQUIRE(BuildBridgeWitness(reg, nul, ops[last_c0_rel], stale) == BridgeEmitStatus::Ok);
    BOOST_CHECK_MESSAGE(enc1(stale) != enc1(seq[last_c0_rel]),
                        "op " << last_c0_rel << "'s witness must depend on the ops before it");
  }

  {
    auto over = ops;
    over.push_back(op_of(BridgeOpTag::Lock, 0, 1, Word{}));
    std::vector<BridgeWitness> out(2);
    BOOST_CHECK(BuildBridgeWitnessSequence(reg, nul, over, out) == BridgeEmitStatus::TooManyOps);
    BOOST_CHECK(out.empty());
  }
  {
    auto dup = ops;
    dup.back() = op_of(BridgeOpTag::Release, 0, 10'000, first_a_nf);
    std::vector<BridgeWitness> out(2);
    BOOST_CHECK(BuildBridgeWitnessSequence(reg, nul, dup, out) == BridgeEmitStatus::DuplicateNf);
    BOOST_CHECK(out.empty());
  }
  {
    auto under = ops;
    under.back() = op_of(BridgeOpTag::Release, 2, bal[2] + 10'000 + 1, Commitment(0x7FFF));
    std::vector<BridgeWitness> out(2);
    BOOST_CHECK(BuildBridgeWitnessSequence(reg, nul, under, out) == BridgeEmitStatus::ReserveUnderflow);
    BOOST_CHECK(out.empty());
  }

  TempDir dir("specie_assemble_k_bridges");
  CoinState view(dir.p);
  SeedCoins(view, 4);
  const uint64_t height = 10;
  const uint64_t amount = 50;
  Word owner{}, salt{}, cb{};
  owner[0] = 3;
  salt[0] = 4;
  BOOST_REQUIRE(specie::tx::Commitment(amount, owner, salt, cb));
  specie_core::CoinbaseRing ring(3);
  ring.push(ring.slot_of(height), {specie::ledger::WordFromBytes(cb.data())});
  const std::vector<CoinbasePreimage> matured = {{amount, owner, salt}};
  auto assemble = [&](std::span<const BridgeWitness> bridges, std::vector<uint8_t>& wire) {
    return AssembleWitnessBundle(view,
                                 view.Root(),
                                 Effects({{1, Commitment(2)}}),
                                 BuildRingSlotWitness(ring, height),
                                 matured,
                                 1,
                                 128,
                                 wire,
                                 bridges);
  };
  std::vector<uint8_t> wire;
  BOOST_REQUIRE(assemble(seq, wire) == AssembleStatus::Ok);
  WitnessBundle dec;
  BOOST_REQUIRE(DecodeWitnessBundle(wire, 3, dec) == BundleDecodeStatus::Ok);
  BOOST_REQUIRE_EQUAL(dec.bridges.size(), K);
  for (size_t i = 0; i < K; ++i)
    BOOST_CHECK(enc1(dec.bridges[i]) == enc1(seq[i]));
  auto over = seq;
  over.push_back(seq.back());
  std::vector<uint8_t> wire_over{1, 2, 3};
  BOOST_CHECK(assemble(over, wire_over) == AssembleStatus::EmitError);
  BOOST_CHECK(wire_over.empty());
}

BOOST_AUTO_TEST_SUITE_END()
