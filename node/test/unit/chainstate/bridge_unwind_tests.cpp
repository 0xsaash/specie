// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that the bridge state describes exactly the blocks the durable tip names.
// BlockCommit::Connect applies a block's bridge ops before the coin-state verdict, so every non-OK
// return (the tip flip did not happen) must unwind them; otherwise the next honest block is applied
// onto a polluted bridge, gets a different bridgeRoot and is marked failed. The cases use op-4
// releases, which are payload-sourced and need no signed transaction. Also covers rule:releaseheight
// (ramp releases are no-ops) and that reused projection scratch answers like a fresh copy.

#include <chainstate/block_commit.hpp>
#include <chainstate/body_store.hpp>
#include <chainstate/bridge_state.hpp>
#include <chainstate/block_transition.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/fold/mock_release.hpp>
#include <ledger/coin_state.hpp>
#include <storage/block_db.hpp>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <filesystem>
#include <string>
#include <vector>

namespace sfs = std::filesystem;

static constexpr uint64_t kPostRamp = specie::consensus::AGG_LAG + 1;

namespace {

inline specie::tx::Word BdOf(const specie::tx::BlockBody& bb) {
  std::vector<specie::chainstate::TransitionOp> ops;
  if (!specie::chainstate::BuildBlockOps({}, bb, specie::consensus::AGG_LAG + 1, ops))
    return specie::tx::Word{};
  return specie::chainstate::ComputeBridgeOpDigest(ops);
}

inline std::vector<uint8_t> EffectsOf(const specie::tx::BlockBody& bb) {
  std::vector<specie::chainstate::TransitionOp> ops;
  BuildBlockOps({}, bb, specie::consensus::AGG_LAG + 1, ops);
  std::vector<uint8_t> out;
  specie::chainstate::SerializeEffects(ops, out);
  return out;
}

specie::tx::Word Pat(uint8_t base) {
  specie::tx::Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(base + i);
  return w;
}

uint64_t ExactFee(const specie::tx::SpecieTransaction&) {
  return 0;
}

}

BOOST_AUTO_TEST_SUITE(bridge_unwind)

BOOST_AUTO_TEST_CASE(a_block_refused_on_the_state_root_does_not_advance_the_bridge) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-bridge-unwind";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);

  specie::chainstate::BridgeState bridge;
  const specie::tx::Word cid = Pat(0x70);
  BOOST_REQUIRE(bridge.RegisterChain(cid, Pat(0x11)));
  BOOST_REQUIRE(bridge.CreditReserve(cid, 500000));
  commit.SetBridge(&bridge);

  const specie::tx::Word bridge_root_before = bridge.BridgeStateRoot();

  specie::tx::BlockBody bb;
  bb.coinbase.push_back(
      {specie::tx::Emission(specie::consensus::AGG_LAG + 1) + specie_release_fee(specie::consensus::AGG_LAG + 1, 40000),
       Pat(0x20)});
  specie::tx::BlockRelease rel{};
  rel.chain_id = cid;
  rel.gross = 40000;
  rel.dest = Pat(0x30);
  rel.nf = Pat(0x40);
  bb.releases.push_back(rel);
  bb.witnesses.push_back(specie::tx::ReleaseWitness{});

  const specie::tx::Word bd = BdOf(bb);
  const auto projected = bridge.ProjectedRootFor(bb, ExactFee, bd, kPostRamp);
  BOOST_REQUIRE_MESSAGE(
      projected.has_value(),
      "the release must be applicable against the seeded bridge, or this test never reaches the state check");
  BOOST_REQUIRE_MESSAGE(*projected != bridge_root_before,
                        "the release must actually MOVE the bridge root, or the assertion below passes vacuously");

  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
  std::array<uint8_t, 32> block_hash{};
  block_hash.fill(0x5A);

  std::array<uint8_t, 48> bogus_state_root{};
  bogus_state_root.fill(0xEE);

  const auto make_entry = [](const FlatFilePos&) { return std::vector<uint8_t>{0x00}; };
  const std::vector<uint8_t> effects = EffectsOf(bb);

  const specie::chainstate::CommitResult r =
      commit.Connect(static_cast<uint64_t>(specie::consensus::AGG_LAG + 1),
                     specie::consensus::BASE_FEE_GENESIS,
                     block_hash,
                     bogus_state_root,
                     std::span<const uint8_t>(projected->data(), projected->size()),
                     std::span<const uint8_t>(bd.data(), bd.size()),
                     make_entry,
                     body,
                     effects,
                     {});

  BOOST_REQUIRE_MESSAGE(
      r == specie::chainstate::CommitResult::STATE_MISMATCH,
      "a block with a bogus stateRoot must be refused at the stateRoot check (STATE_MISMATCH, AFTER the bridge "
      "apply) — got "
          << static_cast<int>(r) << "; any other reject bypasses the bridge mutation this test verifies");

  BOOST_CHECK_MESSAGE(
      bridge.BridgeStateRoot() == bridge_root_before,
      "the refused block LEFT ITS BRIDGE OPS APPLIED. The tip did not move, so the live bridge now "
      "describes a block that is not on the chain — the next honest block will be applied onto it, compute "
      "a bridgeRoot nobody else does, and be durably marked FAILED. That cascade is not cleared by a "
      "restart, because restart heals the bridge but not the FAILED marks");
  BOOST_CHECK_EQUAL(bridge.Balance(cid), 500000u);
  BOOST_CHECK(!bridge.IsNullifierSpent(cid, rel.nf));
}

// The same refusal at the limits: 32 releases on two chains in four batches. Every chain's reserve,
// every nullifier and the bridge root must be as they were before the refused block.
BOOST_AUTO_TEST_CASE(a_k_release_block_refused_on_the_state_root_unwinds_every_chain) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-bridge-unwind-k";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::BridgeState bridge;
  const specie::tx::Word ca = Pat(0x70), cb = Pat(0x50);
  BOOST_REQUIRE(bridge.RegisterChain(ca, Pat(0x11)));
  BOOST_REQUIRE(bridge.RegisterChain(cb, Pat(0x12)));
  BOOST_REQUIRE(bridge.CreditReserve(ca, 5'000'000));
  BOOST_REQUIRE(bridge.CreditReserve(cb, 5'000'000));
  commit.SetBridge(&bridge);
  const specie::tx::Word root_before = bridge.BridgeStateRoot();

  const std::vector<std::pair<specie::tx::Word, uint32_t>> batches = {{ca, 10}, {cb, 6}, {ca, 8}, {cb, 8}};
  specie::tx::BlockBody bb;
  uint64_t fees = 0;
  uint8_t n = 0;
  for (const auto& [cid, cnt] : batches) {
    for (uint32_t j = 0; j < cnt; ++j, ++n) {
      specie::tx::BlockRelease rel{};
      rel.chain_id = cid;
      rel.gross = 40000 + n;
      rel.dest = Pat(static_cast<uint8_t>(0x30 + (n & 0x3F)));
      rel.nf = Pat(static_cast<uint8_t>(0x80 + n));
      rel.index = n;  // each released coin at its own slot of the empty coin state
      fees += specie_release_fee(kPostRamp, rel.gross);
      bb.releases.push_back(rel);
    }
    specie::tx::ReleaseWitness w{};
    w.b_cnt = cnt;
    bb.witnesses.push_back(w);
  }
  BOOST_REQUIRE_EQUAL(bb.releases.size(), static_cast<size_t>(specie::consensus::MAX_BRIDGE_PROOFS));
  BOOST_REQUIRE_EQUAL(bb.witnesses.size(), static_cast<size_t>(specie::consensus::MAX_RELEASE_BATCHES));
  bb.coinbase.push_back({specie::tx::Emission(kPostRamp) + fees, Pat(0x20)});

  const specie::tx::Word bd = BdOf(bb);
  const auto projected = bridge.ProjectedRootFor(bb, ExactFee, bd, kPostRamp);
  BOOST_REQUIRE_MESSAGE(projected.has_value(), "the K-release block must apply against the seeded bridge");
  BOOST_REQUIRE(*projected != root_before);

  std::array<uint8_t, 32> block_hash{};
  block_hash.fill(0x5B);
  std::array<uint8_t, 48> bogus_state_root{};
  bogus_state_root.fill(0xEE);
  const auto make_entry = [](const FlatFilePos&) { return std::vector<uint8_t>{0x00}; };
  const specie::chainstate::CommitResult r = commit.Connect(kPostRamp,
                                                            specie::consensus::BASE_FEE_GENESIS,
                                                            block_hash,
                                                            bogus_state_root,
                                                            std::span<const uint8_t>(projected->data(), 48),
                                                            std::span<const uint8_t>(bd.data(), bd.size()),
                                                            make_entry,
                                                            specie::tx::SerializeBlockBody(bb),
                                                            EffectsOf(bb),
                                                            {});
  BOOST_REQUIRE_MESSAGE(r == specie::chainstate::CommitResult::STATE_MISMATCH,
                        "refused at the stateRoot check, after the bridge apply; got " << static_cast<int>(r));
  BOOST_CHECK(bridge.BridgeStateRoot() == root_before);
  BOOST_CHECK_EQUAL(bridge.Balance(ca), 5'000'000u);
  BOOST_CHECK_EQUAL(bridge.Balance(cb), 5'000'000u);
  for (const auto& rel : bb.releases)
    BOOST_CHECK_MESSAGE(!bridge.IsNullifierSpent(rel.chain_id, rel.nf), "a refused block spent no nullifier");
}

BOOST_AUTO_TEST_CASE(a_block_refused_on_the_bridge_root_does_not_advance_the_bridge) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-bridge-unwind-weld";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);

  specie::chainstate::BridgeState bridge;
  const specie::tx::Word cid = Pat(0x70);
  BOOST_REQUIRE(bridge.RegisterChain(cid, Pat(0x11)));
  BOOST_REQUIRE(bridge.CreditReserve(cid, 500000));
  commit.SetBridge(&bridge);

  const specie::tx::Word bridge_root_before = bridge.BridgeStateRoot();

  specie::tx::BlockBody bb;
  bb.coinbase.push_back(
      {specie::tx::Emission(specie::consensus::AGG_LAG + 1) + specie_release_fee(specie::consensus::AGG_LAG + 1, 40000),
       Pat(0x20)});
  specie::tx::BlockRelease rel{};
  rel.chain_id = cid;
  rel.gross = 40000;
  rel.dest = Pat(0x30);
  rel.nf = Pat(0x41);
  bb.releases.push_back(rel);
  bb.witnesses.push_back(specie::tx::ReleaseWitness{});

  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
  std::array<uint8_t, 32> block_hash{};
  block_hash.fill(0x5B);
  std::array<uint8_t, 48> state_root{};
  state_root.fill(0xEE);

  specie::tx::Word wrong_bridge_root = bridge_root_before;
  wrong_bridge_root[0] ^= 0x01;

  const auto make_entry = [](const FlatFilePos&) { return std::vector<uint8_t>{0x00}; };
  const std::vector<uint8_t> effects{0x00, 0x00, 0x00, 0x00};
  const specie::chainstate::CommitResult r =
      commit.Connect(static_cast<uint64_t>(specie::consensus::AGG_LAG + 1),
                     specie::consensus::BASE_FEE_GENESIS,
                     block_hash,
                     state_root,
                     std::span<const uint8_t>(wrong_bridge_root.data(), wrong_bridge_root.size()),
                     std::span<const uint8_t>(BdOf(bb).data(), 48),
                     make_entry,
                     body,
                     effects,
                     {});

  BOOST_REQUIRE_MESSAGE(r == specie::chainstate::CommitResult::BRIDGE_MISMATCH,
                        "refused at the bridgeRoot check, after the bridge apply; got " << static_cast<int>(r));
  BOOST_CHECK_MESSAGE(bridge.BridgeStateRoot() == bridge_root_before,
                      "the bridgeRoot-weld refusal left the bridge advanced");
  BOOST_CHECK_EQUAL(bridge.Balance(cid), 500000u);
  BOOST_CHECK(!bridge.IsNullifierSpent(cid, rel.nf));
}

// spec: rule:releaseheight
BOOST_AUTO_TEST_CASE(a_release_in_the_genesis_ramp_is_a_bridge_noop) {
  specie::chainstate::BridgeState bridge;
  const specie::tx::Word cid = Pat(0x70);
  BOOST_REQUIRE(bridge.RegisterChain(cid, Pat(0x11)));
  BOOST_REQUIRE(bridge.CreditReserve(cid, 500000));

  specie::tx::BlockBody bb;
  bb.coinbase.push_back({specie::tx::Emission(1), Pat(0x20)});
  specie::tx::BlockRelease rel{};
  rel.chain_id = cid;
  rel.gross = 40000;
  rel.dest = Pat(0x30);
  rel.nf = Pat(0x42);
  bb.releases.push_back(rel);
  bb.witnesses.push_back(specie::tx::ReleaseWitness{});
  const specie::tx::Word bd = BdOf(bb);

  const auto ramp = bridge.ProjectedRootFor(bb, ExactFee, bd, static_cast<uint64_t>(specie::consensus::AGG_LAG));
  const auto post = bridge.ProjectedRootFor(bb, ExactFee, bd, static_cast<uint64_t>(specie::consensus::AGG_LAG) + 1);
  BOOST_REQUIRE(ramp.has_value() && post.has_value());

  BOOST_CHECK_MESSAGE(
      *ramp == bridge.BridgeRoot(bd),
      "a ramp release must be a no-op: the projected bridge root equals the PRE-block bridge (no debit, no splice)");
  BOOST_CHECK_MESSAGE(
      *post != *ramp,
      "one height past the ramp the SAME release advances the bridge (the height gate, not a bad block)");
}

BOOST_AUTO_TEST_CASE(a_ramp_release_is_rejected_at_connect_before_any_apply) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-ramp-reject-connect";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);

  specie::chainstate::BridgeState bridge;
  const specie::tx::Word cid = Pat(0x70);
  BOOST_REQUIRE(bridge.RegisterChain(cid, Pat(0x11)));
  BOOST_REQUIRE(bridge.CreditReserve(cid, 500000));
  commit.SetBridge(&bridge);
  const specie::tx::Word bridge_root_before = bridge.BridgeStateRoot();

  const uint64_t ramp_h = static_cast<uint64_t>(specie::consensus::AGG_LAG);
  specie::tx::BlockBody bb;
  bb.coinbase.push_back({specie::tx::Emission(ramp_h), Pat(0x20)});
  specie::tx::BlockRelease rel{};
  rel.chain_id = cid;
  rel.gross = 40000;
  rel.dest = Pat(0x30);
  rel.nf = Pat(0x43);
  bb.releases.push_back(rel);
  bb.witnesses.push_back(specie::tx::ReleaseWitness{});

  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
  std::array<uint8_t, 32> block_hash{};
  block_hash.fill(0x5A);
  std::array<uint8_t, 48> state_root{};
  state_root.fill(0xEE);
  const auto make_entry = [](const FlatFilePos&) { return std::vector<uint8_t>{0x00}; };
  const std::vector<uint8_t> effects{0x00, 0x00, 0x00, 0x00};

  const specie::chainstate::CommitResult r = commit.Connect(ramp_h,
                                                            specie::consensus::BASE_FEE_GENESIS,
                                                            block_hash,
                                                            state_root,
                                                            {},
                                                            {},
                                                            make_entry,
                                                            body,
                                                            effects,
                                                            {});

  BOOST_CHECK_MESSAGE(r == specie::chainstate::CommitResult::VALUE_FAIL,
                      "a ramp release (h <= AGG_LAG) is INVALID at connect — the hard reject — got "
                          << static_cast<int>(r));
  BOOST_CHECK_MESSAGE(bridge.BridgeStateRoot() == bridge_root_before,
                      "the ramp release was rejected BEFORE any apply — the bridge did not advance (no silent no-op)");
}

BOOST_AUTO_TEST_CASE(an_unregistered_chain_release_is_invalid_not_a_halt) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-unreg-release-connect";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);

  specie::chainstate::BridgeState bridge;
  BOOST_REQUIRE(bridge.RegisterChain(Pat(0x70), Pat(0x11)));
  BOOST_REQUIRE(bridge.CreditReserve(Pat(0x70), 500000));
  commit.SetBridge(&bridge);

  specie::consensus::fold::MockReleaseVerifier mock;
  mock.code = 0;
  commit.SetReleaseVerifier(&mock);

  const uint64_t h = static_cast<uint64_t>(specie::consensus::AGG_LAG) + 1;
  specie::tx::BlockBody bb;
  bb.coinbase.push_back({specie::tx::Emission(h), Pat(0x20)});
  specie::tx::BlockRelease rel{};
  rel.chain_id = Pat(0x99);
  rel.gross = 40000;
  rel.dest = Pat(0x30);
  rel.nf = Pat(0x44);
  bb.releases.push_back(rel);
  bb.witnesses.push_back(specie::tx::ReleaseWitness{});

  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
  std::array<uint8_t, 32> block_hash{};
  block_hash.fill(0x5A);
  std::array<uint8_t, 48> state_root{};
  state_root.fill(0xEE);
  const auto make_entry = [](const FlatFilePos&) { return std::vector<uint8_t>{0x00}; };
  const std::vector<uint8_t> effects{0x00, 0x00, 0x00, 0x00};

  const specie::chainstate::CommitResult r = commit.Connect(h,
                                                            specie::consensus::BASE_FEE_GENESIS,
                                                            block_hash,
                                                            state_root,
                                                            {},
                                                            {},
                                                            make_entry,
                                                            body,
                                                            effects,
                                                            {});

  BOOST_CHECK_MESSAGE(r == specie::chainstate::CommitResult::VALUE_FAIL,
                      "an unregistered-chain release is INVALID at the tip screen (reject+ban), got "
                          << static_cast<int>(r));
  BOOST_CHECK_MESSAGE(
      r != specie::chainstate::CommitResult::RELEASE_VERIFY_UNAVAILABLE,
      "and NOT a halt — an unregistered-chain release is attacker-reachable, so halting would be a remote DoS");
}

BOOST_AUTO_TEST_CASE(a_reused_projection_scratch_answers_like_a_fresh_copy) {
  specie::chainstate::BridgeState bridge;
  const specie::tx::Word cid = Pat(0x70);
  BOOST_REQUIRE(bridge.RegisterChain(cid, Pat(0x11)));
  BOOST_REQUIRE(bridge.CreditReserve(cid, 500000));

  specie::tx::BlockBody empty_bb;
  specie::tx::BlockBody rel_bb;
  specie::tx::BlockRelease rel{};
  rel.chain_id = cid;
  rel.gross = 40000;
  rel.dest = Pat(0x30);
  rel.nf = Pat(0x40);
  rel_bb.releases.push_back(rel);
  rel_bb.witnesses.push_back(specie::tx::ReleaseWitness{});

  const specie::tx::Word bd_empty = BdOf(empty_bb);
  const specie::tx::Word bd_rel = BdOf(rel_bb);

  const auto want_empty = bridge.ProjectedRootFor(empty_bb, ExactFee, bd_empty, kPostRamp);
  const auto want_rel = bridge.ProjectedRootFor(rel_bb, ExactFee, bd_rel, kPostRamp);
  BOOST_REQUIRE_MESSAGE(want_empty.has_value() && want_rel.has_value(),
                        "both projections must succeed against the seeded bridge, or the comparison below is vacuous");
  BOOST_REQUIRE_MESSAGE(
      *want_empty != *want_rel,
      "the release must MOVE the projected root, or a scratch that was never rewound would still agree");

  auto scratch = bridge.ProjectionScratch();
  const specie::tx::Word base_root = scratch.BridgeStateRoot();
  const size_t base_nullifiers = scratch.Nullifier().leaves.size();
  const size_t base_journal = scratch.Nullifier().journal.size();

  for (int round = 0; round < 3; ++round) {
    BOOST_CHECK_MESSAGE(scratch.ProjectOnto(rel_bb, ExactFee, bd_rel, kPostRamp) == want_rel,
                        "round " << round << ": a reused scratch must answer exactly as a fresh copy");
    BOOST_CHECK_MESSAGE(scratch.ProjectOnto(empty_bb, ExactFee, bd_empty, kPostRamp) == want_empty,
                        "round " << round << ": the empty body must still project the unmoved root");
    BOOST_CHECK_MESSAGE(scratch.BridgeStateRoot() == base_root,
                        "round " << round << ": the scratch must be rewound to the state it was handed");
    BOOST_CHECK_EQUAL(scratch.Nullifier().leaves.size(), base_nullifiers);
    BOOST_CHECK_EQUAL(scratch.Nullifier().journal.size(), base_journal);
    BOOST_CHECK_MESSAGE(!scratch.IsNullifierSpent(cid, rel.nf),
                        "round " << round << ": the projected release's nullifier is not left spent in the scratch");
    BOOST_CHECK_EQUAL(scratch.Balance(cid), 500000u);
  }

  BOOST_CHECK_MESSAGE(bridge.Nullifier().leaves.size() == base_nullifiers,
                      "projection must not advance the live bridge state");
}

BOOST_AUTO_TEST_CASE(unset_bridge_fails_closed_on_release_or_expected_bridge_root) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-bridge-unset-failclosed";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  // Deliberately omit commit.SetBridge(...) to exercise the fail-closed guard.

  const auto root_before = eng.Root();
  const auto make_entry = [](const FlatFilePos&) { return std::vector<uint8_t>{0x00}; };
  std::array<uint8_t, 32> block_hash{};
  block_hash.fill(0x3C);

  // Release block with unset m_bridge must return RELEASE_VERIFY_UNAVAILABLE and mint nothing.
  {
    specie::tx::BlockBody bb;
    bb.coinbase.push_back({specie::tx::Emission(kPostRamp) + specie_release_fee(kPostRamp, 40000), Pat(0x20)});
    specie::tx::BlockRelease rel{};
    rel.chain_id = Pat(0x70);
    rel.gross = 40000;
    rel.dest = Pat(0x30);
    rel.nf = Pat(0x40);
    bb.releases.push_back(rel);
    bb.witnesses.push_back(specie::tx::ReleaseWitness{});

    const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
    const std::vector<uint8_t> effects = EffectsOf(bb);
    const specie::chainstate::CommitResult r = commit.Connect(kPostRamp,
                                                              specie::consensus::BASE_FEE_GENESIS,
                                                              block_hash,
                                                              std::span<const uint8_t>(root_before.data(), 48),
                                                              {},
                                                              {},
                                                              make_entry,
                                                              body,
                                                              effects,
                                                              {});
    BOOST_CHECK_MESSAGE(r == specie::chainstate::CommitResult::RELEASE_VERIFY_UNAVAILABLE,
                        "unset m_bridge on a release block must fail closed, got " << static_cast<int>(r));
    BOOST_CHECK(eng.Root() == root_before);
  }

  // Coinbase block with non-zero expected_bridge_root48 and unset m_bridge must fail closed.
  {
    specie::tx::BlockBody bb;
    bb.coinbase.push_back({specie::tx::Emission(1), Pat(0x21)});
    const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
    std::vector<specie::chainstate::TransitionOp> ops;
    BOOST_REQUIRE(specie::chainstate::BuildBlockOps({}, bb, 1, ops));
    std::vector<uint8_t> effects;
    specie::chainstate::SerializeEffects(ops, effects);
    std::array<uint8_t, 48> expected_br{};
    expected_br.fill(0x11);

    const specie::chainstate::CommitResult r = commit.Connect(1,
                                                              specie::consensus::BASE_FEE_GENESIS,
                                                              block_hash,
                                                              std::span<const uint8_t>(root_before.data(), 48),
                                                              expected_br,
                                                              {},
                                                              make_entry,
                                                              body,
                                                              effects,
                                                              {});
    BOOST_CHECK_MESSAGE(r == specie::chainstate::CommitResult::RELEASE_VERIFY_UNAVAILABLE,
                        "unset m_bridge with expected_bridge_root must fail closed, got " << static_cast<int>(r));
    BOOST_CHECK(eng.Root() == root_before);
  }

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(connect_fails_closed_on_empty_expected_bridge_root) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-empty-bridge-root";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  specie::chainstate::BridgeState bridge;
  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  commit.SetBridge(&bridge);

  specie::tx::BlockBody bb;
  bb.coinbase.push_back({specie::tx::Emission(1), Pat(0x20)});
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
  const std::vector<uint8_t> effects(4, 0x00);
  const auto rgen = eng.Root();
  std::array<uint8_t, 32> hash{};
  hash.fill(0x33);
  const auto make_entry = [](const FlatFilePos&) { return std::vector<uint8_t>{0x01}; };

  const auto r = commit.Connect(1,
                                specie::consensus::BASE_FEE_GENESIS,
                                hash,
                                std::span<const uint8_t>(rgen.data(), rgen.size()),
                                {},
                                {},
                                make_entry,
                                body,
                                effects,
                                {});
  BOOST_CHECK_MESSAGE(
      r == specie::chainstate::CommitResult::BRIDGE_MISMATCH,
      "Connect with a bridge set and empty expected_bridge_root48 must fail closed (BRIDGE_MISMATCH); got "
          << static_cast<int>(r));

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_SUITE_END()
