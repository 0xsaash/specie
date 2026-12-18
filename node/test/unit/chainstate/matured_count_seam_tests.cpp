// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that BlockCommit::Connect uses the derived matured-coinbase count, never the
// body-controlled bb.matured_slots.size().
// The matured-slot section is not committed by payloadRoot, so a peer could pad it. That could
// condemn an honest header or make a non-matured insert (an op-4 release) apply a second time.
// The count is instead derived as op_count minus the inputs, outputs and releases, all bound by
// the header, so a spurious slot list cannot inflate it.
// The tests drive Connect directly and compute the honest post-state on a scratch CoinState with
// the same primitives Connect uses, so the expected root is never a hand-picked constant.

#include <chainstate/block_commit.hpp>
#include <chainstate/body_store.hpp>
#include <chainstate/bridge_state.hpp>
#include <chainstate/block_transition.hpp>
#include <chainstate/coin_state_commit_sink_graft.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/fold/mock_release.hpp>
#include <consensus/genesis_roots.h>
#include <ledger/coin_state.hpp>
#include <storage/block_db.hpp>
#include <tx/transaction.hpp>
#include <chain.h>
#include <sync.h>
#include <kernel/cs_main.h>

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <string>
#include <vector>

namespace sfs = std::filesystem;

namespace {

static constexpr uint64_t kPostRamp = specie::consensus::AGG_LAG + 1;

specie::tx::Word Pat(uint8_t base) {
  specie::tx::Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(base + i);
  return w;
}

uint384 U384(const specie::ledger::Word& b) {
  uint384 w;
  std::memcpy(w.begin(), b.data(), 48);
  return w;
}
uint256 PatU(uint8_t b) {
  uint256 w;
  for (int i = 0; i < 32; ++i)
    w.begin()[i] = static_cast<uint8_t>(b + i);
  return w;
}

uint64_t ExactFee(const specie::tx::SpecieTransaction&) {
  return 0;
}

specie::tx::Word BdOf(const specie::tx::BlockBody& bb, uint64_t height) {
  std::vector<specie::chainstate::TransitionOp> ops;
  if (!specie::chainstate::BuildBridgeOps(bb, height, ops))
    return specie::tx::Word{};
  return specie::chainstate::ComputeBridgeOpDigest(ops);
}

std::vector<uint8_t> EffectsOf(const std::vector<specie::tx::Word>& matured_cb,
                               const specie::tx::BlockBody& bb,
                               uint64_t height) {
  std::vector<specie::chainstate::TransitionOp> ops;
  specie::chainstate::BuildBlockOps(matured_cb, bb, height, ops);
  std::vector<uint8_t> out;
  specie::chainstate::SerializeEffects(ops, out);
  return out;
}

specie::ledger::Word ProbeRoot(const sfs::path& dir,
                               const std::vector<specie::tx::Word>& matured_cb,
                               const specie::tx::BlockBody& bb,
                               uint64_t height) {
  sfs::remove_all(dir);
  sfs::create_directories(dir);
  specie::ledger::CoinState probe(dir);
  std::vector<specie::chainstate::TransitionOp> ops;
  BOOST_REQUIRE(specie::chainstate::BuildBlockOps(matured_cb, bb, height, ops));
  specie::ledger::PlacedBlock pblk;
  BOOST_REQUIRE(specie::chainstate::BuildPlacedBlock(ops, pblk));
  specie::ledger::Word root{};
  std::vector<uint8_t> rec;
  BOOST_REQUIRE(probe.ApplyPlaced(pblk, root, rec) == specie::ledger::CoinStateStatus::OK);
  sfs::remove_all(dir);
  return root;
}

const auto kMakeEntry = [](const FlatFilePos&) { return std::vector<uint8_t>{0x00}; };

}

BOOST_AUTO_TEST_SUITE(matured_count_seam)

// spec: def:bodygrammar
BOOST_AUTO_TEST_CASE(a_spurious_matured_slot_list_is_rejected_by_the_count_check) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-matured-seam-honest";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  specie::ledger::Word root1{};
  std::memcpy(root1.data(), rgen.data(), 48);

  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.stateRoot = U384(rgen);
  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x10);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;
  blk1.stateRoot = U384(root1);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);

  specie::tx::BlockBody clean;
  clean.coinbase.push_back({specie::tx::Emission(1), Pat(0x20)});
  const std::vector<uint8_t> clean_body = specie::tx::SerializeBlockBody(clean);
  const std::vector<uint8_t> clean_effects = EffectsOf({}, clean, 1);
  BOOST_REQUIRE_EQUAL(clean_effects.size(), 4u);

  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = clean_effects;
    return specie::chainstate::PayloadOutcome::Ok;
  });
  sink.SetPendingPayload(key, clean_body, clean_effects);
  BOOST_CHECK_MESSAGE(
      sink.OnConnect(blk1) == Result::COMMITTED,
      "the clean coinbase-only block (recorded count 0 == derived 0) COMMITs at R_GENESIS (pending path)");
  BOOST_CHECK_MESSAGE(eng.Root() == root1, "the committed state is R_GENESIS (no matured insert applied)");

  BOOST_REQUIRE(sink.OnDisconnect(blk1) == Result::COMMITTED);
  sink.SetPayloadReconstructor([&](const ::CBlockIndex& idx,
                                   std::vector<uint8_t>& b,
                                   std::vector<uint8_t>& fx) -> specie::chainstate::PayloadOutcome {
    using PO = specie::chainstate::PayloadOutcome;
    if (!(idx.nStatus & BLOCK_HAVE_DATA))
      return PO::Unavailable;
    std::vector<uint8_t> rb;
    if (!bodies.ReadBody(FlatFilePos(idx.nFile, idx.nDataPos), rb))
      return PO::LocalIoFault;
    b = std::move(rb);
    fx = EffectsOf({}, clean, 1);
    return PO::Ok;
  });
  BOOST_CHECK_MESSAGE(
      sink.OnConnect(blk1) == Result::COMMITTED,
      "the reorg-back reconnect re-derives empty effects from the durable body and COMMITs again (reconstruct path)");
  BOOST_CHECK_MESSAGE(eng.Root() == root1, "reconnect lands at R_GENESIS");
  BOOST_REQUIRE(sink.OnDisconnect(blk1) == Result::COMMITTED);

  specie::tx::BlockBody spurious;
  spurious.coinbase.push_back({specie::tx::Emission(1), Pat(0x20)});
  spurious.matured_slots = {0u, 1u};
  const std::vector<uint8_t> spurious_body = specie::tx::SerializeBlockBody(spurious);
  const specie::ledger::Word root_before = eng.Root();
  sink.SetPendingPayload(key, spurious_body, clean_effects);
  BOOST_CHECK_MESSAGE(
      sink.OnConnect(blk1) == Result::REJECT_INVALID,
      "recorded matured count 2 != derived 0 -> STRUCTURE_FAIL -> REJECT_INVALID (15-2). FLIP: without the "
      "count check the padded slots are ignored and this COMMITs");
  BOOST_CHECK_MESSAGE(eng.Root() == root_before,
                      "the rejected padded body left the coin-state root unchanged (nothing applied)");

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(a_padded_slot_release_is_rejected_the_clean_release_connects_once) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-matured-seam-release";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  specie::tx::BlockRelease rel{};
  rel.chain_id = Pat(0x70);
  rel.gross = 40000;
  rel.dest = Pat(0x30);
  rel.nf = Pat(0x40);
  specie::tx::BlockBody clean;
  clean.coinbase.push_back({specie::tx::Emission(kPostRamp) + specie_release_fee(kPostRamp, 40000), Pat(0x20)});
  clean.releases.push_back(rel);
  clean.witnesses.push_back(specie::tx::ReleaseWitness{});
  specie::tx::BlockBody padded = clean;
  padded.matured_slots = {1000u};

  const std::vector<uint8_t> clean_body = specie::tx::SerializeBlockBody(clean);
  const std::vector<uint8_t> padded_body = specie::tx::SerializeBlockBody(padded);

  const std::vector<uint8_t> honest_effects = EffectsOf({}, clean, kPostRamp);
  BOOST_REQUIRE_EQUAL(honest_effects.size(), 4u + 1u * 49u);
  BOOST_REQUIRE(honest_effects[4] == 0x00);

  const specie::ledger::Word r_single = ProbeRoot(tmp / "probe-single", {}, clean, kPostRamp);

  {
    specie::chainstate::BridgeState bridge;
    BOOST_REQUIRE(bridge.RegisterChain(Pat(0x70), Pat(0x11)));
    BOOST_REQUIRE(bridge.CreditReserve(Pat(0x70), 500000));
    specie::chainstate::BodyStore bodies(tmp / "a-blocks");
    specie::storage::BlockDB db(tmp / "a-blockdb", false, true);
    specie::ledger::CoinState eng(tmp / "a-coinstate");
    specie::chainstate::BlockCommit commit(bodies, db, eng);
    commit.SetBridge(&bridge);

    const specie::tx::Word bd = BdOf(clean, kPostRamp);
    const auto projected = bridge.ProjectedRootFor(clean, ExactFee, bd, kPostRamp);
    BOOST_REQUIRE(projected.has_value());
    std::array<uint8_t, 32> block_hash{};
    block_hash.fill(0x5A);

    const specie::chainstate::CommitResult ra =
        commit.Connect(kPostRamp,
                       specie::consensus::BASE_FEE_GENESIS,
                       block_hash,
                       std::span<const uint8_t>(r_single.data(), r_single.size()),
                       std::span<const uint8_t>(projected->data(), projected->size()),
                       std::span<const uint8_t>(bd.data(), bd.size()),
                       kMakeEntry,
                       clean_body,
                       honest_effects,
                       {});
    BOOST_CHECK_MESSAGE(
        ra == specie::chainstate::CommitResult::OK,
        "the clean release (recorded count 0 == derived 0) is inserted ONCE -> header R' CONNECTS — got "
            << static_cast<int>(ra));
    BOOST_CHECK_MESSAGE(eng.Root() == r_single, "the coin state holds exactly ONE release coin (R')");
  }

  {
    specie::chainstate::BridgeState bridge;
    BOOST_REQUIRE(bridge.RegisterChain(Pat(0x70), Pat(0x11)));
    BOOST_REQUIRE(bridge.CreditReserve(Pat(0x70), 500000));
    specie::chainstate::BodyStore bodies(tmp / "b-blocks");
    specie::storage::BlockDB db(tmp / "b-blockdb", false, true);
    specie::ledger::CoinState eng(tmp / "b-coinstate");
    specie::chainstate::BlockCommit commit(bodies, db, eng);
    commit.SetBridge(&bridge);

    const specie::tx::Word bd = BdOf(padded, kPostRamp);
    const auto projected = bridge.ProjectedRootFor(padded, ExactFee, bd, kPostRamp);
    BOOST_REQUIRE(projected.has_value());
    std::array<uint8_t, 32> block_hash{};
    block_hash.fill(0x5B);
    const specie::ledger::Word root_before = eng.Root();
    specie::ledger::ICoinState::AllocatorSnapshot alloc_before;
    BOOST_REQUIRE_MESSAGE(eng.TestAllocatorSnapshot(alloc_before), "the coin state exposes its allocator state");
    const auto bridge_before = bridge.BridgeStateRoot();

    const specie::chainstate::CommitResult rb =
        commit.Connect(kPostRamp,
                       specie::consensus::BASE_FEE_GENESIS,
                       block_hash,
                       std::span<const uint8_t>(r_single.data(), r_single.size()),
                       std::span<const uint8_t>(projected->data(), projected->size()),
                       std::span<const uint8_t>(bd.data(), bd.size()),
                       kMakeEntry,
                       padded_body,
                       honest_effects,
                       {});
    BOOST_CHECK_MESSAGE(
        rb == specie::chainstate::CommitResult::STRUCTURE_FAIL,
        "a padded matured-slot section (recorded 1 != derived 0) is refused by the 15-2count check -> "
        "STRUCTURE_FAIL. FLIP: without the check the padded slot is ignored and header R' CONNECTS (OK) — got "
            << static_cast<int>(rb));
    BOOST_CHECK_MESSAGE(eng.Root() == root_before,
                        "the rejection left the coin-state ROOT unchanged (nothing applied)");
    specie::ledger::ICoinState::AllocatorSnapshot alloc_after;
    BOOST_REQUIRE(eng.TestAllocatorSnapshot(alloc_after));
    BOOST_CHECK_MESSAGE(alloc_after.h == alloc_before.h && alloc_after.free == alloc_before.free &&
                            alloc_after.holes == alloc_before.holes && alloc_after.pending == alloc_before.pending,
                        "the rejected apply restored the allocator EXACTLY (high-water/free/holes/pending)");
    BOOST_CHECK_MESSAGE(bridge.BridgeStateRoot() == bridge_before,
                        "the bridge state applied before the count check is rolled back on the rejection");
    BOOST_CHECK_MESSAGE(!bridge.IsNullifierSpent(Pat(0x70), rel.nf), "the release nullifier is not left spent");
    specie::storage::TipPointer tip{};
    BOOST_CHECK_MESSAGE(!db.ReadTip(tip), "the rejection wrote no durable tip");
  }

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(k_releases_in_m_batches_are_all_subtracted_from_the_matured_count) {
  // Same seam at K: the derived count must subtract all 32 releases (not one per witness, not one per
  // block). If it under-subtracted, the honest body would read as 31 matured coinbases and be refused;
  // a padded slot list must still be refused.
  const sfs::path tmp = sfs::temp_directory_path() / "specie-matured-seam-k32";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  const uint32_t K = static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS);
  BOOST_REQUIRE_EQUAL(K, 32u);

  specie::tx::BlockBody clean;
  uint64_t fees = 0;
  for (uint32_t i = 0; i < K; ++i) {
    specie::tx::BlockRelease rel{};
    rel.chain_id = Pat(0x70);
    rel.gross = 40000 + i;
    rel.dest = Pat(static_cast<uint8_t>(0x30 + i));
    rel.nf = Pat(static_cast<uint8_t>(0x90 + i));
    rel.index = i;  // slots are allocated in order on the empty coin state
    fees += specie_release_fee(kPostRamp, rel.gross);
    clean.releases.push_back(rel);
  }
  clean.coinbase.push_back({specie::tx::Emission(kPostRamp) + fees, Pat(0x20)});
  for (uint32_t b : {8u, 8u, 8u, 8u}) {
    specie::tx::ReleaseWitness w{};
    w.b_cnt = b;
    clean.witnesses.push_back(w);
  }
  specie::tx::BlockBody padded = clean;
  padded.matured_slots = {1000u};

  const std::vector<uint8_t> honest_effects = EffectsOf({}, clean, kPostRamp);
  BOOST_REQUIRE_EQUAL(honest_effects.size(), 4u + K * 49u);
  const specie::ledger::Word r_k = ProbeRoot(tmp / "probe", {}, clean, kPostRamp);

  auto connect = [&](const specie::tx::BlockBody& bb,
                     const char* sub,
                     uint8_t tag,
                     specie::ledger::Word& root_after,
                     bool& root_moved,
                     bool& bridge_moved) {
    specie::chainstate::BridgeState bridge;
    BOOST_REQUIRE(bridge.RegisterChain(Pat(0x70), Pat(0x11)));
    BOOST_REQUIRE(bridge.CreditReserve(Pat(0x70), 10'000'000));
    specie::chainstate::BodyStore bodies(tmp / (std::string(sub) + "-blocks"));
    specie::storage::BlockDB db(tmp / (std::string(sub) + "-blockdb"), false, true);
    specie::ledger::CoinState eng(tmp / (std::string(sub) + "-coinstate"));
    specie::chainstate::BlockCommit commit(bodies, db, eng);
    commit.SetBridge(&bridge);
    const specie::tx::Word bd = BdOf(bb, kPostRamp);
    const auto projected = bridge.ProjectedRootFor(bb, ExactFee, bd, kPostRamp);
    BOOST_REQUIRE(projected.has_value());
    std::array<uint8_t, 32> block_hash{};
    block_hash.fill(tag);
    const specie::ledger::Word before = eng.Root();
    const auto bridge_before = bridge.BridgeStateRoot();
    const auto rc = commit.Connect(kPostRamp,
                                   specie::consensus::BASE_FEE_GENESIS,
                                   block_hash,
                                   std::span<const uint8_t>(r_k.data(), r_k.size()),
                                   std::span<const uint8_t>(projected->data(), projected->size()),
                                   std::span<const uint8_t>(bd.data(), bd.size()),
                                   kMakeEntry,
                                   specie::tx::SerializeBlockBody(bb),
                                   honest_effects,
                                   {});
    root_after = eng.Root();
    root_moved = root_after != before;
    bridge_moved = bridge.BridgeStateRoot() != bridge_before;
    return rc;
  };

  specie::ledger::Word root{};
  bool moved = false;
  bool bridge_moved = false;
  const auto ra = connect(clean, "a", 0x5C, root, moved, bridge_moved);
  BOOST_CHECK_MESSAGE(ra == specie::chainstate::CommitResult::OK,
                      "32 releases in 4 batches (derived matured count 0) connect — got " << static_cast<int>(ra));
  BOOST_CHECK_MESSAGE(root == r_k, "the coin state holds exactly the 32 release coins");
  BOOST_CHECK_MESSAGE(bridge_moved, "the accepted releases debit the bridge state");

  const auto rb = connect(padded, "b", 0x5D, root, moved, bridge_moved);
  BOOST_CHECK_MESSAGE(rb == specie::chainstate::CommitResult::STRUCTURE_FAIL,
                      "a padded slot list beside 32 releases is refused — got " << static_cast<int>(rb));
  BOOST_CHECK_MESSAGE(!moved, "the refused body applied nothing");
  BOOST_CHECK_MESSAGE(!bridge_moved, "the refused body left the bridge state as it was");

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(an_enforced_release_still_connects_once_after_the_proof_screen) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-matured-seam-enforced";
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
  bridge.SeedRegWordsForTest(cid, Pat(0x80), Pat(0x90));
  commit.SetBridge(&bridge);

  specie::consensus::fold::MockReleaseVerifier mock;
  mock.code = 0;
  commit.SetReleaseVerifier(&mock);
  commit.SetRequireReleaseVerify(true);

  specie::tx::BlockBody bb;
  bb.coinbase.push_back({specie::tx::Emission(kPostRamp) + specie_release_fee(kPostRamp, 40000), Pat(0x20)});
  specie::tx::BlockRelease rel{};
  rel.chain_id = cid;
  rel.gross = 40000;
  rel.dest = Pat(0x30);
  rel.nf = Pat(0x45);
  bb.releases.push_back(rel);
  {
    specie::tx::ReleaseWitness w;
    w.proof = {0xAB};
    w.vk = {0xCD};
    bb.witnesses.push_back(std::move(w));
  }
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);

  const std::vector<uint8_t> honest_effects = EffectsOf({}, bb, kPostRamp);
  const specie::ledger::Word r_single = ProbeRoot(tmp / "probe", {}, bb, kPostRamp);
  const specie::tx::Word bd = BdOf(bb, kPostRamp);
  const auto projected = bridge.ProjectedRootFor(bb, ExactFee, bd, kPostRamp);
  BOOST_REQUIRE(projected.has_value());

  std::array<uint8_t, 32> block_hash{};
  block_hash.fill(0x5C);
  const specie::chainstate::CommitResult r =
      commit.Connect(kPostRamp,
                     specie::consensus::BASE_FEE_GENESIS,
                     block_hash,
                     std::span<const uint8_t>(r_single.data(), r_single.size()),
                     std::span<const uint8_t>(projected->data(), projected->size()),
                     std::span<const uint8_t>(bd.data(), bd.size()),
                     kMakeEntry,
                     body,
                     honest_effects,
                     {});
  BOOST_CHECK_MESSAGE(
      r == specie::chainstate::CommitResult::OK,
      "an enforced release that clears the proof screen connects with the release inserted once (derived "
      "count 0) — got "
          << static_cast<int>(r));
  BOOST_CHECK_MESSAGE(eng.Root() == r_single, "exactly one release coin after the proof screen");

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(nonzero_matured_paired_with_recorded_slots_connects) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-matured-seam-mature";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);

  const std::vector<specie::tx::Word> matured_cb = {Pat(0x50), Pat(0x60)};
  std::vector<uint64_t> slots;
  {
    sfs::remove_all(tmp / "peek");
    sfs::create_directories(tmp / "peek");
    specie::ledger::CoinState peek(tmp / "peek");
    BOOST_REQUIRE(peek.PeekCreates(2, slots));
    sfs::remove_all(tmp / "peek");
  }
  BOOST_REQUIRE_EQUAL(slots.size(), 2u);

  specie::tx::BlockBody bb;
  bb.coinbase.push_back({specie::tx::Emission(kPostRamp), Pat(0x20)});
  bb.matured_slots = {static_cast<uint32_t>(slots[0]), static_cast<uint32_t>(slots[1])};
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);

  const std::vector<uint8_t> honest_effects = EffectsOf(matured_cb, bb, kPostRamp);
  BOOST_REQUIRE_EQUAL(honest_effects.size(), 4u + 2u * 49u);
  const specie::ledger::Word r_expect = ProbeRoot(tmp / "probe", matured_cb, bb, kPostRamp);

  std::array<uint8_t, 32> block_hash{};
  block_hash.fill(0x5D);
  const specie::chainstate::CommitResult r = commit.Connect(kPostRamp,
                                                            specie::consensus::BASE_FEE_GENESIS,
                                                            block_hash,
                                                            std::span<const uint8_t>(r_expect.data(), r_expect.size()),
                                                            {},
                                                            {},
                                                            kMakeEntry,
                                                            body,
                                                            honest_effects,
                                                            {});
  BOOST_CHECK_MESSAGE(r == specie::chainstate::CommitResult::OK,
                      "nonzero matured paired with matching recorded slots connects (derived count 2) — got "
                          << static_cast<int>(r));
  BOOST_CHECK_MESSAGE(eng.Root() == r_expect, "the two matured coinbases are inserted at the recorded slots");

  const sfs::path tmp2 = sfs::temp_directory_path() / "specie-matured-seam-mature-neg";
  sfs::remove_all(tmp2);
  sfs::create_directories(tmp2);
  specie::chainstate::BodyStore bodies2(tmp2 / "blocks");
  specie::storage::BlockDB db2(tmp2 / "blockdb", false, true);
  specie::ledger::CoinState eng2(tmp2 / "coinstate");
  specie::chainstate::BlockCommit commit2(bodies2, db2, eng2);

  specie::tx::BlockBody bb_bad = bb;
  bb_bad.matured_slots = {static_cast<uint32_t>(slots[0])};
  const std::vector<uint8_t> body_bad = specie::tx::SerializeBlockBody(bb_bad);
  std::array<uint8_t, 32> block_hash2{};
  block_hash2.fill(0x5E);
  const specie::ledger::Word root2_before = eng2.Root();
  const specie::chainstate::CommitResult r_bad =
      commit2.Connect(kPostRamp,
                      specie::consensus::BASE_FEE_GENESIS,
                      block_hash2,
                      std::span<const uint8_t>(r_expect.data(), r_expect.size()),
                      {},
                      {},
                      kMakeEntry,
                      body_bad,
                      honest_effects,
                      {});
  BOOST_CHECK_MESSAGE(r_bad == specie::chainstate::CommitResult::STRUCTURE_FAIL,
                      "a recorded-slot count that disagrees with the derived matured count is STRUCTURE_FAIL, never a "
                      "fall-back to the body count — got "
                          << static_cast<int>(r_bad));
  BOOST_CHECK_MESSAGE(eng2.Root() == root2_before, "the refused body left the coin-state root unchanged");
  {
    specie::storage::TipPointer tip{};
    BOOST_CHECK_MESSAGE(!db2.ReadTip(tip), "the refused body wrote no durable tip");
  }

  sfs::remove_all(tmp);
  sfs::remove_all(tmp2);
}

BOOST_AUTO_TEST_CASE(a_malformed_effects_count_is_bounded_before_allocation) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-matured-seam-bound";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);

  specie::tx::BlockBody bb;
  bb.coinbase.push_back({specie::tx::Emission(1), Pat(0x20)});
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
  std::array<uint8_t, 48> any_root{};
  any_root.fill(0xEE);

  std::array<uint8_t, 32> h_a{};
  h_a.fill(0x6A);
  const std::vector<uint8_t> fx_huge{0xFF, 0xFF, 0xFF, 0xFF};
  const specie::chainstate::CommitResult r_huge =
      commit.Connect(1,
                     specie::consensus::BASE_FEE_GENESIS,
                     h_a,
                     std::span<const uint8_t>(any_root.data(), any_root.size()),
                     {},
                     {},
                     kMakeEntry,
                     body,
                     fx_huge,
                     {});
  BOOST_CHECK_MESSAGE(r_huge == specie::chainstate::CommitResult::STRUCTURE_FAIL,
                      "a u32 op_count the buffer cannot back is STRUCTURE_FAIL before any reserve — got "
                          << static_cast<int>(r_huge));

  std::array<uint8_t, 32> h_b{};
  h_b.fill(0x6B);
  std::vector<uint8_t> fx_over(4 + 3 * (1 + 48), 0x00);
  fx_over[0] = 3;
  const specie::chainstate::CommitResult r_over =
      commit.Connect(1,
                     specie::consensus::BASE_FEE_GENESIS,
                     h_b,
                     std::span<const uint8_t>(any_root.data(), any_root.size()),
                     {},
                     {},
                     kMakeEntry,
                     body,
                     fx_over,
                     {});
  BOOST_CHECK_MESSAGE(r_over == specie::chainstate::CommitResult::STRUCTURE_FAIL,
                      "a derived matured count above MAXCB is STRUCTURE_FAIL before the reserve — got "
                          << static_cast<int>(r_over));

  std::array<uint8_t, 32> h_c{};
  h_c.fill(0x6C);
  const std::vector<uint8_t> fx_short{0x01, 0x00, 0x00, 0x00};
  const specie::chainstate::CommitResult r_short =
      commit.Connect(1,
                     specie::consensus::BASE_FEE_GENESIS,
                     h_c,
                     std::span<const uint8_t>(any_root.data(), any_root.size()),
                     {},
                     {},
                     kMakeEntry,
                     body,
                     fx_short,
                     {});
  BOOST_CHECK_MESSAGE(
      r_short == specie::chainstate::CommitResult::STRUCTURE_FAIL,
      "op_count 1 (<= MAXCB) with a buffer that cannot back it is STRUCTURE_FAIL by the exact-length guard — "
      "the MAXCB cap cannot catch this, and without the guard the matured loop reads out of bounds — got "
          << static_cast<int>(r_short));

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(release_coinbase_pays_the_release_fee) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-b7-release-fee";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  auto make_body = [](uint64_t coinbase_amount) {
    specie::tx::BlockBody bb;
    bb.coinbase.push_back({coinbase_amount, Pat(0x20)});
    specie::tx::BlockRelease rel{};
    rel.chain_id = Pat(0x70);
    rel.gross = 40000;
    rel.dest = Pat(0x30);
    rel.nf = Pat(0x40);
    bb.releases.push_back(rel);
    bb.witnesses.push_back(specie::tx::ReleaseWitness{});
    return bb;
  };
  const uint64_t kCorrect = specie::tx::Emission(kPostRamp) + specie_release_fee(kPostRamp, 40000);
  const uint64_t kOldPayout = specie::tx::Emission(kPostRamp);

  const specie::tx::BlockBody bb_correct = make_body(kCorrect);
  const std::vector<uint8_t> honest_effects = EffectsOf({}, bb_correct, kPostRamp);
  BOOST_REQUIRE_EQUAL(honest_effects.size(), 4u + 1u * 49u);
  const specie::ledger::Word r_single = ProbeRoot(tmp / "probe", {}, bb_correct, kPostRamp);

  auto run_arm = [&](uint64_t coinbase_amount, const std::string& tag) -> specie::chainstate::CommitResult {
    const specie::tx::BlockBody bb = make_body(coinbase_amount);
    const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
    specie::chainstate::BridgeState bridge;
    BOOST_REQUIRE(bridge.RegisterChain(Pat(0x70), Pat(0x11)));
    BOOST_REQUIRE(bridge.CreditReserve(Pat(0x70), 500000));
    specie::chainstate::BodyStore bodies(tmp / ("blocks-" + tag));
    specie::storage::BlockDB db(tmp / ("blockdb-" + tag), false, true);
    specie::ledger::CoinState eng(tmp / ("coinstate-" + tag));
    specie::chainstate::BlockCommit commit(bodies, db, eng);
    commit.SetBridge(&bridge);
    const specie::tx::Word bd = BdOf(bb, kPostRamp);
    const auto projected = bridge.ProjectedRootFor(bb, ExactFee, bd, kPostRamp);
    BOOST_REQUIRE(projected.has_value());
    std::array<uint8_t, 32> block_hash{};
    block_hash.fill(0x5A);
    return commit.Connect(kPostRamp,
                          specie::consensus::BASE_FEE_GENESIS,
                          block_hash,
                          std::span<const uint8_t>(r_single.data(), r_single.size()),
                          std::span<const uint8_t>(projected->data(), projected->size()),
                          std::span<const uint8_t>(bd.data(), bd.size()),
                          kMakeEntry,
                          body,
                          honest_effects,
                          {});
  };

  const auto ok = run_arm(kCorrect, "ok");
  BOOST_CHECK_MESSAGE(ok == specie::chainstate::CommitResult::OK,
                      "coinbase = emission + n_releases*F_FEE must CONNECT (weld 7) — got " << static_cast<int>(ok));
  const auto bad = run_arm(kOldPayout, "bad");
  BOOST_CHECK_MESSAGE(bad == specie::chainstate::CommitResult::VALUE_FAIL,
                      "coinbase = emission (missing the release fee) must be VALUE_FAIL (weld 7) — got "
                          << static_cast<int>(bad));

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(unwired_sink_refuses_forged_pending_effects) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-unwired-sink-failclosed";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.stateRoot = U384(rgen);
  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x19);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;
  blk1.stateRoot = U384(rgen);

  specie::tx::BlockBody clean;
  clean.coinbase.push_back({specie::tx::Emission(1), Pat(0x20)});
  const std::vector<uint8_t> clean_body = specie::tx::SerializeBlockBody(clean);
  std::vector<uint8_t> forged_effects(4 + 49, 0x00);
  forged_effects[0] = 1;
  forged_effects[4] = 0x00;
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);

  sink.SetPendingPayload(key, clean_body, forged_effects);
  const Result r = sink.OnConnect(blk1);
  BOOST_CHECK_MESSAGE(r == Result::BODY_MISMATCH,
                      "unwired sink (no pending verifier) must fail closed instead of trusting caller effects; got "
                          << static_cast<int>(r));
  BOOST_CHECK_MESSAGE(eng.Root() == specie::ledger::Word(eng.PersistedRoot()),
                      "unwired sink refusal must leave coin state untouched");

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_SUITE_END()
