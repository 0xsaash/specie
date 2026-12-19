// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the durable bridge registry and nullifier engines behind BridgeState.
// bridgeRoot is live: BlockCommit calls BridgeState::ApplyBlock, and a block is refused with
// BRIDGE_MISMATCH unless the recomputed root equals the header's. Covers root movement on register
// and credit, checkpoint/revert, snapshot persistence and corruption refusal, reorg rewind and
// retention limits, and release rules (gross debit, replay, floor, cap, ramp, unregistered chain).
// Ops in one block run in order, so a lock earlier in the block can fund a same-block release.
// The key case is empty_bridge_root_equals_the_genesis_constant: the engine's empty root must equal
// the genesis constant that consensus pins, or every block would be rejected.
#include <chainstate/bridge_state.hpp>
#include <chainstate/block_transition.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/bridge_release_gate.hpp>
#include <ledger/word_codec.h>
#include <tx/transaction.hpp>
#include <tx/release_batch.hpp>
#include <chainstate/chainparams.hpp>

#include <boost/test/unit_test.hpp>

#include <filesystem>
#include <fstream>
#include <functional>
#include <iterator>

using specie::chainstate::BridgeState;
using specie::tx::Word;
namespace sfs = std::filesystem;

static constexpr uint64_t kPostRamp = specie::consensus::AGG_LAG + 1;

namespace {

inline specie::tx::Word BdOf(const specie::tx::BlockBody& bb) {
  std::vector<specie::chainstate::TransitionOp> ops;
  if (!specie::chainstate::BuildBlockOps({}, bb, specie::consensus::AGG_LAG + 1, ops))
    return specie::tx::Word{};
  return specie::chainstate::ComputeBridgeOpDigest(ops);
}

Word W(uint8_t seed) {
  Word w{};
  for (size_t i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(seed + i);
  return w;
}

sfs::path FreshDir(const char* name) {
  const sfs::path d = sfs::temp_directory_path() / name;
  sfs::remove_all(d);
  return d;
}

}

static const std::array<uint8_t, 32> kBlockHash = [] {
  std::array<uint8_t, 32> h{};
  for (int i = 0; i < 32; ++i)
    h[i] = static_cast<uint8_t>(0xC0 + i);
  return h;
}();

BOOST_AUTO_TEST_SUITE(bridge_state)

BOOST_AUTO_TEST_CASE(empty_bridge_root_equals_the_genesis_constant) {
  BridgeState bs;
  for (const auto& p : {specie::chainstate::ChainParams::CreateMainNet(),
                        specie::chainstate::ChainParams::CreateTestNet(),
                        specie::chainstate::ChainParams::CreateRegTest()}) {
    Word genesis_bridge{};
    const auto& gb = p->GenesisBlock().bridgeRoot;
    std::copy(gb.begin(), gb.end(), genesis_bridge.begin());
    BOOST_CHECK_MESSAGE(
        bs.BridgeRoot(Word{}) == genesis_bridge,
        "the empty registry+nullifier fold MUST equal the genesis bridgeRoot constant — if it does not, "
        "flipping bridgeRoot to a live recomputed root would reject every block on the network at once");
  }

  BOOST_CHECK_MESSAGE(
      bs.BridgeStateRoot() != Word{},
      "the empty-bridge root must not be ZERO12 — the sentinel seeding is what makes it non-zero, and a "
      "zero here would mean the sentinels were lost");
  BOOST_CHECK(bs.RegistryRoot() != Word{});
  BOOST_CHECK(bs.NullifierRoot() != Word{});
}

BOOST_AUTO_TEST_CASE(register_and_credit_move_the_root) {
  BridgeState bs;
  const Word before = bs.BridgeStateRoot();
  const Word cid = W(0x21);

  BOOST_CHECK(!bs.IsRegistered(cid));
  BOOST_REQUIRE(bs.RegisterChain(cid, Word{}));
  BOOST_CHECK(bs.IsRegistered(cid));
  BOOST_CHECK_MESSAGE(bs.BridgeStateRoot() != before, "registering a chain must move the bridge root");

  const Word after_reg = bs.BridgeStateRoot();
  BOOST_REQUIRE(bs.CreditReserve(cid, 300000));
  BOOST_CHECK_EQUAL(bs.Balance(cid), 300000u);
  BOOST_CHECK_MESSAGE(
      bs.BridgeStateRoot() != after_reg,
      "crediting a reserve must move the root — the balance lives in the committed leaf, not beside it");

  const Word held = bs.BridgeStateRoot();
  BOOST_CHECK(!bs.RegisterChain(cid, Word{}));
  BOOST_CHECK(bs.BridgeStateRoot() == held);
}

BOOST_AUTO_TEST_CASE(checkpoint_and_revert_restore_the_root_exactly) {
  BridgeState bs;
  const Word cid = W(0x31);
  BOOST_REQUIRE(bs.RegisterChain(cid, Word{}));
  BOOST_REQUIRE(bs.CreditReserve(cid, 250000));

  const Word tip = bs.BridgeStateRoot();
  const auto mark = bs.Checkpoint();

  BOOST_REQUIRE(bs.RegisterChain(W(0x41), Word{}));
  BOOST_REQUIRE(bs.CreditReserve(cid, 7777));
  BOOST_CHECK_MESSAGE(bs.BridgeStateRoot() != tip, "the mutations must move the root or the revert is vacuous");

  bs.RevertTo(mark);
  BOOST_CHECK_MESSAGE(bs.BridgeStateRoot() == tip,
                      "revert must restore the root EXACTLY — a revert that restored the same logical contents under a "
                      "different root would leave this node computing a bridge root nobody else does");
  BOOST_CHECK_EQUAL(bs.Balance(cid), 250000u);
  BOOST_CHECK(!bs.IsRegistered(W(0x41)));
}

BOOST_AUTO_TEST_CASE(snapshot_round_trips_through_a_reopen) {
  const sfs::path dir = FreshDir("specie-bridge-state-roundtrip");
  BridgeState::RegParams pa{}, pb{};
  pa.burn_contract = W(0x51);
  pa.release_vk_commit = W(0x52);
  pb.burn_contract = W(0x61);
  pb.release_vk_commit = W(0x62);
  Word cid_a{}, cid_b{};
  Word expected{};
  {
    BridgeState bs(dir);
    BOOST_CHECK(bs.IsDurable());
    cid_a = bs.SeedRegParamsForTest(pa);
    cid_b = bs.SeedRegParamsForTest(pb);
    BOOST_REQUIRE(bs.CreditReserve(cid_a, 300000));
    BOOST_REQUIRE(bs.CreditReserve(cid_b, 250000));
    expected = bs.BridgeStateRoot();
    BOOST_REQUIRE(bs.Persist(7, kBlockHash));
  }
  {
    BridgeState reopened(dir);
    BOOST_CHECK_MESSAGE(reopened.BridgeStateRoot() == expected,
                        "a reopened snapshot must reproduce the root bit for bit");
    BOOST_CHECK_EQUAL(reopened.Balance(cid_a), 300000u);
    BOOST_CHECK_EQUAL(reopened.Balance(cid_b), 250000u);

    const Word cid_c = W(0x71);
    BOOST_REQUIRE(reopened.RegisterChain(cid_c, Word{}));
    BOOST_CHECK_MESSAGE(reopened.IsRegistered(cid_a) && reopened.IsRegistered(cid_b),
                        "registering after a reload must not clobber an existing chain — that is what a lost H does");
    BOOST_CHECK(reopened.IsRegistered(cid_c));
    BOOST_CHECK_EQUAL(reopened.Balance(cid_a), 300000u);
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(absent_snapshot_is_genesis_not_a_failure) {
  const sfs::path dir = FreshDir("specie-bridge-state-fresh");
  BridgeState fresh(dir);
  BridgeState in_mem;
  BOOST_CHECK_MESSAGE(fresh.BridgeStateRoot() == in_mem.BridgeStateRoot(),
                      "a durable state with no snapshot yet must equal the empty in-memory state");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(truncated_snapshot_does_not_half_load) {
  const sfs::path dir = FreshDir("specie-bridge-state-torn");
  {
    BridgeState bs(dir);
    BridgeState::RegParams p{};
    p.burn_contract = W(0x81);
    p.release_vk_commit = W(0x82);
    const Word cid = bs.SeedRegParamsForTest(p);
    BOOST_REQUIRE(bs.CreditReserve(cid, 300000));
    BOOST_REQUIRE(bs.Persist(3, kBlockHash));
  }
  const sfs::path snap = dir / "bridge.dat";
  const auto full = sfs::file_size(snap);
  BOOST_REQUIRE(full > 32);
  sfs::resize_file(snap, full / 2);

  BridgeState torn(dir);
  BridgeState in_mem;
  BOOST_CHECK_MESSAGE(
      torn.BridgeStateRoot() == in_mem.BridgeStateRoot(),
      "a torn snapshot must leave the engine at the EMPTY state — a partially applied load would give a "
      "plausible root that diverges from every other node");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_credited_reserve_moves_the_root_off_the_stamped_constant) {
  const auto params = specie::chainstate::ChainParams::CreateRegTest();
  Word constant{};
  const auto& gb = params->GenesisBlock().bridgeRoot;
  std::copy(gb.begin(), gb.end(), constant.begin());

  BridgeState bs;
  BOOST_REQUIRE(bs.BridgeRoot(Word{}) == constant);

  const Word chain = W(0x91);
  BOOST_REQUIRE(bs.RegisterChain(chain, Word{}));
  BOOST_CHECK_MESSAGE(
      bs.BridgeStateRoot() != constant,
      "a registered chain already puts the bridge state off the constant — so even op-5 alone breaks the "
      "unconditional stamp");

  BOOST_REQUIRE(bs.CreditReserve(chain, 300000));
  BOOST_CHECK_MESSAGE(
      bs.BridgeStateRoot() != constant,
      "after a lock credits the reserve the correct bridgeRoot is NOT the empty constant — the node would "
      "still stamp the constant, and the fold's weld demands the advanced value, so the block is "
      "unprovable");
}

BOOST_AUTO_TEST_CASE(crediting_and_the_root_flip_are_one_change) {
  const auto params = specie::chainstate::ChainParams::CreateRegTest();
  Word constant{};
  const auto& gb = params->GenesisBlock().bridgeRoot;
  std::copy(gb.begin(), gb.end(), constant.begin());

  BridgeState credited;
  const Word chain = W(0xA1);
  BOOST_REQUIRE(credited.RegisterChain(chain, Word{}));
  BOOST_REQUIRE(credited.CreditReserve(chain, 210000));

  BridgeState uncredited;

  BOOST_CHECK_MESSAGE(
      uncredited.BridgeRoot(Word{}) == constant,
      "an uncredited state still folds to the constant — so 'flip the root' alone publishes a stale value");
  BOOST_CHECK_MESSAGE(credited.BridgeStateRoot() != uncredited.BridgeStateRoot(),
                      "and a credited state does not — the two halves disagree, so landing either without the other "
                      "publishes a root that does not describe the block's own effects");
}

BOOST_AUTO_TEST_CASE(restoring_a_parent_snapshot_rewinds_the_root_exactly) {
  BridgeState bs;
  const Word parent = W(0xB1), child = W(0xB2);
  const Word chain = W(0xC1);
  BOOST_REQUIRE(bs.RegisterChain(chain, Word{}));
  BOOST_REQUIRE(bs.CreditReserve(chain, 300000));
  const Word at_parent = bs.BridgeStateRoot();
  BOOST_REQUIRE(bs.SnapshotFor(parent));

  BOOST_REQUIRE(bs.CreditReserve(chain, 50000));
  BOOST_REQUIRE(bs.SnapshotFor(child));
  BOOST_CHECK_MESSAGE(bs.BridgeStateRoot() != at_parent, "the child must move the root, or the rewind is vacuous");

  BOOST_REQUIRE(bs.RestoreTo(parent));
  BOOST_CHECK_MESSAGE(bs.BridgeStateRoot() == at_parent,
                      "restoring the parent snapshot must reproduce its root EXACTLY — a near-miss is a bridgeRoot no "
                      "other node computes, i.e. a fork rather than a failing test");
  BOOST_CHECK_EQUAL(bs.Balance(chain), 300000u);
}

BOOST_AUTO_TEST_CASE(restore_discards_snapshots_of_disconnected_blocks) {
  BridgeState bs;
  const Word a = W(0xD1), b = W(0xD2);
  BOOST_REQUIRE(bs.RegisterChain(W(0xE1), Word{}));
  BOOST_REQUIRE(bs.SnapshotFor(a));
  BOOST_REQUIRE(bs.RegisterChain(W(0xE2), Word{}));
  BOOST_REQUIRE(bs.SnapshotFor(b));

  BOOST_REQUIRE(bs.HasSnapshot(b));
  BOOST_REQUIRE(bs.RestoreTo(a));
  BOOST_CHECK_MESSAGE(!bs.HasSnapshot(b),
                      "the disconnected block's snapshot must be dropped — otherwise a later restore could revive the "
                      "state of a block no longer on the chain");
  BOOST_CHECK(bs.HasSnapshot(a));
}

BOOST_AUTO_TEST_CASE(snapshot_blob_roundtrip_is_readonly_and_rejects_corrupt) {
  BridgeState bs;
  const Word h1 = W(0xC1), h2 = W(0xC2), missing = W(0xC3);
  BOOST_CHECK(!bs.SnapshotBlobFor(missing).has_value());

  BridgeState::RegParams p1{};
  p1.burn_contract = W(0x11);
  p1.anchor_genesis = W(0x12);
  p1.release_vk_commit = W(0x13);
  const Word cid1 = bs.SeedRegParamsForTest(p1);
  BOOST_REQUIRE(bs.CreditReserve(cid1, 500'000));
  const Word root_at_h1 = bs.BridgeStateRoot();
  BOOST_REQUIRE(bs.SnapshotFor(h1));

  // Advance live state further; copying h1's blob must not mutate bs.
  BOOST_REQUIRE(bs.CreditReserve(cid1, 250'000));
  const Word root_at_h2 = bs.BridgeStateRoot();
  BOOST_REQUIRE(root_at_h2 != root_at_h1);
  BOOST_REQUIRE(bs.SnapshotFor(h2));

  const auto blob = bs.SnapshotBlobFor(h1);
  BOOST_REQUIRE(blob.has_value());
  BOOST_CHECK_EQUAL(bs.Balance(cid1), 750'000u);
  BOOST_CHECK(bs.BridgeStateRoot() == root_at_h2);

  BridgeState scratch;
  BOOST_REQUIRE(scratch.LoadSnapshotBlob(*blob));
  BOOST_CHECK_EQUAL(scratch.Balance(cid1), 500'000u);
  BOOST_CHECK(scratch.BridgeStateRoot() == root_at_h1);
  const auto rw = scratch.RegWordsFor(cid1);
  BOOST_REQUIRE(rw.has_value());
  BOOST_CHECK(rw->vk_commit == p1.release_vk_commit && rw->burn_contract == p1.burn_contract);

  std::vector<uint8_t> corrupt = *blob;
  corrupt[0] ^= 0xFF;
  BridgeState bad;
  BOOST_CHECK(!bad.LoadSnapshotBlob(corrupt));
  BOOST_CHECK(!bad.LoadSnapshotBlob({}));
}

BOOST_AUTO_TEST_CASE(reg_words_survive_reopen_and_reverse_on_disconnect) {
  const sfs::path dir = FreshDir("specie-bridge-regwords-reorg");
  const Word vk_a = W(0xA0), bc_a = W(0xB0), vk_b = W(0xA1), bc_b = W(0xB1);
  BridgeState::RegParams pa{};
  pa.release_vk_commit = vk_a;
  pa.burn_contract = bc_a;
  BridgeState::RegParams pb{};
  pb.release_vk_commit = vk_b;
  pb.burn_contract = bc_b;
  Word cid_a{}, cid_b{};
  {
    BridgeState bs(dir);
    cid_a = bs.SeedRegParamsForTest(pa);
    BOOST_REQUIRE(bs.SnapshotFor(W(0x01)));
    cid_b = bs.SeedRegParamsForTest(pb);
    BOOST_REQUIRE(bs.SnapshotFor(W(0x02)));
    BOOST_REQUIRE(cid_a != cid_b);

    BOOST_REQUIRE(bs.RestoreTo(W(0x01)));
    BOOST_CHECK_MESSAGE(
        !bs.RegWordsFor(cid_b).has_value(),
        "a rolled-back registration's reg-Words must drop on disconnect — not in bridgeRoot, so only this "
        "test catches it; a stale root-of-trust survives an op-5 reorg otherwise");
    const auto ra = bs.RegWordsFor(cid_a);
    BOOST_REQUIRE(ra.has_value());
    BOOST_CHECK(ra->vk_commit == vk_a && ra->burn_contract == bc_a);
    BOOST_REQUIRE(bs.Persist(1, kBlockHash));
  }
  {
    BridgeState reopened(dir);
    const auto ra = reopened.RegWordsFor(cid_a);
    BOOST_REQUIRE_MESSAGE(ra.has_value(), "reg-Words must survive Persist/reopen (Encode section v2)");
    BOOST_CHECK(ra->vk_commit == vk_a && ra->burn_contract == bc_a);
    BOOST_CHECK_MESSAGE(!reopened.RegWordsFor(cid_b).has_value(),
                        "the disconnected chain's reg-Words stay gone across the reopen too");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(corrupted_reg_words_section_is_refused_on_reopen) {
  const sfs::path dir = FreshDir("specie-bridge-regwords-selfcert");
  BridgeState::RegParams pa{};
  pa.release_vk_commit = W(0xA0);
  pa.burn_contract = W(0xB0);
  Word cid{};
  {
    BridgeState bs(dir);
    cid = bs.SeedRegParamsForTest(pa);
    BOOST_REQUIRE(bs.Persist(1, kBlockHash));
  }
  {
    BridgeState clean(dir);
    BOOST_REQUIRE_MESSAGE(clean.BindingOnDisk().present, "clean bridge file is adopted");
    BOOST_REQUIRE_MESSAGE(clean.RegWordsFor(cid).has_value(), "clean reopen restores the reg-Words");
  }
  const sfs::path file = dir / "bridge.dat";
  {
    std::vector<uint8_t> raw;
    {
      std::ifstream in(file, std::ios::binary);
      raw.assign(std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>());
    }
    BOOST_REQUIRE(raw.size() > 8);
    raw[raw.size() - 6] ^= 0xff;
    {
      std::ofstream out(file, std::ios::binary | std::ios::trunc);
      out.write(reinterpret_cast<const char*>(raw.data()), static_cast<std::streamsize>(raw.size()));
    }
  }
  {
    BridgeState reopened(dir);
    BOOST_CHECK_MESSAGE(!reopened.BindingOnDisk().present,
                        "a corrupted reg-Words section must be REFUSED (self-cert: derived chain_id != stored key)");
    BOOST_CHECK_MESSAGE(!reopened.RegWordsFor(cid).has_value(),
                        "the refused load leaves the state empty — no wrong vk/bc served to release verification");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(reg_words_count_or_trailing_corruption_is_refused_on_reopen) {
  const sfs::path dir = FreshDir("specie-bridge-regwords-coverage");
  const sfs::path file = dir / "bridge.dat";
  BridgeState::RegParams pa{};
  pa.release_vk_commit = W(0xA1);
  pa.burn_contract = W(0xB1);
  Word cid{};
  constexpr size_t kEntryBytes = 7 * 48 + 8;

  auto persist_one = [&] {
    sfs::remove(file);
    BridgeState bs(dir);
    cid = bs.SeedRegParamsForTest(pa);
    BOOST_REQUIRE(bs.Persist(1, kBlockHash));
  };
  auto read_raw = [&] {
    std::ifstream in(file, std::ios::binary);
    return std::vector<uint8_t>(std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>());
  };
  auto write_raw = [&](const std::vector<uint8_t>& r) {
    std::ofstream out(file, std::ios::binary | std::ios::trunc);
    out.write(reinterpret_cast<const char*>(r.data()), static_cast<std::streamsize>(r.size()));
  };

  persist_one();
  {
    BridgeState clean(dir);
    BOOST_REQUIRE_MESSAGE(clean.BindingOnDisk().present, "clean bridge file is adopted");
    BOOST_REQUIRE(clean.RegWordsFor(cid).has_value());
  }

  persist_one();
  {
    std::vector<uint8_t> raw = read_raw();
    BOOST_REQUIRE(raw.size() > kEntryBytes + 8);
    const std::vector<uint8_t> entry(raw.end() - kEntryBytes, raw.end());
    const size_t cpos = raw.size() - kEntryBytes - 8;
    raw[cpos] = 2;
    for (int i = 1; i < 8; ++i)
      raw[cpos + i] = 0;
    raw.insert(raw.end(), entry.begin(), entry.end());
    write_raw(raw);
  }
  {
    BridgeState reopened(dir);
    BOOST_CHECK_MESSAGE(!reopened.BindingOnDisk().present,
                        "a duplicate reg-Words key (declared count > distinct entries) must be REFUSED");
    BOOST_CHECK_MESSAGE(!reopened.RegWordsFor(cid).has_value(),
                        "the refused load leaves the state empty — no half-trusted bridge served");
  }

  persist_one();
  {
    std::vector<uint8_t> raw = read_raw();
    raw.insert(raw.end(), {0xDE, 0xAD, 0xBE, 0xEF});
    write_raw(raw);
  }
  {
    BridgeState reopened(dir);
    BOOST_CHECK_MESSAGE(!reopened.BindingOnDisk().present,
                        "trailing bytes after the reg-Words section must be REFUSED");
  }

  // Drop the reg-Words entry and set nrw = 0 while leaving the registry tree and binding root intact.
  persist_one();
  {
    std::vector<uint8_t> raw = read_raw();
    BOOST_REQUIRE(raw.size() > kEntryBytes + 8);
    const size_t cpos = raw.size() - kEntryBytes - 8;
    for (int i = 0; i < 8; ++i)
      raw[cpos + i] = 0;
    raw.resize(cpos + 8);
    write_raw(raw);
  }
  {
    BridgeState reopened(dir);
    BOOST_CHECK_MESSAGE(!reopened.BindingOnDisk().present,
                        "a bridge.dat missing reg-Words for a registered chain must be REFUSED so startup rebuilds");
    BOOST_CHECK_MESSAGE(!reopened.IsRegistered(cid) && !reopened.RegWordsFor(cid).has_value(),
                        "refusing a bridge.dat with missing reg-Words must reset the live state to empty");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_reorg_beyond_retention_fails_rather_than_guessing) {
  BridgeState bs;
  const Word ancient = W(0xF1);
  BOOST_REQUIRE(bs.RegisterChain(W(0xF2), Word{}));
  BOOST_REQUIRE(bs.SnapshotFor(ancient));
  for (size_t i = 0; i < BridgeState::kSnapshotDepth + 2; ++i)
    BOOST_REQUIRE(bs.SnapshotFor(W(static_cast<uint8_t>(i))));

  BOOST_CHECK_MESSAGE(!bs.HasSnapshot(ancient), "retention must be bounded");
  BOOST_CHECK_MESSAGE(
      !bs.RestoreTo(ancient),
      "a restore beyond retention must return FALSE so the caller rebuilds — proceeding on whatever state "
      "happens to be loaded is how a node ends up computing a root nobody shares");
}

BOOST_AUTO_TEST_CASE(reconnecting_a_hash_replaces_its_snapshot) {
  BridgeState bs;
  const Word h = W(0x0A);
  const Word chain = W(0x0B);
  BOOST_REQUIRE(bs.RegisterChain(chain, Word{}));
  BOOST_REQUIRE(bs.SnapshotFor(h));

  BOOST_REQUIRE(bs.CreditReserve(chain, 210000));
  const Word after = bs.BridgeStateRoot();
  BOOST_REQUIRE(bs.SnapshotFor(h));

  BOOST_REQUIRE(bs.CreditReserve(chain, 999));
  BOOST_REQUIRE(bs.RestoreTo(h));
  BOOST_CHECK_MESSAGE(bs.BridgeStateRoot() == after,
                      "the LATEST snapshot for a hash must win — a stale duplicate would rewind to the wrong state");
}

namespace {

specie::tx::SpecieTransaction RegisterTx(uint8_t tag) {
  using namespace specie::consensus;
  specie::tx::SpecieTransaction t;
  t.version = TX_VERSION_BRIDGE_REGISTER;
  t.reg_params.anchor_genesis = W(0x90);
  t.reg_params.burn_contract = W(tag);
  t.reg_params.envelope_version = 1;
  return t;
}

specie::tx::SpecieTransaction LockTx(const specie::tx::Word& chain_id, uint64_t a_lock) {
  specie::tx::SpecieTransaction t;
  t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
  t.chain_id = chain_id;
  t.a_lock = a_lock;
  t.mint_selector = 7;
  t.dest = W(0x71);
  t.nonce = W(0x72);
  return t;
}

auto ExactFee = [](const specie::tx::SpecieTransaction&) -> uint64_t {
  return static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS);
};

}

BOOST_AUTO_TEST_CASE(apply_registers_a_chain_and_moves_the_root) {
  BridgeState b;
  const specie::tx::Word empty_root = b.BridgeStateRoot();

  specie::tx::BlockBody bb;
  const auto reg = RegisterTx(0x10);
  const specie::tx::Word cid = specie::tx::RegParamsChainId(reg.reg_params);
  bb.txs.push_back(reg);

  BOOST_REQUIRE(!b.IsRegistered(cid));
  BOOST_CHECK(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  BOOST_CHECK_MESSAGE(b.IsRegistered(cid), "op-5 splices the registry leaf for the DERIVED chain_id");
  BOOST_CHECK_MESSAGE(b.BridgeStateRoot() != empty_root,
                      "and bridgeRoot MOVES — the header field is live, not still pinned to the empty-bridge constant");
  BOOST_CHECK_EQUAL(b.Balance(cid), 0u);
}

BOOST_AUTO_TEST_CASE(apply_credits_a_lock_only_into_a_registered_chain) {
  BridgeState b;
  const auto reg = RegisterTx(0x20);
  const specie::tx::Word cid = specie::tx::RegParamsChainId(reg.reg_params);

  {
    const specie::tx::Word before = b.BridgeStateRoot();
    specie::tx::BlockBody bb;
    bb.txs.push_back(LockTx(cid, 300000));
    BOOST_CHECK(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::NotRegistered);
    BOOST_CHECK_MESSAGE(b.BridgeStateRoot() == before, "a rejected lock leaves the bridge byte-identical");
  }
  {
    specie::tx::BlockBody bb;
    bb.txs.push_back(reg);
    BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  }
  {
    specie::tx::BlockBody bb;
    bb.txs.push_back(LockTx(cid, 300000));
    BOOST_CHECK(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
    BOOST_CHECK_EQUAL(b.Balance(cid), 300000u);
  }
}

BOOST_AUTO_TEST_CASE(a_duplicate_registration_is_refused_and_changes_nothing) {
  BridgeState b;
  specie::tx::BlockBody bb;
  bb.txs.push_back(RegisterTx(0x30));
  BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  const specie::tx::Word after_first = b.BridgeStateRoot();

  BOOST_CHECK(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Duplicate);
  BOOST_CHECK_MESSAGE(
      b.BridgeStateRoot() == after_first,
      "a duplicate registration must not perturb the registry — a second leaf for one chain would give it "
      "two reserves");
}

// A block that registers the same chain twice is refused as a whole, even when the second
// registration comes after K-2 locks to the chain the first one registered: nothing the block did
// before the duplicate survives. Without the second registration the same block applies.
BOOST_AUTO_TEST_CASE(a_chain_registered_twice_in_one_block_refuses_the_whole_block) {
  const size_t K = static_cast<size_t>(specie::consensus::MAX_BRIDGE_PROOFS);
  const auto reg = RegisterTx(0x31);
  const auto cid = specie::tx::RegParamsChainId(reg.reg_params);
  specie::tx::BlockBody bb;
  bb.txs.push_back(reg);
  for (size_t i = 0; i < K - 2; ++i)
    bb.txs.push_back(LockTx(cid, 100000 + i));
  {
    BridgeState control;
    BOOST_REQUIRE(control.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
    BOOST_CHECK(control.IsRegistered(cid));
    BOOST_CHECK_EQUAL(control.Balance(cid), 100000u * (K - 2) + (K - 2) * (K - 3) / 2);
  }
  bb.txs.push_back(reg);
  BOOST_REQUIRE_EQUAL(bb.txs.size(), K);
  BridgeState b;
  const specie::tx::Word root0 = b.BridgeStateRoot();
  BOOST_CHECK(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Duplicate);
  BOOST_CHECK_MESSAGE(b.BridgeStateRoot() == root0, "the refused block left no registration and no reserve behind");
  BOOST_CHECK(!b.IsRegistered(cid));
  BOOST_CHECK_EQUAL(b.Balance(cid), 0u);
}

BOOST_AUTO_TEST_CASE(a_short_registration_burn_is_refused) {
  BridgeState b;
  specie::tx::BlockBody bb;
  bb.txs.push_back(RegisterTx(0x40));
  const specie::tx::Word before = b.BridgeStateRoot();
  const auto short_fee = [](const specie::tx::SpecieTransaction&) -> uint64_t {
    return static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS) - 1;
  };
  BOOST_CHECK(b.ApplyBlock(bb, short_fee, kPostRamp) == BridgeState::ApplyError::FeeInsufficient);
  BOOST_CHECK(b.BridgeStateRoot() == before);
}

BOOST_AUTO_TEST_CASE(a_block_whose_second_op_fails_rewinds_the_first) {
  BridgeState b;
  const specie::tx::Word before = b.BridgeStateRoot();

  specie::tx::BlockBody bb;
  bb.txs.push_back(RegisterTx(0x50));
  bb.txs.push_back(LockTx(W(0xEE), 300000));
  BOOST_CHECK(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::NotRegistered);
  BOOST_CHECK_MESSAGE(
      b.BridgeStateRoot() == before,
      "the FIRST op's registry splice must be rewound too — the checkpoint spans the whole block, not each op");
  BOOST_CHECK(!b.IsRegistered(specie::tx::RegParamsChainId(RegisterTx(0x50).reg_params)));
  BOOST_CHECK_MESSAGE(!b.RegWordsFor(specie::tx::RegParamsChainId(RegisterTx(0x50).reg_params)).has_value(),
                      "the refused registration's verifier words are dropped with its registry leaf");
}

BOOST_AUTO_TEST_CASE(projection_answers_without_advancing_the_live_state) {
  BridgeState b;
  const specie::tx::Word before = b.BridgeStateRoot();
  specie::tx::BlockBody bb;
  bb.txs.push_back(RegisterTx(0x60));

  const auto projected = b.ProjectedRootFor(bb, ExactFee, BdOf(bb), kPostRamp);
  BOOST_REQUIRE(projected.has_value());
  BOOST_CHECK_MESSAGE(b.BridgeStateRoot() == before,
                      "projecting must not mutate the live bridge — a mint assembles templates that are never mined");
  BOOST_CHECK_MESSAGE(*projected != before, "and the projected root must actually differ, else it proves nothing");

  BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  BOOST_CHECK_MESSAGE(b.BridgeRoot(BdOf(bb)) == *projected,
                      "ProjectedRootFor == the post-apply root; if these ever diverge the mint stamps a header its own "
                      "connect gate refuses");

  specie::tx::BlockBody bad;
  bad.txs.push_back(LockTx(W(0xEE), 1));
  BOOST_CHECK(!b.ProjectedRootFor(bad, ExactFee, BdOf(bad), kPostRamp).has_value());
}

BOOST_AUTO_TEST_CASE(a_reorg_rewinds_a_registration_and_its_credit) {
  BridgeState b;
  const specie::tx::Word root_genesis = b.BridgeStateRoot();
  const specie::tx::Word hash_a = W(0xA1), hash_b = W(0xB2);

  const auto reg = RegisterTx(0x70);
  const specie::tx::Word cid = specie::tx::RegParamsChainId(reg.reg_params);

  BOOST_REQUIRE(b.SnapshotFor(hash_a));
  {
    specie::tx::BlockBody bb;
    bb.txs.push_back(reg);
    BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  }
  const specie::tx::Word root_a = b.BridgeStateRoot();
  BOOST_REQUIRE(b.IsRegistered(cid));
  BOOST_REQUIRE(root_a != root_genesis);

  BOOST_REQUIRE(b.SnapshotFor(hash_b));
  {
    specie::tx::BlockBody bb;
    bb.txs.push_back(LockTx(cid, 300000));
    BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  }
  const specie::tx::Word root_b = b.BridgeStateRoot();
  BOOST_REQUIRE_EQUAL(b.Balance(cid), 300000u);
  BOOST_REQUIRE(root_b != root_a);

  BOOST_REQUIRE_MESSAGE(b.RestoreTo(hash_b), "B's pre-state must be retained");
  BOOST_CHECK_MESSAGE(b.BridgeStateRoot() == root_a, "disconnecting B returns the bridge to A's post-state EXACTLY");
  BOOST_CHECK_MESSAGE(b.Balance(cid) == 0u, "the credit is gone");
  BOOST_CHECK_MESSAGE(b.IsRegistered(cid), "but the registration A made survives — only B was undone");

  BOOST_REQUIRE_MESSAGE(b.RestoreTo(hash_a), "A's pre-state must be retained");
  BOOST_CHECK_MESSAGE(
      b.BridgeStateRoot() == root_genesis,
      "disconnecting A returns the bridge to GENESIS exactly — not merely to a state with the same logical "
      "contents, but to the same ROOT, which is what consensus compares");
  BOOST_CHECK_MESSAGE(!b.IsRegistered(cid), "and the chain is unregistered again");

  BOOST_REQUIRE(b.SnapshotFor(hash_a));
  {
    specie::tx::BlockBody bb;
    bb.txs.push_back(reg);
    BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  }
  BOOST_CHECK_MESSAGE(b.BridgeStateRoot() == root_a,
                      "re-connecting the same registration reproduces the SAME root — the registry is insertion-order "
                      "sensitive, so a rewind that left any residue would show up here as a different value");
}

BOOST_AUTO_TEST_CASE(a_reorg_deeper_than_retention_cannot_be_unwound) {
  BridgeState b;
  const specie::tx::Word oldest = W(0x01);
  BOOST_REQUIRE(b.SnapshotFor(oldest));
  for (size_t i = 0; i < BridgeState::kSnapshotDepth; ++i)
    BOOST_REQUIRE(b.SnapshotFor(W(static_cast<uint8_t>(0x02 + (i % 200)))));

  BOOST_CHECK_MESSAGE(!b.HasSnapshot(oldest), "the oldest snapshot is evicted at the retention bound");
  BOOST_CHECK_MESSAGE(
      !b.RestoreTo(oldest),
      "and RestoreTo REFUSES rather than silently leaving the bridge ahead of the chain — the caller must "
      "rebuild, which is the sink's ENGINE_POISONED path");
}

namespace {
specie::tx::BlockRelease Rel(const specie::tx::Word& chain_id, uint64_t gross, uint8_t nf_tag) {
  specie::tx::BlockRelease r;
  r.chain_id = chain_id;
  r.gross = gross;
  r.dest = W(0xD0);
  r.nf = W(nf_tag);
  return r;
}
void AddRel(specie::tx::BlockBody& bb, const specie::tx::Word& chain_id, uint64_t gross, uint8_t nf_tag) {
  bb.releases.push_back(Rel(chain_id, gross, nf_tag));
  specie::tx::ReleaseWitness w;
  w.b_cnt = 1;
  bb.witnesses.push_back(std::move(w));
}
specie::tx::Word FundedChain(BridgeState& b, uint8_t tag, uint64_t balance) {
  const auto reg = RegisterTx(tag);
  const specie::tx::Word cid = specie::tx::RegParamsChainId(reg.reg_params);
  {
    specie::tx::BlockBody bb;
    bb.txs.push_back(reg);
    BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  }
  {
    specie::tx::BlockBody bb;
    bb.txs.push_back(LockTx(cid, balance));
    BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  }
  return cid;
}
}

BOOST_AUTO_TEST_CASE(a_release_debits_GROSS_not_net) {
  BridgeState b;
  const uint64_t start = 500'000, gross = 100'000;
  const specie::tx::Word cid = FundedChain(b, 0x80, start);
  BOOST_REQUIRE_EQUAL(b.Balance(cid), start);

  specie::tx::BlockBody bb;
  AddRel(bb, cid, gross, 0x11);
  BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);

  BOOST_CHECK_EQUAL(b.Balance(cid), start - gross);
}

BOOST_AUTO_TEST_CASE(a_replayed_nullifier_is_refused_and_changes_nothing) {
  BridgeState b;
  const specie::tx::Word cid = FundedChain(b, 0x81, 500'000);
  {
    specie::tx::BlockBody bb;
    AddRel(bb, cid, 100'000, 0x11);
    BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  }
  const specie::tx::Word after = b.BridgeStateRoot();
  const uint64_t bal = b.Balance(cid);

  specie::tx::BlockBody bb;
  AddRel(bb, cid, 100'000, 0x11);
  BOOST_CHECK(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::ReplayedNullifier);
  BOOST_CHECK_MESSAGE(
      b.BridgeStateRoot() == after && b.Balance(cid) == bal,
      "a replayed release must debit nothing — this is the anti-double-spend of the whole bridge-in path");
}

BOOST_AUTO_TEST_CASE(same_block_lock_funds_same_block_release) {
  BridgeState b;
  const uint64_t prior = 500'000;
  const specie::tx::Word cid = FundedChain(b, 0x88, prior);
  BOOST_REQUIRE_EQUAL(b.Balance(cid), prior);

  specie::tx::BlockBody bb;
  bb.txs.push_back(LockTx(cid, 500'000));
  AddRel(bb, cid, 600'000, 0x22);
  BOOST_CHECK(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  BOOST_CHECK_EQUAL(b.Balance(cid), prior + 500'000 - 600'000);
}

BOOST_AUTO_TEST_CASE(prior_funded_release_succeeds_with_a_same_block_lock) {
  BridgeState b;
  const uint64_t prior = 500'000;
  const specie::tx::Word cid = FundedChain(b, 0x89, prior);

  specie::tx::BlockBody bb;
  bb.txs.push_back(LockTx(cid, 200'000));
  AddRel(bb, cid, 100'000, 0x33);
  BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  BOOST_CHECK_EQUAL(b.Balance(cid), prior + 200'000 - 100'000);
}

BOOST_AUTO_TEST_CASE(an_unbacked_release_is_refused) {
  BridgeState b;
  const specie::tx::Word cid = FundedChain(b, 0x82, 300'000);
  const uint64_t bal = b.Balance(cid);
  specie::tx::BlockBody bb;
  AddRel(bb, cid, bal + 1, 0x22);
  const auto e = b.ApplyBlock(bb, ExactFee, kPostRamp);
  BOOST_CHECK_MESSAGE(e == BridgeState::ApplyError::ReserveUnderflow,
                      "releasing more than the reserve balance must fail with ReserveUnderflow");
  BOOST_CHECK_EQUAL(b.Balance(cid), bal);
}

BOOST_AUTO_TEST_CASE(a_below_floor_release_is_refused_before_the_applicator) {
  BridgeState b;
  const specie::tx::Word cid = FundedChain(b, 0x83, 500'000);
  const specie::tx::Word before = b.BridgeStateRoot();
  specie::tx::BlockBody bb;
  AddRel(bb, cid, 21015, 0x33);
  BOOST_CHECK_MESSAGE(
      b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::BelowFee,
      "the dust floor is the NODE's gate — apply_releases deliberately does not carry it, so it must fire here");
  BOOST_CHECK(b.BridgeStateRoot() == before);
}

BOOST_AUTO_TEST_CASE(an_over_cap_release_is_refused_with_its_own_reason) {
  BridgeState b;
  const uint64_t funded = 2u * static_cast<uint64_t>(specie::consensus::MAX_RELEASE_AMOUNT_UNITS);
  const specie::tx::Word cid = FundedChain(b, 0x84, funded);
  const specie::tx::Word before = b.BridgeStateRoot();
  const uint64_t over_cap_gross = static_cast<uint64_t>(specie::consensus::MAX_RELEASE_AMOUNT_UNITS) + 1;

  specie::tx::BlockBody bb;
  AddRel(bb, cid, over_cap_gross, 0x44);
  BOOST_CHECK_MESSAGE(
      b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::AmountLimitExceeded,
      "an over-cap release must surface AmountLimitExceeded, not be re-labelled BelowFee on the way out");
  BOOST_CHECK(b.BridgeStateRoot() == before);
}

BOOST_AUTO_TEST_CASE(a_ramp_release_is_inert_even_when_post_ramp_it_would_be_refused) {
  BridgeState b;
  const specie::tx::Word cid = FundedChain(b, 0x8A, 500'000);
  const specie::tx::Word before = b.BridgeStateRoot();
  const uint64_t bal = b.Balance(cid);

  specie::tx::BlockBody below;
  AddRel(below, cid, 21015, 0x51);
  specie::tx::BlockBody unreg;
  AddRel(unreg, W(0xEF), 100'000, 0x52);

  BOOST_REQUIRE(b.ApplyBlock(below, ExactFee, kPostRamp) == BridgeState::ApplyError::BelowFee);
  BOOST_REQUIRE(b.ApplyBlock(unreg, ExactFee, kPostRamp) == BridgeState::ApplyError::NotRegistered);
  BOOST_REQUIRE_MESSAGE(b.BridgeStateRoot() == before && b.Balance(cid) == bal,
                        "the refused releases must have debited nothing");

  for (uint64_t h = 1; h <= static_cast<uint64_t>(specie::consensus::AGG_LAG); ++h) {
    BOOST_CHECK_MESSAGE(b.ApplyBlock(below, ExactFee, h) == BridgeState::ApplyError::Ok,
                        "ramp height " << h
                                       << ": a below-floor release is inert (the fold empties the section) — the node "
                                          "must NOT reject a block the fold accepts");
    BOOST_CHECK_MESSAGE(b.ApplyBlock(unreg, ExactFee, h) == BridgeState::ApplyError::Ok,
                        "ramp height " << h << ": an unregistered-chain release is inert at ramp too");
    BOOST_CHECK_MESSAGE(b.BridgeStateRoot() == before && b.Balance(cid) == bal,
                        "ramp height " << h << ": an inert ramp release must not touch registry/nullifier");
  }
}

BOOST_AUTO_TEST_CASE(a_release_from_an_unregistered_chain_is_refused) {
  BridgeState b;
  const specie::tx::Word before = b.BridgeStateRoot();
  specie::tx::BlockBody bb;
  AddRel(bb, W(0xEE), 100'000, 0x44);
  BOOST_CHECK(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::NotRegistered);
  BOOST_CHECK(b.BridgeStateRoot() == before);
}

BOOST_AUTO_TEST_CASE(removed_failed_connect_snapshots_do_not_evict_a_genuine_one) {
  BridgeState bs;
  const Word genuine = W(0x01);
  bs.SnapshotFor(genuine);
  BOOST_REQUIRE(bs.HasSnapshot(genuine));

  const size_t flood = BridgeState::kSnapshotDepth + 6;
  for (size_t i = 0; i < flood; ++i) {
    const Word failed = W(static_cast<uint8_t>(0x50 + i));
    bs.SnapshotFor(failed);
    bs.RemoveSnapshot(failed);
  }

  BOOST_CHECK_MESSAGE(
      bs.HasSnapshot(genuine),
      "failed-connect snapshots removed on failure must NOT evict the genuine snapshot from the "
      "kSnapshotDepth FIFO — else the next disconnect pays a full genesis-replay rebuild under cs_main");
}

BOOST_AUTO_TEST_CASE(a_reorg_rewinds_a_release_restoring_the_reserve_and_the_nullifier) {
  BridgeState b;
  const uint64_t start = 500'000, gross = 100'000;
  const specie::tx::Word cid = FundedChain(b, 0x8A, start);
  const specie::tx::Word root_before = b.BridgeStateRoot();

  const specie::tx::Word hash_rel = W(0xC7);
  BOOST_REQUIRE(b.SnapshotFor(hash_rel));
  {
    specie::tx::BlockBody bb;
    AddRel(bb, cid, gross, 0x44);
    BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  }
  BOOST_REQUIRE_EQUAL(b.Balance(cid), start - gross);
  BOOST_REQUIRE(b.BridgeStateRoot() != root_before);

  BOOST_REQUIRE(b.IsNullifierSpent(cid, W(0x44)));

  BOOST_REQUIRE_MESSAGE(b.RestoreTo(hash_rel), "the release block's pre-state must be retained");
  BOOST_CHECK_MESSAGE(!b.IsNullifierSpent(cid, W(0x44)), "the nullifier lookup index is rewound with the tree");
  BOOST_CHECK_MESSAGE(b.Balance(cid) == start, "the reserve is restored to the penny (gross debit undone)");
  BOOST_CHECK_MESSAGE(
      b.BridgeStateRoot() == root_before,
      "and to the EXACT pre-release root — the nullifier splice was unwound, not merely logically cleared");

  {
    specie::tx::BlockBody bb;
    AddRel(bb, cid, gross, 0x44);
    BOOST_CHECK_MESSAGE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok,
                        "the rewound nullifier must be re-releasable — else a reorg permanently burns a valid release");
  }
  BOOST_CHECK_EQUAL(b.Balance(cid), start - gross);
  BOOST_CHECK(b.IsNullifierSpent(cid, W(0x44)));
}

BOOST_AUTO_TEST_CASE(distinct_releases_debit_the_reserve_cumulatively) {
  BridgeState b;
  const uint64_t start = 1'000'000;
  const specie::tx::Word cid = FundedChain(b, 0x8B, start);

  const uint64_t grosses[3] = {100'000, 150'000, 50'000};
  const uint8_t nfs[3] = {0x51, 0x52, 0x53};
  uint64_t debited = 0;
  for (int i = 0; i < 3; ++i) {
    specie::tx::BlockBody bb;
    AddRel(bb, cid, grosses[i], nfs[i]);
    BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
    debited += grosses[i];
    BOOST_CHECK_MESSAGE(b.Balance(cid) == start - debited,
                        "release " << i << ": the reserve must fall by the running Σ(gross)");
  }
  specie::tx::BlockBody bb;
  AddRel(bb, cid, grosses[0], nfs[0]);
  BOOST_CHECK(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::ReplayedNullifier);
}

namespace {
// K releases of `gross` each on one chain, nf tags 0xA0.., covered by one witness per entry of b_cnts.
// The witnesses carry a non-empty proof and vk and canonical params, so a verifier is actually consulted.
specie::tx::BlockBody KReleases(const specie::tx::Word& cid,
                                uint32_t n,
                                uint64_t gross,
                                const std::vector<uint32_t>& b_cnts) {
  specie::tx::BlockBody bb;
  for (uint32_t i = 0; i < n; ++i) {
    auto r = Rel(cid, gross + i, static_cast<uint8_t>(0xA0 + i));
    r.index = 0x4000 + i;
    bb.releases.push_back(r);
  }
  for (uint32_t c : b_cnts) {
    specie::tx::ReleaseWitness w;
    w.b_cnt = c;
    w.proof = std::vector<uint8_t>(16, 0xAB);
    w.vk = std::vector<uint8_t>(8, 0xCD);
    for (size_t k = 0; k < specie::tx::pw::COUNT; ++k)
      w.params[k] = W(static_cast<uint8_t>(0x60 + k));
    bb.witnesses.push_back(std::move(w));
  }
  return bb;
}

uint64_t SumGross(const specie::tx::BlockBody& bb) {
  uint64_t s = 0;
  for (const auto& r : bb.releases)
    s += r.gross;
  return s;
}

// Records every batch it is asked to verify; answers `fail_rc` on call number `fail_at` (0-based).
struct RecordingVerifier final : specie::consensus::fold::ReleaseVerifier {
  std::vector<std::vector<uint8_t>> calls;
  std::vector<uint64_t> heights;
  std::vector<std::vector<uint8_t>> proofs, vks, params, vk_commits, burn_contracts, anchors;
  size_t fail_at{SIZE_MAX};
  int32_t fail_rc{1};
  int32_t VerifyBatch(uint32_t,
                      uint64_t height,
                      std::span<const uint8_t> releases_bytes,
                      std::span<const uint8_t> proof,
                      std::span<const uint8_t> vk,
                      std::span<const uint8_t> prm,
                      std::span<const uint8_t> vk_commit,
                      std::span<const uint8_t> burn_contract,
                      std::span<const uint8_t> anchor) override {
    calls.emplace_back(releases_bytes.begin(), releases_bytes.end());
    heights.push_back(height);
    proofs.emplace_back(proof.begin(), proof.end());
    vks.emplace_back(vk.begin(), vk.end());
    params.emplace_back(prm.begin(), prm.end());
    vk_commits.emplace_back(vk_commit.begin(), vk_commit.end());
    burn_contracts.emplace_back(burn_contract.begin(), burn_contract.end());
    anchors.emplace_back(anchor.begin(), anchor.end());
    return calls.size() - 1 == fail_at ? fail_rc : 0;
  }
};

std::vector<uint8_t> Bytes(const specie::tx::Word& w) {
  return std::vector<uint8_t>(w.begin(), w.end());
}

// Registers a chain through ApplyBlock with distinct verifier commitment, burn contract and anchor.
specie::tx::Word RegisterWithWords(BridgeState& b,
                                   const specie::tx::Word& vk_commit,
                                   const specie::tx::Word& burn_contract,
                                   const specie::tx::Word& anchor,
                                   uint64_t balance) {
  specie::tx::SpecieTransaction reg;
  reg.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
  reg.reg_params.anchor_genesis = anchor;
  reg.reg_params.burn_contract = burn_contract;
  reg.reg_params.release_vk_commit = vk_commit;
  reg.reg_params.envelope_version = 1;
  const specie::tx::Word cid = specie::tx::RegParamsChainId(reg.reg_params);
  specie::tx::BlockBody bb;
  bb.txs.push_back(reg);
  bb.txs.push_back(LockTx(cid, balance));
  BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  return cid;
}
}

BOOST_AUTO_TEST_CASE(k_releases_in_m_batches_apply_and_spend_every_nullifier) {
  const uint32_t K = static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS);
  BOOST_REQUIRE_EQUAL(K, 32u);
  for (const std::vector<uint32_t>& split : {std::vector<uint32_t>{32}, {8, 8, 8, 8}, {29, 1, 1, 1}}) {
    BridgeState b;
    const auto probe = KReleases(W(0), K, 100'000, split);
    const uint64_t need = SumGross(probe);
    const specie::tx::Word cid = FundedChain(b, 0x8C, need);
    const auto bb = KReleases(cid, K, 100'000, split);
    BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
    BOOST_CHECK_MESSAGE(b.Balance(cid) == 0,
                        split.size() << " batches: the reserve must fall by the gross of all K releases");
    for (const auto& r : bb.releases)
      BOOST_CHECK(b.IsNullifierSpent(cid, r.nf));
  }
}

BOOST_AUTO_TEST_CASE(connect_refuses_bad_batch_shapes_and_changes_nothing) {
  // The parser already refuses these shapes; ApplyBlock re-checks them because a body can reach it
  // without passing the wire codec. Each refusal leaves the root alone; each control applies.
  using E = BridgeState::ApplyError;
  struct Case {
    const char* what;
    std::vector<uint32_t> split;
    E want;
  };
  const Case cases[] = {
      {"five batches (M+1)", {8, 8, 8, 4, 4}, E::BadReleaseProof},
      {"coverage 31 of 32", {8, 8, 8, 7}, E::BadReleaseProof},
      {"coverage 33 of 32", {8, 8, 8, 9}, E::BadReleaseProof},
      {"an empty batch", {0, 16, 8, 8}, E::BadReleaseProof},
      {"b_cnt above K", {33}, E::BadReleaseProof},
      {"no witness", {}, E::BadReleaseProof},
      {"control: four batches", {8, 8, 8, 8}, E::Ok},
      {"control: uneven split", {1, 15, 8, 8}, E::Ok},
  };
  for (const auto& c : cases) {
    BridgeState b;
    const specie::tx::Word cid = FundedChain(b, 0x8D, SumGross(KReleases(W(0), 32, 100'000, {32})));
    const auto root = b.BridgeStateRoot();
    const auto got = b.ApplyBlock(KReleases(cid, 32, 100'000, c.split), ExactFee, kPostRamp);
    BOOST_CHECK_MESSAGE(got == c.want, c.what << ": got " << static_cast<int>(got));
    if (c.want != E::Ok)
      BOOST_CHECK_MESSAGE(b.BridgeStateRoot() == root, c.what << ": a refused block must not move the root");
  }
  {
    // One batch of K+1 with coverage equal to the release count: only the per-batch cap refuses it.
    BridgeState b;
    const uint32_t over = static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS) + 1;
    const specie::tx::Word cid = FundedChain(b, 0x8D, SumGross(KReleases(W(0), over, 100'000, {over})));
    const auto root = b.BridgeStateRoot();
    const auto got = b.ApplyBlock(KReleases(cid, over, 100'000, {over}), ExactFee, kPostRamp);
    BOOST_CHECK_MESSAGE(got == E::BadReleaseProof, "b_cnt K+1 with full coverage: got " << static_cast<int>(got));
    BOOST_CHECK(b.BridgeStateRoot() == root);
  }
}

BOOST_AUTO_TEST_CASE(a_batch_mixing_two_chains_is_refused) {
  BridgeState b;
  const specie::tx::Word a = FundedChain(b, 0x8E, 10'000'000);
  const specie::tx::Word c = FundedChain(b, 0x8F, 10'000'000);
  auto bb = KReleases(a, 32, 100'000, {16, 16});
  for (size_t i = 16; i < 32; ++i)
    bb.releases[i].chain_id = c;
  auto mixed = bb;
  mixed.witnesses[0].b_cnt = 17;
  mixed.witnesses[1].b_cnt = 15;
  const auto root = b.BridgeStateRoot();
  BOOST_CHECK(b.ApplyBlock(mixed, ExactFee, kPostRamp) == BridgeState::ApplyError::BadReleaseProof);
  BOOST_CHECK(b.BridgeStateRoot() == root);
  BOOST_CHECK_MESSAGE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok,
                      "one batch per chain over the same releases applies (control)");
}

BOOST_AUTO_TEST_CASE(the_verifier_sees_each_batch_once_with_its_own_slice) {
  BridgeState b;
  const specie::tx::Word cid = FundedChain(b, 0x90, 10'000'000);
  const std::vector<uint32_t> split{1, 15, 8, 8};
  const auto bb = KReleases(cid, 32, 100'000, split);
  RecordingVerifier v;
  BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp, &v, true) == BridgeState::ApplyError::Ok);
  BOOST_REQUIRE_EQUAL(v.calls.size(), split.size());
  size_t cursor = 0;
  for (size_t i = 0; i < split.size(); ++i) {
    const std::span<const specie::tx::BlockRelease> slice(bb.releases.data() + cursor, split[i]);
    BOOST_CHECK_MESSAGE(v.calls[i] == specie::tx::EncodePlacedAbiReleases(slice),
                        "batch " << i << " must be verified over releases [" << cursor << ", " << cursor + split[i]
                                 << ")");
    cursor += split[i];
  }
  for (size_t i = 0; i < split.size(); ++i) {
    BOOST_CHECK_EQUAL(v.heights[i], kPostRamp);
    BOOST_CHECK(v.proofs[i] == bb.witnesses[i].proof);
    BOOST_CHECK(v.vks[i] == bb.witnesses[i].vk);
    std::vector<uint8_t> want_params;
    for (const auto& w : bb.witnesses[i].params)
      want_params.insert(want_params.end(), w.begin(), w.end());
    BOOST_CHECK_MESSAGE(v.params[i] == want_params, "batch " << i << " params are passed in witness order");
  }
}

BOOST_AUTO_TEST_CASE(the_verifier_is_handed_the_registered_commitments_and_anchor) {
  BridgeState b;
  const specie::tx::Word vk = W(0x33), burn = W(0x34), anchor = W(0x35);
  const specie::tx::Word cid = RegisterWithWords(b, vk, burn, anchor, 10'000'000);
  const specie::tx::Word vk2 = W(0x43), burn2 = W(0x44), anchor2 = W(0x45);
  const specie::tx::Word cid2 = RegisterWithWords(b, vk2, burn2, anchor2, 10'000'000);
  auto bb = KReleases(cid, 32, 100'000, {16, 16});
  for (size_t i = 16; i < 32; ++i)
    bb.releases[i].chain_id = cid2;
  RecordingVerifier v;
  BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp, &v, true) == BridgeState::ApplyError::Ok);
  BOOST_REQUIRE_EQUAL(v.calls.size(), 2u);
  BOOST_CHECK(v.vk_commits[0] == Bytes(vk));
  BOOST_CHECK(v.burn_contracts[0] == Bytes(burn));
  BOOST_CHECK(v.anchors[0] == Bytes(anchor));
  BOOST_CHECK_MESSAGE(v.vk_commits[1] == Bytes(vk2) && v.burn_contracts[1] == Bytes(burn2) &&
                          v.anchors[1] == Bytes(anchor2),
                      "the second batch is checked against its own chain's registration, not the first one's");
}

BOOST_AUTO_TEST_CASE(verifier_outcomes_and_missing_inputs_map_to_their_own_errors) {
  using E = BridgeState::ApplyError;
  namespace fold = specie::consensus::fold;
  struct Case {
    const char* what;
    int32_t rc;
    bool require;
    E want;
  };
  const Case cases[] = {
      {"unavailable, not required", fold::RELEASE_VERIFIER_UNAVAILABLE, false, E::Ok},
      {"unavailable, required", fold::RELEASE_VERIFIER_UNAVAILABLE, true, E::VerifierUnavailable},
      {"other negative, not required", -7, false, E::VerifierUnavailable},
      {"positive rc", 3, false, E::BadReleaseProof},
      {"accepted", 0, true, E::Ok},
  };
  for (const auto& c : cases) {
    BridgeState b;
    const specie::tx::Word cid = RegisterWithWords(b, W(0x33), W(0x34), W(0x35), 10'000'000);
    const auto root = b.BridgeStateRoot();
    const auto bb = KReleases(cid, 8, 100'000, {8});
    RecordingVerifier v;
    v.fail_at = 0;
    v.fail_rc = c.rc;
    const E got = b.ApplyBlock(bb, ExactFee, kPostRamp, &v, c.require);
    BOOST_CHECK_MESSAGE(got == c.want, c.what << ": got " << static_cast<int>(got));
    BOOST_CHECK_EQUAL(v.calls.size(), 1u);
    for (const auto& r : bb.releases)
      BOOST_CHECK_MESSAGE(b.IsNullifierSpent(cid, r.nf) == (c.want == E::Ok), c.what << ": nullifier state");
    if (c.want != E::Ok)
      BOOST_CHECK_MESSAGE(b.BridgeStateRoot() == root, c.what << ": a refused block must not move the root");
  }
  {
    BridgeState b;
    const specie::tx::Word cid = RegisterWithWords(b, W(0x33), W(0x34), W(0x35), 10'000'000);
    BOOST_CHECK(b.ApplyBlock(KReleases(cid, 8, 100'000, {8}), ExactFee, kPostRamp, nullptr, true) ==
                E::VerifierUnavailable);
  }
  {
    // A chain in the registry without recorded verifier words cannot be verified.
    BridgeState b;
    const specie::tx::Word cid = W(0x66);
    BOOST_REQUIRE(b.RegisterChain(cid, W(0x67)));
    BOOST_REQUIRE(b.CreditReserve(cid, 10'000'000));
    RecordingVerifier v;
    BOOST_CHECK(b.ApplyBlock(KReleases(cid, 8, 100'000, {8}), ExactFee, kPostRamp, &v, true) == E::LocalStateMissing);
    BOOST_CHECK(v.calls.empty());
    BOOST_CHECK_MESSAGE(b.ApplyBlock(KReleases(cid, 8, 100'000, {8}), ExactFee, kPostRamp) == E::Ok,
                        "without a verifier the registration words are not needed (control)");
  }
  {
    // Malformed witnesses are refused before the verifier is called.
    specie::tx::Word non_canonical{};
    non_canonical.fill(0xFF);
    BOOST_REQUIRE(!specie::tx::IsCanonicalWord(non_canonical));
    const std::vector<std::pair<const char*, std::function<void(specie::tx::BlockBody&)>>> breaks = {
        {"empty proof", [](specie::tx::BlockBody& bb) { bb.witnesses[0].proof.clear(); }},
        {"empty vk", [](specie::tx::BlockBody& bb) { bb.witnesses[0].vk.clear(); }},
        {"non-canonical param", [&](specie::tx::BlockBody& bb) { bb.witnesses[0].params.back() = non_canonical; }},
        {"non-canonical dest", [&](specie::tx::BlockBody& bb) { bb.releases.back().dest = non_canonical; }},
        {"non-canonical nf", [&](specie::tx::BlockBody& bb) { bb.releases.back().nf = non_canonical; }},
    };
    for (const auto& [what, brk] : breaks) {
      BridgeState b;
      const specie::tx::Word cid = RegisterWithWords(b, W(0x33), W(0x34), W(0x35), 10'000'000);
      const auto root = b.BridgeStateRoot();
      auto bb = KReleases(cid, 8, 100'000, {8});
      brk(bb);
      RecordingVerifier v;
      BOOST_CHECK_MESSAGE(b.ApplyBlock(bb, ExactFee, kPostRamp, &v, true) == E::BadReleaseProof, what);
      BOOST_CHECK_MESSAGE(v.calls.empty(), what << ": the verifier is not consulted");
      BOOST_CHECK(b.BridgeStateRoot() == root);
    }
  }
}

// A reorg over a block with a lock and K releases in M batches across two chains restores every
// piece of bridge state: both roots, both reserves, every nullifier, the nullifier leaf count and the
// registration words. Re-connecting the block reproduces the same post-state.
BOOST_AUTO_TEST_CASE(a_reorg_unwinds_a_k_release_m_batch_block_field_by_field) {
  BridgeState b;
  const specie::tx::Word ca = RegisterWithWords(b, W(0x33), W(0x34), W(0x35), 1'000'000);
  const specie::tx::Word cb = RegisterWithWords(b, W(0x43), W(0x44), W(0x45), 2'000'000);
  const auto reg_root = b.RegistryRoot();
  const auto nul_root = b.NullifierRoot();
  const auto root = b.BridgeStateRoot();
  const auto leaves = b.Nullifier().leaves.size();
  const auto words_a = b.RegWordsFor(ca), words_b = b.RegWordsFor(cb);
  BOOST_REQUIRE(words_a && words_b);

  auto bb = KReleases(ca, static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS), 100'000, {10, 6, 8, 8});
  for (size_t i = 10; i < 16; ++i)
    bb.releases[i].chain_id = cb;
  for (size_t i = 24; i < 32; ++i)
    bb.releases[i].chain_id = cb;
  BOOST_REQUIRE_EQUAL(bb.witnesses.size(), static_cast<size_t>(specie::consensus::MAX_RELEASE_BATCHES));
  bb.txs.push_back(LockTx(ca, 3'000'000));
  uint64_t gross_a = 0, gross_b = 0;
  for (const auto& r : bb.releases)
    (r.chain_id == ca ? gross_a : gross_b) += r.gross;

  const specie::tx::Word h = W(0xE7);
  BOOST_REQUIRE(b.SnapshotFor(h));
  BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  const auto post = b.BridgeStateRoot();
  BOOST_CHECK_EQUAL(b.Balance(ca), 1'000'000u + 3'000'000u - gross_a);
  BOOST_CHECK_EQUAL(b.Balance(cb), 2'000'000u - gross_b);
  BOOST_CHECK_EQUAL(b.Nullifier().leaves.size(), leaves + 32);
  for (const auto& r : bb.releases)
    BOOST_CHECK(b.IsNullifierSpent(r.chain_id, r.nf));

  BOOST_REQUIRE(b.RestoreTo(h));
  BOOST_CHECK(b.RegistryRoot() == reg_root);
  BOOST_CHECK(b.NullifierRoot() == nul_root);
  BOOST_CHECK(b.BridgeStateRoot() == root);
  BOOST_CHECK_EQUAL(b.Balance(ca), 1'000'000u);
  BOOST_CHECK_EQUAL(b.Balance(cb), 2'000'000u);
  BOOST_CHECK_EQUAL(b.Nullifier().leaves.size(), leaves);
  for (size_t i = 0; i < bb.releases.size(); ++i)
    BOOST_CHECK_MESSAGE(!b.IsNullifierSpent(bb.releases[i].chain_id, bb.releases[i].nf),
                        "release " << i << ": its nullifier is unspent after the unwind");
  BOOST_CHECK(b.RegWordsFor(ca) == words_a);
  BOOST_CHECK(b.RegWordsFor(cb) == words_b);

  BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  BOOST_CHECK_MESSAGE(b.BridgeStateRoot() == post, "re-connecting the block reproduces the same root");
}

// One block registers a chain, locks into it and releases from it. Ops run in order, so the release
// sees the registration and the lock. A reorg over the block removes all three.
BOOST_AUTO_TEST_CASE(register_lock_and_release_in_one_block_apply_in_order_and_unwind_together) {
  BridgeState b;
  const auto root0 = b.BridgeStateRoot();
  const auto reg = RegisterTx(0x95);
  const specie::tx::Word cid = specie::tx::RegParamsChainId(reg.reg_params);
  specie::tx::BlockBody bb;
  bb.txs.push_back(reg);
  bb.txs.push_back(LockTx(cid, 300'000));
  AddRel(bb, cid, 100'000, 0x96);

  const specie::tx::Word h = W(0xE8);
  BOOST_REQUIRE(b.SnapshotFor(h));
  BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  BOOST_CHECK(b.IsRegistered(cid));
  BOOST_CHECK(b.RegWordsFor(cid).has_value());
  BOOST_CHECK_EQUAL(b.Balance(cid), 200'000u);
  BOOST_CHECK(b.IsNullifierSpent(cid, W(0x96)));

  BOOST_REQUIRE(b.RestoreTo(h));
  BOOST_CHECK(b.BridgeStateRoot() == root0);
  BOOST_CHECK(!b.IsRegistered(cid));
  BOOST_CHECK(!b.RegWordsFor(cid).has_value());
  BOOST_CHECK_EQUAL(b.Balance(cid), 0u);
  BOOST_CHECK(!b.IsNullifierSpent(cid, W(0x96)));

  specie::tx::BlockBody release_first;
  AddRel(release_first, cid, 100'000, 0x96);
  BOOST_CHECK_MESSAGE(b.ApplyBlock(release_first, ExactFee, kPostRamp) == BridgeState::ApplyError::NotRegistered,
                      "without the registration the same release is refused");
}

// A release applied and then reverted to a checkpoint leaves its nullifier unspent.
BOOST_AUTO_TEST_CASE(revert_to_a_checkpoint_unspends_a_release_nullifier) {
  BridgeState b;
  const specie::tx::Word cid = FundedChain(b, 0x97, 500'000);
  const auto root = b.BridgeStateRoot();
  const auto mark = b.Checkpoint();
  specie::tx::BlockBody bb;
  AddRel(bb, cid, 100'000, 0x98);
  BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  BOOST_REQUIRE(b.IsNullifierSpent(cid, W(0x98)));

  b.RevertTo(mark);
  BOOST_CHECK(b.BridgeStateRoot() == root);
  BOOST_CHECK_EQUAL(b.Balance(cid), 500'000u);
  BOOST_CHECK_MESSAGE(!b.IsNullifierSpent(cid, W(0x98)), "the nullifier lookup index follows the revert");
  BOOST_CHECK(b.RegWordsFor(cid).has_value());
}

// Spent nullifiers, registration words and anchors survive Persist and reopen, and a replay of a
// release spent before the restart is still refused.
BOOST_AUTO_TEST_CASE(spent_nullifiers_and_registration_words_survive_reopen) {
  const sfs::path dir = FreshDir("specie-bridge-state-nullifier-reopen");
  specie::tx::Word cid{};
  BridgeState::RegWords words{};
  Word root{};
  {
    BridgeState b(dir);
    cid = RegisterWithWords(b, W(0x33), W(0x34), W(0x35), 500'000);
    specie::tx::BlockBody bb;
    AddRel(bb, cid, 100'000, 0x99);
    BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
    words = *b.RegWordsFor(cid);
    root = b.BridgeStateRoot();
    BOOST_REQUIRE(b.Persist(12, kBlockHash));
  }
  BridgeState reopened(dir);
  BOOST_REQUIRE(reopened.BindingOnDisk().present);
  BOOST_CHECK(reopened.BridgeStateRoot() == root);
  BOOST_CHECK_EQUAL(reopened.Balance(cid), 400'000u);
  BOOST_CHECK(reopened.IsNullifierSpent(cid, W(0x99)));
  BOOST_CHECK(!reopened.IsNullifierSpent(cid, W(0x9A)));
  BOOST_REQUIRE(reopened.RegWordsFor(cid).has_value());
  BOOST_CHECK(*reopened.RegWordsFor(cid) == words);
  BOOST_CHECK(words.vk_commit == W(0x33) && words.burn_contract == W(0x34));
  BOOST_REQUIRE(reopened.AnchorFor(cid).has_value());
  BOOST_CHECK(*reopened.AnchorFor(cid) == W(0x35));

  specie::tx::BlockBody replay;
  AddRel(replay, cid, 100'000, 0x99);
  BOOST_CHECK(reopened.ApplyBlock(replay, ExactFee, kPostRamp) == BridgeState::ApplyError::ReplayedNullifier);
  BOOST_CHECK_EQUAL(reopened.Balance(cid), 400'000u);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_rejected_later_batch_rewinds_the_earlier_ones) {
  for (size_t bad = 0; bad < 4; ++bad) {
    BridgeState b;
    const specie::tx::Word cid = FundedChain(b, 0x91, 10'000'000);
    const auto bal = b.Balance(cid);
    const auto root = b.BridgeStateRoot();
    const auto bb = KReleases(cid, 32, 100'000, {8, 8, 8, 8});
    RecordingVerifier v;
    v.fail_at = bad;
    BOOST_CHECK(b.ApplyBlock(bb, ExactFee, kPostRamp, &v, true) == BridgeState::ApplyError::BadReleaseProof);
    BOOST_CHECK_EQUAL(v.calls.size(), bad + 1);
    BOOST_CHECK_MESSAGE(b.BridgeStateRoot() == root && b.Balance(cid) == bal,
                        "a proof refused at batch " << bad << " must leave the whole block unapplied");
    for (const auto& r : bb.releases)
      BOOST_CHECK(!b.IsNullifierSpent(cid, r.nf));
    BOOST_CHECK_MESSAGE(b.ApplyBlock(bb, ExactFee, kPostRamp, nullptr, false) == BridgeState::ApplyError::Ok,
                        "the same block applies once the proof is accepted");
  }
}

BOOST_AUTO_TEST_CASE(the_32nd_release_underflowing_rewinds_all_32) {
  BridgeState b;
  const auto bb0 = KReleases(W(0), 32, 100'000, {8, 8, 8, 8});
  const specie::tx::Word cid = FundedChain(b, 0x92, SumGross(bb0) - 1);
  const auto root = b.BridgeStateRoot();
  const auto bb = KReleases(cid, 32, 100'000, {8, 8, 8, 8});
  BOOST_CHECK(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::ReserveUnderflow);
  BOOST_CHECK(b.BridgeStateRoot() == root);
  for (const auto& r : bb.releases)
    BOOST_CHECK(!b.IsNullifierSpent(cid, r.nf));
}

BOOST_AUTO_TEST_CASE(zero_chain_id_lock_and_release_are_rejected_as_not_registered) {
  BridgeState b;
  const Word zero_cid{};
  const auto root0 = b.BridgeStateRoot();
  BOOST_CHECK(!b.IsRegistered(zero_cid));

  // A v2 lock targeting the sentinel zero chain_id must be rejected as NotRegistered.
  {
    specie::tx::BlockBody bb;
    bb.coinbase.push_back({50'000'000, W(0x10)});
    specie::tx::SpecieTransaction lock;
    lock.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    lock.chain_id = zero_cid;
    lock.a_lock = specie::consensus::MIN_LOCK_AMOUNT_UNITS;
    bb.txs.push_back(std::move(lock));
    BOOST_CHECK(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::NotRegistered);
    BOOST_CHECK(b.BridgeStateRoot() == root0);
  }

  // A post-ramp release targeting zero chain_id must return NotRegistered, never LocalStateMissing.
  {
    const auto bb = KReleases(zero_cid, 1, 100'000, {1});
    RecordingVerifier v;
    BOOST_CHECK(b.ApplyBlock(bb, ExactFee, kPostRamp, &v, true) == BridgeState::ApplyError::NotRegistered);
    BOOST_CHECK(v.calls.empty());
    BOOST_CHECK(b.ApplyBlock(bb, ExactFee, kPostRamp, nullptr, false) == BridgeState::ApplyError::NotRegistered);
    BOOST_CHECK(b.BridgeStateRoot() == root0);
  }
}

BOOST_AUTO_TEST_CASE(decode_rejects_corrupt_append_counters_and_slot_gaps) {
  auto put_u64 = [](std::vector<uint8_t>& buf, size_t off, uint64_t v) {
    for (size_t i = 0; i < 8; ++i)
      buf[off + i] = static_cast<uint8_t>((v >> (8 * i)) & 0xffu);
  };

  BridgeState src;
  const Word cid = FundedChain(src, 0x95, 500'000);
  {
    specie::tx::BlockBody bb;
    AddRel(bb, cid, 100'000, 0x61);
    BOOST_REQUIRE(src.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  }
  const std::vector<uint8_t> good = src.EncodeSnapshotBlob();

  // Blob layout: magic(4) + ver(4) + reg.H(8) + reg.n(8) + 2*reg_entry(172) + nul.H(8) + nul.n(8)
  // + 2*nul_leaf(112) + ...
  constexpr size_t kRegH = 8;
  constexpr size_t kRegEntry0 = 24;
  constexpr size_t kRegEntrySize = 8 + 48 + 48 + 4 + 8 + 8 + 48;
  constexpr size_t kRegEntry1 = kRegEntry0 + kRegEntrySize;
  constexpr size_t kNulH = kRegEntry0 + 2 * kRegEntrySize;
  constexpr size_t kNulLeaf0 = kNulH + 16;
  constexpr size_t kNulLeafSize = 8 + 48 + 8 + 48;
  constexpr size_t kNulLeaf1 = kNulLeaf0 + kNulLeafSize;
  BOOST_REQUIRE(good.size() > kNulLeaf1 + kNulLeafSize);

  {
    BridgeState dst;
    BOOST_REQUIRE(dst.LoadSnapshotBlob(good));
    BOOST_CHECK(dst.BridgeStateRoot() == src.BridgeStateRoot());
    BOOST_CHECK_EQUAL(dst.Balance(cid), 400'000ULL);
    BOOST_CHECK(dst.IsNullifierSpent(cid, W(0x61)));
  }

  for (uint64_t bad_h : {0ULL, 1ULL, 3ULL, (1ULL << 30) + 1ULL}) {
    auto blob = good;
    put_u64(blob, kRegH, bad_h);
    BridgeState dst;
    BOOST_CHECK_MESSAGE(!dst.LoadSnapshotBlob(blob), "corrupt reg.H=" << bad_h << " must fail Decode");
  }
  for (uint64_t bad_h : {0ULL, 1ULL, 3ULL, (1ULL << 30) + 1ULL}) {
    auto blob = good;
    put_u64(blob, kNulH, bad_h);
    BridgeState dst;
    BOOST_CHECK_MESSAGE(!dst.LoadSnapshotBlob(blob), "corrupt nul.H=" << bad_h << " must fail Decode");
  }
  {
    auto blob = good;
    put_u64(blob, kRegEntry1, 2ULL);
    BridgeState dst;
    BOOST_CHECK_MESSAGE(!dst.LoadSnapshotBlob(blob), "out-of-range registry slot index must fail Decode");
  }
  {
    auto blob = good;
    blob[kRegEntry0 + 8] ^= 0x01;
    BridgeState dst;
    BOOST_CHECK_MESSAGE(!dst.LoadSnapshotBlob(blob), "non-zero registry sentinel key must fail Decode");
  }
  {
    auto blob = good;
    put_u64(blob, kNulLeaf1, 2ULL);
    BridgeState dst;
    BOOST_CHECK_MESSAGE(!dst.LoadSnapshotBlob(blob), "out-of-range nullifier slot index must fail Decode");
  }
  {
    auto blob = good;
    blob[kNulLeaf0 + 8] ^= 0x01;
    BridgeState dst;
    BOOST_CHECK_MESSAGE(!dst.LoadSnapshotBlob(blob), "non-zero nullifier sentinel key must fail Decode");
  }

  // Corrupting reg.H on disk in bridge.dat must cause LoadBound to fail so startup rebuilds.
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-decode-corrupt-h";
  sfs::remove_all(dir);
  {
    BridgeState disk(dir);
    BOOST_REQUIRE(disk.LoadSnapshotBlob(good));
    std::array<uint8_t, 32> bh{};
    bh.fill(0x5A);
    BOOST_REQUIRE(disk.Persist(7, bh));
  }
  const sfs::path f = dir / "bridge.dat";
  std::vector<uint8_t> raw;
  {
    std::ifstream in(f, std::ios::binary);
    raw.assign(std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>());
  }
  // File header: magic(4) + ver(4) + height(8) + hash(32) + root(48) = 96 bytes before blob.
  constexpr size_t kFileHdr = 96;
  BOOST_REQUIRE(raw.size() > kFileHdr + kRegH + 8);
  put_u64(raw, kFileHdr + kRegH, 1ULL);
  {
    std::ofstream out(f, std::ios::binary | std::ios::trunc);
    out.write(reinterpret_cast<const char*>(raw.data()), static_cast<std::streamsize>(raw.size()));
  }
  {
    BridgeState reloaded(dir);
    BridgeState::Binding b{};
    BOOST_CHECK_MESSAGE(!reloaded.LoadBound(b), "corrupt reg.H in bridge.dat must fail LoadBound");
    BOOST_CHECK(!b.present);
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(has_complete_reg_words_detects_missing_registration_params) {
  BridgeState bs;
  BOOST_CHECK_MESSAGE(bs.HasCompleteRegWords(), "genesis sentinel-only registry has complete reg_words");

  BridgeState::RegParams p{};
  p.burn_contract = W(0x21);
  p.anchor_genesis = W(0x22);
  p.recovery_rule = W(0x23);
  p.release_vk_commit = W(0x24);
  p.envelope_version = 1;
  p.staleness_window = 100;
  (void)bs.SeedRegParamsForTest(p);
  BOOST_CHECK_MESSAGE(bs.HasCompleteRegWords(), "registered chain with reg_words is complete");

  BOOST_REQUIRE(bs.RegisterChain(W(0x99), W(0x11)));
  BOOST_CHECK_MESSAGE(!bs.HasCompleteRegWords(),
                      "registered chain lacking reg_words must fail completeness so startup rebuilds");
}

BOOST_AUTO_TEST_CASE(decode_rejects_noncanonical_word_in_bridge_dat) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-decode-noncanon-limb";
  sfs::remove_all(dir);
  {
    BridgeState disk(dir);
    (void)FundedChain(disk, 0x97, 500'000);
    std::array<uint8_t, 32> bh{};
    bh.fill(0x5B);
    BOOST_REQUIRE(disk.Persist(9, bh));
  }
  const sfs::path f = dir / "bridge.dat";
  std::vector<uint8_t> raw;
  {
    std::ifstream in(f, std::ios::binary);
    raw.assign(std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>());
  }
  // File header (96 B) + blob header (magic 4 + ver 4 + reg.H 8 + reg.n 8 = 24 B) +
  // sentinel entry 0 (172 B) + entry 1 idx (8 B) + entry 1 chain_id (48 B) -> entry 1 anchor_state limb 0.
  constexpr size_t kFileHdr = 96;
  constexpr size_t kRegEntry0 = 24;
  constexpr size_t kRegEntrySize = 8 + 48 + 48 + 4 + 8 + 8 + 48;
  constexpr size_t kAnchorLimb0 = kFileHdr + kRegEntry0 + kRegEntrySize + 8 + 48;
  BOOST_REQUIRE(raw.size() > kAnchorLimb0 + 4);
  constexpr uint32_t kP = specie_core::KB::P;
  for (size_t i = 0; i < 4; ++i)
    raw[kAnchorLimb0 + i] = static_cast<uint8_t>((kP >> (8 * i)) & 0xffu);
  {
    std::ofstream out(f, std::ios::binary | std::ios::trunc);
    out.write(reinterpret_cast<const char*>(raw.data()), static_cast<std::streamsize>(raw.size()));
  }
  {
    BridgeState reloaded(dir);
    BridgeState::Binding b{};
    BOOST_CHECK_MESSAGE(!reloaded.LoadBound(b),
                        "non-canonical word limb (== P) in bridge.dat must fail LoadBound so startup rebuilds");
    BOOST_CHECK(!b.present);
  }
  sfs::remove_all(dir);
}

#ifdef SPECIE_TEST_SEAMS
BOOST_AUTO_TEST_CASE(root_and_snapshot_caches_skip_work_on_non_bridge_blocks_and_match_fresh_roots) {
  auto fresh_word = [](const specie_core::W12& w) {
    specie::tx::Word out{};
    specie::ledger::WordToBytes(w.data(), out.data());
    return out;
  };
  auto assert_roots_exact = [&](const BridgeState& s, const char* step) {
    BOOST_CHECK_MESSAGE(s.RegistryRoot() == fresh_word(s.Registry().root()),
                        step << ": cached RegistryRoot must match uncached tree root");
    BOOST_CHECK_MESSAGE(s.NullifierRoot() == fresh_word(s.Nullifier().root()),
                        step << ": cached NullifierRoot must match uncached tree root");
  };

  BridgeState b;
  const specie::tx::Word zero_digest{};
  // First read warms both root caches.
  (void)b.BridgeRoot(zero_digest);
  BOOST_CHECK_EQUAL(b.RegRootComputeCountForTest(), 1u);
  BOOST_CHECK_EQUAL(b.NullRootComputeCountForTest(), 1u);
  assert_roots_exact(b, "genesis");

  // Consecutive non-bridge blocks: zero root recomputes, one shared Encode(),
  // and zero Decode() on rewind.
  specie::tx::BlockBody empty_bb;
  for (uint8_t i = 1; i <= 10; ++i) {
    BOOST_REQUIRE(b.SnapshotFor(W(i)));
    BOOST_REQUIRE(b.ApplyBlock(empty_bb, ExactFee, kPostRamp + i) == BridgeState::ApplyError::Ok);
    (void)b.BridgeRoot(zero_digest);
    (void)b.BridgeStateRoot();
  }
  BOOST_CHECK_EQUAL(b.RegRootComputeCountForTest(), 1u);
  BOOST_CHECK_EQUAL(b.NullRootComputeCountForTest(), 1u);
  BOOST_CHECK_EQUAL(b.EncodeCountForTest(), 1u);
  for (uint8_t i = 10; i >= 2; --i) {
    BOOST_REQUIRE(b.RestoreTo(W(i)));
  }
  BOOST_CHECK_EQUAL(b.DecodeCountForTest(), 0u);
  assert_roots_exact(b, "after non-bridge rewind");

  // Register-only mutation (no lock) invalidates registry root only, not nullifier root.
  const uint64_t reg_before_reg = b.RegRootComputeCountForTest();
  const uint64_t null_before_reg = b.NullRootComputeCountForTest();
  BOOST_REQUIRE(b.RegisterChain(W(0x79), W(0x12)));
  (void)b.BridgeRoot(zero_digest);
  BOOST_CHECK_EQUAL(b.RegRootComputeCountForTest(), reg_before_reg + 1);
  BOOST_CHECK_EQUAL(b.NullRootComputeCountForTest(), null_before_reg);
  assert_roots_exact(b, "after register only");

  // Bridge mutation (register + lock) invalidates registry root only, not nullifier root.
  const specie::tx::Word cid = FundedChain(b, 0x7A, 500'000);
  BOOST_REQUIRE(b.SnapshotFor(W(0x20)));
  const uint64_t enc_after_lock = b.EncodeCountForTest();
  const uint64_t reg_before = b.RegRootComputeCountForTest();
  const uint64_t null_before = b.NullRootComputeCountForTest();
  (void)b.BridgeRoot(zero_digest);
  BOOST_CHECK_EQUAL(b.RegRootComputeCountForTest(), reg_before + 1);
  BOOST_CHECK_EQUAL(b.NullRootComputeCountForTest(), null_before);
  assert_roots_exact(b, "after lock");

  // Release invalidates both roots and produces a new snapshot generation; rewind decodes it once.
  specie::tx::BlockBody rel_bb;
  AddRel(rel_bb, cid, 100'000, 0x31);
  BOOST_REQUIRE(b.ApplyBlock(rel_bb, ExactFee, kPostRamp + 20) == BridgeState::ApplyError::Ok);
  const uint64_t reg_pre_rel = b.RegRootComputeCountForTest();
  const uint64_t null_pre_rel = b.NullRootComputeCountForTest();
  (void)b.BridgeRoot(zero_digest);
  BOOST_CHECK_EQUAL(b.RegRootComputeCountForTest(), reg_pre_rel + 1);
  BOOST_CHECK_EQUAL(b.NullRootComputeCountForTest(), null_pre_rel + 1);
  assert_roots_exact(b, "after release");

  // Snapshot after release re-encodes once; subsequent non-bridge block reuses it.
  BOOST_REQUIRE(b.SnapshotFor(W(0x21)));
  BOOST_CHECK_EQUAL(b.EncodeCountForTest(), enc_after_lock + 1);
  BOOST_REQUIRE(b.SnapshotFor(W(0x22)));
  BOOST_CHECK_EQUAL(b.EncodeCountForTest(), enc_after_lock + 1);

  // Rewind across non-bridge W(0x22) -> 0 decodes; rewind across release W(0x20) -> 1 decode.
  const uint64_t dec_before = b.DecodeCountForTest();
  BOOST_REQUIRE(b.RestoreTo(W(0x22)));
  BOOST_CHECK_EQUAL(b.DecodeCountForTest(), dec_before);
  BOOST_REQUIRE(b.RestoreTo(W(0x20)));
  BOOST_CHECK_EQUAL(b.DecodeCountForTest(), dec_before + 1);
  BOOST_CHECK_EQUAL(b.Balance(cid), 500'000u);
  assert_roots_exact(b, "after rewind across release");

  // Mutating on a new fork after restoring an older snapshot must not collide
  // with the prior generation.
  specie::tx::BlockBody alt_lock;
  alt_lock.txs.push_back(LockTx(cid, 50'000));
  BOOST_REQUIRE(b.ApplyBlock(alt_lock, ExactFee, kPostRamp + 21) == BridgeState::ApplyError::Ok);
  assert_roots_exact(b, "after alt fork lock");
  BOOST_REQUIRE(b.RestoreTo(W(0x20)));
  BOOST_CHECK_EQUAL(b.Balance(cid), 500'000u);
  assert_roots_exact(b, "after rewind of alt fork");
}
#endif

BOOST_AUTO_TEST_CASE(salted_nullifier_key_index_tracks_spent_and_reverts_cleanly) {
  BridgeState b;
  const specie::tx::Word cid = FundedChain(b, 0x95, 10'000'000);
  const auto m0 = b.Checkpoint();
  const auto bb = KReleases(cid, 4, 100'000, {4});
  BOOST_REQUIRE(b.ApplyBlock(bb, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  for (const auto& r : bb.releases)
    BOOST_CHECK(b.IsNullifierSpent(cid, r.nf));

  b.RevertTo(m0);
  for (const auto& r : bb.releases)
    BOOST_CHECK(!b.IsNullifierSpent(cid, r.nf));
}

BOOST_AUTO_TEST_CASE(decode_rejects_corrupt_sentinel_fields) {
  BridgeState b;
  const std::vector<uint8_t> valid = b.EncodeSnapshotBlob();
  // Header (magic 4, version 4, H 8, n 8) + entry 0 (idx 8, chain_id 48, anchor_state 48, mono 4, balance 8).
  constexpr size_t kSentinelAnchor = 24 + 8 + 48;
  constexpr size_t kSentinelMono = kSentinelAnchor + 48;
  constexpr size_t kSentinelBalance = kSentinelMono + 4;
  BOOST_REQUIRE(valid.size() > kSentinelBalance + 8);

  {
    BridgeState ok;
    BOOST_CHECK(ok.LoadSnapshotBlob(valid));
  }
  for (const auto& [name, off] : std::vector<std::pair<const char*, size_t>>{{"anchor_state", kSentinelAnchor},
                                                                             {"mono", kSentinelMono},
                                                                             {"balance", kSentinelBalance}}) {
    std::vector<uint8_t> corrupt = valid;
    corrupt[off] = 1;
    BridgeState dst;
    BOOST_CHECK_MESSAGE(!dst.LoadSnapshotBlob(corrupt), std::string("corrupt sentinel ") + name + " must fail Decode");
  }
}

BOOST_AUTO_TEST_SUITE_END()
