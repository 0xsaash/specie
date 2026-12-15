// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the replay self-check done before the producer emits a bridge witness.
// The registry and nullifier trees are replayed into a scratch bridge state and verified against
// the parent's committed header bridgeRoot, folding in the parent's own bridge-op digest. The digest
// is zero for a genesis or no-op parent (never an earlier bridge block's digest) and the parent's
// own digest for a bridge-op parent. A divergent replay, or a non-genesis parent with no body,
// is refused.
#include <node/node_context.hpp>
#include <chainstate/bridge_state.hpp>
#include <chainstate/block_transition.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/wallet_abi.h>
#include <consensus/consensus_constants.h>
#include <consensus/fold/witness_bundle.hpp>
#include <kernel/cs_main.h>
#include <ledger/ledger_abi.h>
#include <mempool/mempool.hpp>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <array>
#include <filesystem>
#include <string>
#include <vector>

using specie::chainstate::BridgeState;
using specie::node::BridgeReplayMatchesParentCommit;
using specie::tx::Word;

namespace {

constexpr uint64_t kPostRamp = specie::consensus::AGG_LAG + 1;

Word W(uint8_t seed) {
  Word w{};
  for (size_t i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(seed + i);
  return w;
}

specie::tx::SpecieTransaction RegisterTx(uint8_t tag) {
  using namespace specie::consensus;
  specie::tx::SpecieTransaction t;
  t.version = TX_VERSION_BRIDGE_REGISTER;
  t.reg_params.anchor_genesis = W(0x90);
  t.reg_params.burn_contract = W(tag);
  t.reg_params.envelope_version = 1;
  return t;
}

const BridgeState::FeeBurnedFn ExactFee = [](const specie::tx::SpecieTransaction&) -> uint64_t {
  return static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS);
};

specie::tx::Word BdAt(const specie::tx::BlockBody& bb, uint64_t height) {
  std::vector<specie::chainstate::TransitionOp> ops;
  if (!specie::chainstate::BuildBlockOps({}, bb, height, ops))
    return specie::tx::Word{};
  return specie::chainstate::ComputeBridgeOpDigest(ops);
}

}

BOOST_AUTO_TEST_SUITE(bridge_witness_parent_check)

BOOST_AUTO_TEST_CASE(genesis_parent_matches_the_empty_bridge_commitment) {
  BridgeState scratch;
  scratch.Reset();
  const Word committed = scratch.BridgeRoot(Word{});

  BOOST_CHECK_MESSAGE(BridgeReplayMatchesParentCommit(scratch, nullptr, 0, committed),
                      "a genesis parent (no body, zero digest) must reproduce the empty-bridge commitment");
  BOOST_CHECK_MESSAGE(!BridgeReplayMatchesParentCommit(scratch, nullptr, 0, W(0xBB)),
                      "a wrong committed root at a genesis parent must be refused");
}

BOOST_AUTO_TEST_CASE(a_no_op_parent_folds_zero_not_an_earlier_bridge_blocks_digest) {
  BridgeState scratch;
  scratch.Reset();

  specie::tx::BlockBody reg_block;
  reg_block.txs.push_back(RegisterTx(0x21));
  BOOST_REQUIRE(scratch.ApplyBlock(reg_block, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);
  const Word reg_digest = BdAt(reg_block, kPostRamp);
  BOOST_REQUIRE_MESSAGE(reg_digest != Word{}, "a register block has a NON-zero bridge-op digest");

  specie::tx::BlockBody noop_parent;
  const uint64_t parent_height = kPostRamp + 3;

  const Word committed_correct = scratch.BridgeRoot(Word{});
  const Word committed_if_inherited = scratch.BridgeRoot(reg_digest);
  BOOST_REQUIRE_MESSAGE(
      committed_correct != committed_if_inherited,
      "the two candidate commitments differ — so this test can tell the zero digest from the inherited one");

  BOOST_CHECK_MESSAGE(BridgeReplayMatchesParentCommit(scratch, &noop_parent, parent_height, committed_correct),
                      "a no-op parent folds the ZERO digest and reproduces BridgeRoot(0) of the current state");
  BOOST_CHECK_MESSAGE(!BridgeReplayMatchesParentCommit(scratch, &noop_parent, parent_height, committed_if_inherited),
                      "it must NOT accept the earlier bridge block's digest — that is the retain-the-last-digest bug");
}

BOOST_AUTO_TEST_CASE(a_bridge_op_parent_folds_its_own_digest) {
  BridgeState scratch;
  scratch.Reset();

  specie::tx::BlockBody reg_parent;
  reg_parent.txs.push_back(RegisterTx(0x31));
  const uint64_t parent_height = kPostRamp;
  BOOST_REQUIRE(scratch.ApplyBlock(reg_parent, ExactFee, parent_height) == BridgeState::ApplyError::Ok);

  const Word parent_digest = BdAt(reg_parent, parent_height);
  BOOST_REQUIRE(parent_digest != Word{});
  const Word committed = scratch.BridgeRoot(parent_digest);

  BOOST_CHECK_MESSAGE(BridgeReplayMatchesParentCommit(scratch, &reg_parent, parent_height, committed),
                      "a bridge-op parent folds its OWN digest and reproduces the committed root");
  BOOST_CHECK_MESSAGE(
      !BridgeReplayMatchesParentCommit(scratch, &reg_parent, parent_height, scratch.BridgeRoot(Word{})),
      "treating a bridge-op parent as a no-op (zero digest) must be refused — the header folded the real digest");
}

BOOST_AUTO_TEST_CASE(a_divergent_replay_is_refused) {
  BridgeState scratch;
  scratch.Reset();
  specie::tx::BlockBody reg_parent;
  reg_parent.txs.push_back(RegisterTx(0x41));
  const uint64_t parent_height = kPostRamp;
  BOOST_REQUIRE(scratch.ApplyBlock(reg_parent, ExactFee, parent_height) == BridgeState::ApplyError::Ok);

  const Word bogus_commit = W(0x7E);
  BOOST_CHECK_MESSAGE(
      !BridgeReplayMatchesParentCommit(scratch, &reg_parent, parent_height, bogus_commit),
      "a replay that does not reproduce the parent's committed bridgeRoot must be refused, never emitted");
}

BOOST_AUTO_TEST_CASE(a_non_genesis_parent_with_no_body_is_refused_even_when_the_zero_digest_would_match) {
  BridgeState scratch;
  scratch.Reset();
  specie::tx::BlockBody reg;
  reg.txs.push_back(RegisterTx(0x51));
  BOOST_REQUIRE(scratch.ApplyBlock(reg, ExactFee, kPostRamp) == BridgeState::ApplyError::Ok);

  const Word zero_digest_commit = scratch.BridgeRoot(Word{});

  BOOST_CHECK_MESSAGE(
      !BridgeReplayMatchesParentCommit(scratch, nullptr, kPostRamp + 2, zero_digest_commit),
      "a non-genesis parent with no body must be REFUSED, even against scratch.BridgeRoot(0) — the zero-digest "
      "fallback must never accidentally pass a parent whose own digest could not be derived");
  BOOST_CHECK_MESSAGE(!BridgeReplayMatchesParentCommit(scratch, nullptr, 1, zero_digest_commit),
                      "a height-1 parent is not genesis: with no body it is refused too");
}

BOOST_AUTO_TEST_CASE(confirmed_bridge_witness_uses_snapshot_fast_path_and_matches_genesis_replay,
                     *boost::unit_test::label("slow")) {
  namespace sfs = std::filesystem;
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-witness-snap-fastpath";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  std::array<uint8_t, 48> seed{};
  for (size_t i = 0; i < seed.size(); ++i)
    seed[i] = static_cast<uint8_t>(0x30 + i);
  Word owner{};
  BOOST_REQUIRE_EQUAL(specie_sig_keygen(seed.data(), owner.data()), 1);

  auto mine_block = [&](specie::node::NodeContext& n, const Word& cb_owner) {
    std::string hash_hex;
    BOOST_REQUIRE(n.GenerateBlock(cb_owner, {}, hash_hex) == specie::node::NodeContext::MintOutcome::Connected);
  };

  auto coinbase_at = [&](uint64_t h) {
    specie::tx::TxInput in{};
    in.amount = specie::tx::Emission(h);
    in.owner = owner;
    in.salt = specie::tx::CoinbaseSalt(h, 0);
    return in;
  };
  auto sign_tx = [&](specie::tx::SpecieTransaction& tx) {
    Word dig{};
    BOOST_REQUIRE(specie::tx::Txid(tx, 3u, 0u, dig));
    size_t sig_len = 0;
    specie_sig_sign(seed.data(), dig.data(), nullptr, &sig_len);
    std::vector<uint8_t> sig(sig_len);
    BOOST_REQUIRE_EQUAL(specie_sig_sign(seed.data(), dig.data(), sig.data(), &sig_len), 1);
    sig.resize(sig_len);
    tx.inputs[0].sig = std::move(sig);
  };

  int64_t h_reg = 0;
  int64_t h_lock = 0;
  Word chain_id{};
  std::vector<uint8_t> reg_wire_fast;
  std::vector<uint8_t> lock_wire_fast;

  {
    auto node = specie::node::NodeContext::Create("regtest", dir);
    BOOST_REQUIRE(node->Startup());

    // Mine enough blocks past regtest coinbase maturity (and AGG_LAG) so heights 1..3 are spendable.
    for (int i = 0; i < 3; ++i)
      mine_block(*node, owner);
    const int mature_blocks = params->GetConsensus().nCoinbaseMaturity + 2;
    for (int i = 0; i < mature_blocks; ++i)
      mine_block(*node, W(0x11));

    specie::tx::SpecieTransaction reg;
    reg.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
    reg.expiry_height = 1'000'000;
    reg.inputs.push_back(coinbase_at(1));
    reg.reg_params.burn_contract = W(0x71);
    reg.reg_params.anchor_genesis = W(0x72);
    reg.reg_params.recovery_rule = W(0x73);
    reg.reg_params.release_vk_commit = W(0x74);
    reg.reg_params.envelope_version = 1;
    reg.reg_params.staleness_window = 0;
    {
      const uint64_t sin = reg.inputs[0].amount;
      const uint64_t next_h = static_cast<uint64_t>(node->Height() + 1);
      const uint64_t realized = specie_realized_fee(specie::consensus::BASE_FEE_GENESIS, reg.version, 1, 1);
      const uint64_t sec = specie_sec_fee(next_h, sin);
      const uint64_t burn = static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS);
      reg.fee_max = realized * 10 + sec + 1000;
      reg.outputs.push_back({sin - burn - realized - sec, W(0x40), W(0x41)});
    }
    chain_id = specie::tx::RegParamsChainId(reg.reg_params);
    sign_tx(reg);
    {
      LOCK(::cs_main);
      BOOST_REQUIRE(node->Mempool().Accept(reg) == specie::mempool::AcceptResult::ACCEPTED);
    }
    mine_block(*node, W(0x11));
    h_reg = node->Height();

    specie::tx::SpecieTransaction lock;
    lock.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    lock.expiry_height = 1'000'000;
    lock.inputs.push_back(coinbase_at(2));
    constexpr uint64_t kLockAmt = 300'000;
    {
      const uint64_t sin = lock.inputs[0].amount;
      const uint64_t next_h = static_cast<uint64_t>(node->Height() + 1);
      const uint64_t realized = specie_realized_fee(specie::consensus::BASE_FEE_GENESIS, lock.version, 1, 1);
      const uint64_t sec = specie_sec_fee(next_h, sin);
      lock.fee_max = realized * 10 + sec + 1000;
      lock.outputs.push_back({sin - kLockAmt - realized - sec, W(0x50), W(0x51)});
    }
    lock.a_lock = kLockAmt;
    lock.chain_id = chain_id;
    lock.mint_selector = 7;
    lock.dest = W(0x60);
    lock.nonce = W(0x61);
    sign_tx(lock);
    {
      LOCK(::cs_main);
      BOOST_REQUIRE(node->Mempool().Accept(lock) == specie::mempool::AcceptResult::ACCEPTED);
    }
    mine_block(*node, W(0x11));
    h_lock = node->Height();

    std::vector<specie::consensus::fold::BridgeWitness> wit_reg;
    BOOST_REQUIRE(node->GetConfirmedBridgeWitness(h_reg, wit_reg));
    BOOST_REQUIRE_EQUAL(wit_reg.size(), 1u);
    BOOST_CHECK(wit_reg[0].op_tag == specie::consensus::fold::BridgeOpTag::Register);
    BOOST_CHECK_EQUAL(node->LastBridgeWitnessReplayBlocksForTest(), 0u);
    {
      specie::consensus::fold::WitnessBundle b;
      b.bridges = wit_reg;
      reg_wire_fast = specie::consensus::fold::EncodeWitnessBundle(b);
    }

    std::vector<specie::consensus::fold::BridgeWitness> wit_lock;
    BOOST_REQUIRE(node->GetConfirmedBridgeWitness(h_lock, wit_lock));
    BOOST_REQUIRE_EQUAL(wit_lock.size(), 1u);
    BOOST_CHECK(wit_lock[0].op_tag == specie::consensus::fold::BridgeOpTag::Lock);
    BOOST_CHECK_EQUAL(node->LastBridgeWitnessReplayBlocksForTest(), 0u);
    {
      specie::consensus::fold::WitnessBundle b;
      b.bridges = wit_lock;
      lock_wire_fast = specie::consensus::fold::EncodeWitnessBundle(b);
    }

    // A corrupt (undecodable) snapshot must fall back to genesis replay instead of blocking.
    BOOST_REQUIRE(node->ReplaceBridgeSnapshotForTest(h_lock, {0xFF, 0x00}));
    std::vector<specie::consensus::fold::BridgeWitness> wit_lock_corrupt_fb;
    BOOST_REQUIRE(node->GetConfirmedBridgeWitness(h_lock, wit_lock_corrupt_fb));
    BOOST_CHECK_EQUAL(node->LastBridgeWitnessReplayBlocksForTest(), static_cast<size_t>(h_lock - 1));
    {
      specie::consensus::fold::WitnessBundle b;
      b.bridges = wit_lock_corrupt_fb;
      BOOST_CHECK(specie::consensus::fold::EncodeWitnessBundle(b) == lock_wire_fast);
    }

    // A valid-format but divergent snapshot (empty state where h_reg is already registered) must
    // fail the parent bridgeRoot check and fall back to genesis replay.
    BridgeState empty_bridge;
    empty_bridge.Reset();
    const Word dummy_key = W(0xAA);
    BOOST_REQUIRE(empty_bridge.SnapshotFor(dummy_key));
    const auto empty_blob = empty_bridge.SnapshotBlobFor(dummy_key);
    BOOST_REQUIRE(empty_blob.has_value());
    BOOST_REQUIRE(node->ReplaceBridgeSnapshotForTest(h_lock, *empty_blob));
    std::vector<specie::consensus::fold::BridgeWitness> wit_lock_divergent_fb;
    BOOST_REQUIRE(node->GetConfirmedBridgeWitness(h_lock, wit_lock_divergent_fb));
    BOOST_CHECK_EQUAL(node->LastBridgeWitnessReplayBlocksForTest(), static_cast<size_t>(h_lock - 1));
    {
      specie::consensus::fold::WitnessBundle b;
      b.bridges = wit_lock_divergent_fb;
      BOOST_CHECK(specie::consensus::fold::EncodeWitnessBundle(b) == lock_wire_fast);
    }
  }

  // Fresh reopen from durable bridge.dat has no in-memory snapshots: GetConfirmedBridgeWitness falls
  // back to genesis replay and must produce byte-identical witnesses for both blocks. A newly mined
  // bridge block after restart immediately hits the 0-replay snapshot fast path again.
  {
    auto restarted = specie::node::NodeContext::Create("regtest", dir);
    BOOST_REQUIRE(restarted->Startup());

    std::vector<specie::consensus::fold::BridgeWitness> wit_reg_cold;
    BOOST_REQUIRE(restarted->GetConfirmedBridgeWitness(h_reg, wit_reg_cold));
    BOOST_CHECK_EQUAL(restarted->LastBridgeWitnessReplayBlocksForTest(), static_cast<size_t>(h_reg - 1));
    {
      specie::consensus::fold::WitnessBundle b;
      b.bridges = wit_reg_cold;
      BOOST_CHECK(specie::consensus::fold::EncodeWitnessBundle(b) == reg_wire_fast);
    }

    std::vector<specie::consensus::fold::BridgeWitness> wit_lock_cold;
    BOOST_REQUIRE(restarted->GetConfirmedBridgeWitness(h_lock, wit_lock_cold));
    BOOST_CHECK_EQUAL(restarted->LastBridgeWitnessReplayBlocksForTest(), static_cast<size_t>(h_lock - 1));
    {
      specie::consensus::fold::WitnessBundle b;
      b.bridges = wit_lock_cold;
      BOOST_CHECK(specie::consensus::fold::EncodeWitnessBundle(b) == lock_wire_fast);
    }

    specie::tx::SpecieTransaction lock2;
    lock2.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    lock2.expiry_height = 1'000'000;
    lock2.inputs.push_back(coinbase_at(3));
    constexpr uint64_t kLockAmt2 = 250'000;
    {
      const uint64_t sin = lock2.inputs[0].amount;
      const uint64_t next_h = static_cast<uint64_t>(restarted->Height() + 1);
      const uint64_t realized = specie_realized_fee(specie::consensus::BASE_FEE_GENESIS, lock2.version, 1, 1);
      const uint64_t sec = specie_sec_fee(next_h, sin);
      lock2.fee_max = realized * 10 + sec + 1000;
      lock2.outputs.push_back({sin - kLockAmt2 - realized - sec, W(0x52), W(0x53)});
    }
    lock2.a_lock = kLockAmt2;
    lock2.chain_id = chain_id;
    lock2.mint_selector = 8;
    lock2.dest = W(0x62);
    lock2.nonce = W(0x63);
    sign_tx(lock2);
    {
      LOCK(::cs_main);
      BOOST_REQUIRE(restarted->Mempool().Accept(lock2) == specie::mempool::AcceptResult::ACCEPTED);
    }
    mine_block(*restarted, W(0x11));
    const int64_t h_lock2 = restarted->Height();

    std::vector<specie::consensus::fold::BridgeWitness> wit_lock2;
    BOOST_REQUIRE(restarted->GetConfirmedBridgeWitness(h_lock2, wit_lock2));
    BOOST_REQUIRE_EQUAL(wit_lock2.size(), 1u);
    BOOST_CHECK(wit_lock2[0].op_tag == specie::consensus::fold::BridgeOpTag::Lock);
    BOOST_CHECK_EQUAL(restarted->LastBridgeWitnessReplayBlocksForTest(), 0u);
  }

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
