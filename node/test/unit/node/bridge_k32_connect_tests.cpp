// Copyright (c) 2026 The Specie developers
// Tests for release-bearing blocks through template assembly and BlockCommit.
// A 100,000-unit release at epoch 0 pays exactly 80 (coinbases with +2 or +1 fail).
// One witness with b_cnt=2 covers two releases in a single verifier call.
// A chain registered in one block can lock and then release in later blocks.
// Register, lock, and release may share a block in that order; reverse fails.
// A bad release unwinds earlier ops; duplicate nf or reserve underflow is rejected.
// Combined register, lock, and releases cannot exceed 32 ops (rule:bridgeposition).
// Empty proof or vk, and an unregistered chain, are value fails.
// Missing local registration words on a registered chain is a local fault.
// Block load and next base fee count parent releases; reused nf is ReplayedNullifier.
// Release-only blocks: K = MAX_BRIDGE_PROOFS releases and M = MAX_RELEASE_BATCHES batches connect.
// K+1 releases or M+1 batches do not parse; Connect parses the body before its signature gate, so
// such a body is refused there as STRUCTURE_FAIL. The prescreen ceiling and the bridge state's own
// batch-shape checks, which the parser shadows at connect, are driven directly. A batch mixing chain
// ids is a value fail.

#include <chainstate/block.hpp>
#include <chainstate/block_commit.hpp>
#include <chainstate/block_prescreen.hpp>
#include <chainstate/block_submit_outcome.h>
#include <chainstate/block_transition.hpp>
#include <chainstate/body_store.hpp>
#include <chainstate/bridge_state.hpp>
#include <chainstate/chain.h>
#include <chainstate/chainparams.hpp>
#include <chainstate/chainstate_manager.hpp>
#include <chainstate/coinbase_ring.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/wallet_abi.h>
#include <consensus/bridge_release_gate.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/fold/mock_release.hpp>
#include <consensus/fold/witness_bundle.hpp>
#include <consensus/fold/witness_emitter.hpp>
#include <consensus/nullifier_tree.hpp>
#include <consensus/registry_tree.hpp>
#include <consensus/state_tree.hpp>
#include <kernel/cs_main.h>
#include <ledger/coin_state.hpp>
#include <ledger/ledger_abi.h>
#include <ledger/payload_root.hpp>
#include <ledger/word_codec.h>
#include <node/fee_assembly.hpp>
#include <node/node_context.hpp>
#include <storage/block_db.hpp>
#include <tx/transaction.hpp>
#include "util/direct_commit_harness.hpp"
#include "util/placed_record.hpp"

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <memory>
#include <string>
#include <vector>

namespace sfs = std::filesystem;
using specie::tx::BlockBody;
using specie::tx::BlockRelease;
using specie::tx::ReleaseWitness;
using specie::tx::SpecieTransaction;
using specie::tx::Word;
using O = specie::chainstate::BlockSubmitOutcome;
using specie::chainstate::CommitResult;
using specie::consensus::fold::BridgeOpInput;
using specie::consensus::fold::BridgeOpTag;
using specie::consensus::fold::BridgeWitness;
using specie::consensus::fold::MockReleaseVerifier;
using specie::consensus::fold::StateWitness;
using specie::consensus::fold::WitnessBundle;
using namespace specie::testutil::k32;

namespace {

void GrindTemplate(std::vector<uint8_t>& blk) {
  auto p = specie::chainstate::ChainParams::CreateRegTest();
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(blk.data(), CBlockHeader::HEADER_SIZE));
  bool found = false;
  uint256 s;
  for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
    h.nNonce = static_cast<uint32_t>(n);
    if (specie::consensus::CheckProofOfWork(h, h.nBits, *p, specie::crypto::POWVerifyMode::MINING, &s)) {
      found = true;
      break;
    }
  }
  BOOST_REQUIRE(found);
  const auto ser = h.Serialize();
  std::copy(ser.begin(), ser.end(), blk.begin());
}

struct NodeFixture {
  sfs::path dir;
  std::unique_ptr<specie::node::NodeContext> node;
  std::array<uint8_t, 48> seed{};
  Word owner{};
  Word chain_id{};
  SpecieTransaction::RegParams params{};

  explicit NodeFixture(const char* tag) : dir(sfs::temp_directory_path() / (std::string("specie-bridge-k32-") + tag)) {
    sfs::remove_all(dir);
    for (size_t i = 0; i < seed.size(); ++i)
      seed[i] = static_cast<uint8_t>(0x31 + i);
    BOOST_REQUIRE(specie_sig_keygen(seed.data(), owner.data()) == 1);
    node = specie::node::NodeContext::Create("regtest", dir);
    BOOST_REQUIRE(node->Startup());
    BOOST_REQUIRE(node->EnableMockProof());
    node->SetAggproofEnforce(true);
    node->SetMiningOwner(owner);
    BOOST_REQUIRE(node->MineTo(static_cast<int>(specie::consensus::AGG_LAG) + 2));
    params = ValidRegParams(0x90);
    chain_id = specie::tx::RegParamsChainId(params);
  }

  ~NodeFixture() {
    node.reset();
    std::error_code ec;
    sfs::remove_all(dir, ec);
  }

  bool SignTx(SpecieTransaction& tx) const {
    Word dig{};
    if (!specie::tx::Txid(tx, 3u, 0u, dig))
      return false;
    size_t n = 0;
    specie_sig_sign(seed.data(), dig.data(), nullptr, &n);
    std::vector<uint8_t> sig(n);
    if (specie_sig_sign(seed.data(), dig.data(), sig.data(), &n) != 1)
      return false;
    sig.resize(n);
    tx.inputs[0].sig = std::move(sig);
    return true;
  }

  bool MineAuto() {
    auto b = node->AssembleTemplateBlockBytes(owner);
    if (!b)
      return false;
    GrindTemplate(*b);
    if (node->SubmitBlock(*b) != O::CONNECTED)
      return false;
    node->WaitForProducerIdle();
    return true;
  }

  int MintMaturedCoinbases(int count) {
    constexpr int kRegtestMaturity = 8;
    const int first_h = node->Height() + 1;
    for (int i = 0; i < count + kRegtestMaturity + 1; ++i) {
      BOOST_REQUIRE(MineAuto());
    }
    return first_h;
  }

  specie::tx::TxInput CoinbaseInput(int h) const {
    specie::tx::TxInput in{};
    in.amount = specie::tx::Emission(static_cast<uint64_t>(h));
    in.owner = owner;
    in.salt = specie::tx::CoinbaseSalt(static_cast<uint64_t>(h), 0);
    return in;
  }

  SpecieTransaction BuildRegister(int cb_h, const SpecieTransaction::RegParams& p, uint8_t salt_tag) const {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
    t.expiry_height = 1'000'000;
    t.inputs.push_back(CoinbaseInput(cb_h));
    t.fee_max = t.inputs[0].amount / 2;
    t.outputs.push_back({0, W(0x40), W(salt_tag)});
    t.reg_params = p;
    BOOST_REQUIRE(SignTx(t));
    return t;
  }

  SpecieTransaction BuildLock(int cb_h, const Word& cid, uint64_t a_lock, uint8_t salt_tag) const {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.expiry_height = 1'000'000;
    t.inputs.push_back(CoinbaseInput(cb_h));
    t.fee_max = t.inputs[0].amount / 2;
    t.outputs.push_back({0, W(0x50), W(salt_tag)});
    t.a_lock = a_lock;
    t.chain_id = cid;
    t.mint_selector = 6;
    t.dest = W(0x60);
    t.nonce = W(static_cast<uint8_t>(salt_tag + 0x20));
    BOOST_REQUIRE(SignTx(t));
    return t;
  }
};

specie_core::W12 FoldPath(const specie_core::W12& leaf, uint32_t index, const std::vector<Word>& siblings) {
  specie_core::W12 cur = leaf;
  for (size_t l = 0; l < siblings.size(); ++l) {
    const specie_core::W12 sib = specie::ledger::WordFromBytes(siblings[l].data());
    cur = ((index >> l) & 1u) ? specie_core::h2(sib, cur) : specie_core::h2(cur, sib);
  }
  return cur;
}

specie_core::W12 FoldStateWitness(const StateWitness& s) {
  return FoldPath(specie::ledger::WordFromBytes(s.leaf.data()), s.index, s.siblings);
}

}

BOOST_AUTO_TEST_SUITE(bridge_k32_connect)

BOOST_AUTO_TEST_CASE(release_fee_template_to_connect_100k) {
  NodeFixture f("q2-fee-100k");
  f.node->SeedBridgeForTest(f.chain_id, f.params.anchor_genesis, 500'000);
  const uint64_t h = static_cast<uint64_t>(f.node->Height()) + 1;

  constexpr uint64_t kGross = 100'000;
  const uint64_t expected_fee = specie_release_fee(h, kGross);
  BOOST_REQUIRE_EQUAL(expected_fee, 80ULL);

  BlockRelease rel{};
  rel.chain_id = f.chain_id;
  rel.gross = kGross;
  rel.dest = W(0xD1);
  rel.nf = W(0xE1);

  auto blk = f.node->AssembleTemplateBlockBytesWithReleases(f.owner, {rel}, {MakeWitness(1, f.params)});
  BOOST_REQUIRE_MESSAGE(blk.has_value(), "template must assemble for 100k release");

  BlockBody bb;
  BOOST_REQUIRE(specie::tx::DeserializeBlockBody(
      std::span<const uint8_t>(blk->data() + CBlockHeader::HEADER_SIZE, blk->size() - CBlockHeader::HEADER_SIZE),
      bb));
  uint64_t cb_sum = 0;
  for (const auto& c : bb.coinbase)
    cb_sum += c.amount;
  BOOST_CHECK_EQUAL(cb_sum, specie::tx::Emission(h) + 80ULL);

  for (uint64_t bad_fee : {2ULL, 1ULL}) {
    BlockBody bad_bb = bb;
    bad_bb.coinbase.clear();
    specie::node::AppendCoinbaseOutputs(bad_bb.coinbase, specie::tx::Emission(h) + bad_fee, f.owner);
    const auto bad_body = specie::tx::SerializeBlockBody(bad_bb);
    CBlockHeader hdr;
    BOOST_REQUIRE(hdr.Deserialize(blk->data(), CBlockHeader::HEADER_SIZE));
    const auto pr = specie::ledger::ComputePayloadRoot(bad_bb);
    std::memcpy(hdr.payloadRoot.begin(), pr.data(), 32);
    const auto hdr_bytes = hdr.Serialize();
    std::vector<uint8_t> bad_blk(hdr_bytes.begin(), hdr_bytes.end());
    bad_blk.insert(bad_blk.end(), bad_body.begin(), bad_body.end());
    GrindTemplate(bad_blk);
    BOOST_CHECK_MESSAGE(f.node->SubmitBlock(bad_blk) != O::CONNECTED,
                        "tampered coinbase fee=" << bad_fee << " must NOT connect");
    BOOST_CHECK_EQUAL(f.node->BridgeBalanceForTest(f.chain_id), 500'000ULL);
  }

  GrindTemplate(*blk);
  BOOST_REQUIRE_EQUAL(static_cast<int>(f.node->SubmitBlock(*blk)), static_cast<int>(O::CONNECTED));
  BOOST_CHECK_EQUAL(f.node->BridgeBalanceForTest(f.chain_id), 400'000ULL);
  specie::consensus::ReleaseEffect eff{};
  BOOST_REQUIRE(specie::consensus::CheckRelease(rel, h, eff) == specie::consensus::ReleaseGateError::Ok);
  BOOST_CHECK_EQUAL(eff.net, 99'920ULL);
  BOOST_CHECK_EQUAL(f.node->CoinIsLive(eff.coin.data()), 1);
}

BOOST_AUTO_TEST_CASE(batched_witness_two_releases_template_to_connect) {
  NodeFixture f("batched-b2");
  f.node->SeedBridgeForTest(f.chain_id, f.params.anchor_genesis, 500'000);
  f.node->SeedRegWordsForTest(f.chain_id, f.params.release_vk_commit, f.params.burn_contract);

  MockReleaseVerifier verifier;
  verifier.code = 0;
  f.node->SetReleaseVerifier(&verifier);

  const uint64_t h = static_cast<uint64_t>(f.node->Height()) + 1;
  BlockRelease r1{}, r2{};
  r1.chain_id = f.chain_id;
  r1.gross = 100'000;
  r1.dest = W(0xD1);
  r1.nf = W(0xE1);
  r2.chain_id = f.chain_id;
  r2.gross = 50'000;
  r2.dest = W(0xD2);
  r2.nf = W(0xE2);

  ReleaseWitness w = MakeWitness(2, f.params);
  auto blk = f.node->AssembleTemplateBlockBytesWithReleases(f.owner, {r1, r2}, {w});
  BOOST_REQUIRE_MESSAGE(blk.has_value(), "template must accept 1 witness with b_cnt=2 covering 2 releases");

  BlockBody bb;
  BOOST_REQUIRE(specie::tx::DeserializeBlockBody(
      std::span<const uint8_t>(blk->data() + CBlockHeader::HEADER_SIZE, blk->size() - CBlockHeader::HEADER_SIZE),
      bb));
  BOOST_CHECK_EQUAL(bb.releases.size(), 2u);
  BOOST_CHECK_EQUAL(bb.witnesses.size(), 1u);
  BOOST_CHECK_EQUAL(bb.witnesses[0].b_cnt, 2u);
  uint64_t cb_sum = 0;
  for (const auto& c : bb.coinbase)
    cb_sum += c.amount;
  BOOST_CHECK_EQUAL(cb_sum, specie::tx::Emission(h) + 80ULL + 40ULL);

  GrindTemplate(*blk);
  BOOST_REQUIRE_EQUAL(static_cast<int>(f.node->SubmitBlock(*blk)), static_cast<int>(O::CONNECTED));

  BOOST_REQUIRE_EQUAL(verifier.calls.size(), 1u);
  BOOST_CHECK_EQUAL(verifier.calls[0].b_cnt, 2u);
  BOOST_CHECK_EQUAL(verifier.calls[0].releases_bytes.size(), 4u + 2u * 156u);
  BOOST_CHECK_EQUAL(verifier.calls[0].height, h);
  BOOST_CHECK(verifier.calls[0].reg_vk_commit ==
              std::vector<uint8_t>(f.params.release_vk_commit.begin(), f.params.release_vk_commit.end()));
  BOOST_CHECK(verifier.calls[0].reg_burn_contract ==
              std::vector<uint8_t>(f.params.burn_contract.begin(), f.params.burn_contract.end()));
  BOOST_CHECK(verifier.calls[0].reg_anchor ==
              std::vector<uint8_t>(f.params.anchor_genesis.begin(), f.params.anchor_genesis.end()));

  BOOST_CHECK_EQUAL(f.node->BridgeBalanceForTest(f.chain_id), 350'000ULL);
  specie::consensus::ReleaseEffect e1{}, e2{};
  BOOST_REQUIRE(specie::consensus::CheckRelease(r1, h, e1) == specie::consensus::ReleaseGateError::Ok);
  BOOST_REQUIRE(specie::consensus::CheckRelease(r2, h, e2) == specie::consensus::ReleaseGateError::Ok);
  BOOST_CHECK_EQUAL(f.node->CoinIsLive(e1.coin.data()), 1);
  BOOST_CHECK_EQUAL(f.node->CoinIsLive(e2.coin.data()), 1);

  f.node->SetReleaseVerifier(nullptr);
}

BOOST_AUTO_TEST_CASE(cross_block_register_projection_scratch_and_connect, *boost::unit_test::label("slow")) {
  NodeFixture f("cross-block-reg");
  const int cb0 = f.MintMaturedCoinbases(3);

  const auto reg_p = ValidRegParams(0x7A);
  const Word cid = specie::tx::RegParamsChainId(reg_p);

  const auto reg_tx = f.BuildRegister(cb0, reg_p, 0x81);
  BOOST_REQUIRE(f.node->Mempool().Accept(reg_tx) == specie::mempool::AcceptResult::ACCEPTED);
  BOOST_REQUIRE(f.MineAuto());

  const auto lock_tx = f.BuildLock(cb0 + 1, cid, 300'000, 0x82);
  BOOST_REQUIRE(f.node->Mempool().Accept(lock_tx) == specie::mempool::AcceptResult::ACCEPTED);
  BOOST_REQUIRE(f.MineAuto());
  BOOST_CHECK_EQUAL(f.node->BridgeBalanceForTest(cid), 300'000ULL);

  MockReleaseVerifier verifier;
  verifier.code = 0;
  f.node->SetReleaseVerifier(&verifier);

  BlockRelease rel{};
  rel.chain_id = cid;
  rel.gross = 100'000;
  rel.dest = W(0xD3);
  rel.nf = W(0xE3);
  auto blk = f.node->AssembleTemplateBlockBytesWithReleases(f.owner, {rel}, {MakeWitness(1, reg_p)});
  BOOST_REQUIRE_MESSAGE(blk.has_value(),
                        "template projection must find m_reg_words for a chain registered in an earlier block");
  GrindTemplate(*blk);
  BOOST_REQUIRE_EQUAL(static_cast<int>(f.node->SubmitBlock(*blk)), static_cast<int>(O::CONNECTED));
  BOOST_CHECK_EQUAL(f.node->BridgeBalanceForTest(cid), 200'000ULL);
  BOOST_REQUIRE_EQUAL(verifier.calls.size(), 1u);
  BOOST_CHECK(verifier.calls[0].reg_vk_commit ==
              std::vector<uint8_t>(reg_p.release_vk_commit.begin(), reg_p.release_vk_commit.end()));
  BOOST_CHECK(verifier.calls[0].reg_burn_contract ==
              std::vector<uint8_t>(reg_p.burn_contract.begin(), reg_p.burn_contract.end()));
  BOOST_CHECK(verifier.calls[0].reg_anchor ==
              std::vector<uint8_t>(reg_p.anchor_genesis.begin(), reg_p.anchor_genesis.end()));

  f.node->SetReleaseVerifier(nullptr);
}

BOOST_AUTO_TEST_CASE(direct_connect_same_block_register_lock_release_and_negatives, *boost::unit_test::label("slow")) {
  const auto reg_p = ValidRegParams(0x7B);
  const Word cid = specie::tx::RegParamsChainId(reg_p);

  {
    DirectCommitHarness h("s1-pos");
    MockReleaseVerifier verifier;
    verifier.code = 0;
    h.commit.SetReleaseVerifier(&verifier);

    const auto in_reg = h.SeedLiveCoin(1'000'000, 0x10);
    const auto in_lock = h.SeedLiveCoin(1'000'000, 0x11);
    const auto tx_reg = h.MakeSignedRegister(in_reg, reg_p, 0x20);
    const auto tx_lock = h.MakeSignedLock(in_lock, cid, 200'000, 0x21);

    BlockRelease rel{};
    rel.chain_id = cid;
    rel.gross = 100'000;
    rel.dest = W(0xD4);
    rel.nf = W(0xE4);

    BlockBody bb;
    bb.txs = {tx_reg, tx_lock};
    bb.releases = {rel};
    bb.witnesses = {MakeWitness(1, reg_p)};
    const uint64_t cb_val = specie::node::CoinbaseReward(bb.txs, bb.releases, h.height);
    specie::node::AppendCoinbaseOutputs(bb.coinbase, cb_val, h.owner);

    const Word state_before = h.eng.Root();
    const Word bridge_before = h.bridge.BridgeStateRoot();
    uint256 blk_hash{};
    const CommitResult rc = h.ConnectBody(bb, blk_hash);
    BOOST_REQUIRE_EQUAL(static_cast<int>(rc), static_cast<int>(CommitResult::OK));

    BOOST_CHECK(h.bridge.IsRegistered(cid));
    BOOST_CHECK_EQUAL(h.bridge.Balance(cid), 100'000ULL);
    BOOST_REQUIRE(h.bridge.RegWordsFor(cid).has_value());
    BOOST_CHECK(h.bridge.RegWordsFor(cid)->vk_commit == reg_p.release_vk_commit);
    BOOST_REQUIRE_EQUAL(verifier.calls.size(), 1u);
    BOOST_CHECK_EQUAL(verifier.calls[0].b_cnt, 1u);

    specie::consensus::ReleaseEffect eff{};
    BOOST_REQUIRE(specie::consensus::CheckRelease(rel, h.height, eff) == specie::consensus::ReleaseGateError::Ok);
    BOOST_CHECK(h.eng.Contains(eff.coin.data()));

    const CommitResult drc = h.commit.Disconnect(h.height,
                                                 std::span<const uint8_t>(blk_hash.begin(), 32),
                                                 std::span<const uint8_t>(h.prev_hash.begin(), 32),
                                                 std::span<const uint8_t>(state_before.data(), 48));
    BOOST_REQUIRE_EQUAL(static_cast<int>(drc), static_cast<int>(CommitResult::OK));
    BOOST_CHECK(!h.eng.Contains(eff.coin.data()));
    BOOST_CHECK(h.eng.Root() == state_before);
    (void)bridge_before;
  }

  {
    DirectCommitHarness h("s1-lock-before-reg");
    const auto in_lock = h.SeedLiveCoin(1'000'000, 0x12);
    const auto in_reg = h.SeedLiveCoin(1'000'000, 0x13);
    const auto tx_lock = h.MakeSignedLock(in_lock, cid, 200'000, 0x22);
    const auto tx_reg = h.MakeSignedRegister(in_reg, reg_p, 0x23);

    BlockBody bb;
    bb.txs = {tx_lock, tx_reg};
    const uint64_t cb_val = specie::node::CoinbaseReward(bb.txs, bb.releases, h.height);
    specie::node::AppendCoinbaseOutputs(bb.coinbase, cb_val, h.owner);

    const Word bridge_before = h.bridge.BridgeStateRoot();
    uint256 blk_hash{};
    const CommitResult rc = h.ConnectBody(bb, blk_hash, Word{});
    BOOST_CHECK_EQUAL(static_cast<int>(rc), static_cast<int>(CommitResult::VALUE_FAIL));
    BOOST_CHECK(!h.bridge.IsRegistered(cid));
    BOOST_CHECK(h.bridge.BridgeStateRoot() == bridge_before);
  }

  {
    DirectCommitHarness h("s1-bad-release-unwind");
    MockReleaseVerifier verifier;
    verifier.code = 4;
    h.commit.SetReleaseVerifier(&verifier);

    const auto in_reg = h.SeedLiveCoin(1'000'000, 0x14);
    const auto in_lock = h.SeedLiveCoin(1'000'000, 0x15);
    const auto tx_reg = h.MakeSignedRegister(in_reg, reg_p, 0x24);
    const auto tx_lock = h.MakeSignedLock(in_lock, cid, 200'000, 0x25);

    BlockRelease rel{};
    rel.chain_id = cid;
    rel.gross = 100'000;
    rel.dest = W(0xD5);
    rel.nf = W(0xE5);

    BlockBody bb;
    bb.txs = {tx_reg, tx_lock};
    bb.releases = {rel};
    bb.witnesses = {MakeWitness(1, reg_p)};
    const uint64_t cb_val = specie::node::CoinbaseReward(bb.txs, bb.releases, h.height);
    specie::node::AppendCoinbaseOutputs(bb.coinbase, cb_val, h.owner);

    const Word bridge_before = h.bridge.BridgeStateRoot();
    uint256 blk_hash{};
    const CommitResult rc = h.ConnectBody(bb, blk_hash);
    BOOST_CHECK_EQUAL(static_cast<int>(rc), static_cast<int>(CommitResult::VALUE_FAIL));
    BOOST_CHECK(!h.bridge.IsRegistered(cid));
    BOOST_CHECK(!h.bridge.RegWordsFor(cid).has_value());
    BOOST_CHECK(h.bridge.BridgeStateRoot() == bridge_before);
    BOOST_CHECK_EQUAL(verifier.calls.size(), 1u);
  }

  {
    DirectCommitHarness h("s1-dup-nf-and-underflow");
    BOOST_REQUIRE(h.bridge.RegisterChain(cid, reg_p.anchor_genesis));
    h.bridge.SeedRegWordsForTest(cid, reg_p.release_vk_commit, reg_p.burn_contract);
    BOOST_REQUIRE(h.bridge.CreditReserve(cid, 200'000));
    const Word bridge_before = h.bridge.BridgeStateRoot();

    {
      BlockRelease r1{}, r2{};
      r1.chain_id = cid;
      r1.gross = 50'000;
      r1.dest = W(0xD6);
      r1.nf = W(0xE6);
      r2.chain_id = cid;
      r2.gross = 50'000;
      r2.dest = W(0xD7);
      r2.nf = W(0xE6);
      BlockBody bb;
      bb.releases = {r1, r2};
      bb.witnesses = {MakeWitness(2, reg_p)};
      specie::node::AppendCoinbaseOutputs(bb.coinbase,
                                          specie::node::CoinbaseReward(bb.txs, bb.releases, h.height),
                                          h.owner);
      uint256 blk_hash{};
      const CommitResult rc = h.ConnectBody(bb, blk_hash, Word{});
      BOOST_CHECK_EQUAL(static_cast<int>(rc), static_cast<int>(CommitResult::BRIDGE_MISMATCH));
      BOOST_CHECK_EQUAL(h.bridge.Balance(cid), 200'000ULL);
      BOOST_CHECK(h.bridge.BridgeStateRoot() == bridge_before);
    }

    {
      BlockRelease r1{}, r2{};
      r1.chain_id = cid;
      r1.gross = 120'000;
      r1.dest = W(0xD8);
      r1.nf = W(0xE8);
      r2.chain_id = cid;
      r2.gross = 120'000;
      r2.dest = W(0xD9);
      r2.nf = W(0xE9);
      BlockBody bb;
      bb.releases = {r1, r2};
      bb.witnesses = {MakeWitness(2, reg_p)};
      specie::node::AppendCoinbaseOutputs(bb.coinbase,
                                          specie::node::CoinbaseReward(bb.txs, bb.releases, h.height),
                                          h.owner);
      uint256 blk_hash{};
      const CommitResult rc = h.ConnectBody(bb, blk_hash, Word{});
      BOOST_CHECK_EQUAL(static_cast<int>(rc), static_cast<int>(CommitResult::BRIDGE_MISMATCH));
      BOOST_CHECK_EQUAL(h.bridge.Balance(cid), 200'000ULL);
      BOOST_CHECK(h.bridge.BridgeStateRoot() == bridge_before);
    }
  }

  {
    DirectCommitHarness h("s1-polarity");
    MockReleaseVerifier verifier;
    verifier.code = 0;
    h.commit.SetReleaseVerifier(&verifier);

    BOOST_REQUIRE(h.bridge.RegisterChain(cid, reg_p.anchor_genesis));
    BOOST_REQUIRE(h.bridge.CreditReserve(cid, 300'000));

    {
      BlockRelease r{};
      r.chain_id = cid;
      r.gross = 50'000;
      r.dest = W(0xDA);
      r.nf = W(0xEA);
      BlockBody bb;
      bb.releases = {r};
      bb.witnesses = {MakeWitness(1, reg_p)};
      specie::node::AppendCoinbaseOutputs(bb.coinbase,
                                          specie::node::CoinbaseReward(bb.txs, bb.releases, h.height),
                                          h.owner);
      uint256 blk_hash{};
      const CommitResult rc = h.ConnectBody(bb, blk_hash, Word{});
      BOOST_CHECK_EQUAL(static_cast<int>(rc), static_cast<int>(CommitResult::RELEASE_VERIFY_UNAVAILABLE));
      BOOST_CHECK_EQUAL(verifier.calls.size(), 0u);
    }

    {
      Word unreg_cid = cid;
      unreg_cid[0] ^= 0x55;
      BlockRelease r{};
      r.chain_id = unreg_cid;
      r.gross = 50'000;
      r.dest = W(0xDB);
      r.nf = W(0xEB);
      BlockBody bb;
      bb.releases = {r};
      bb.witnesses = {MakeWitness(1, reg_p)};
      specie::node::AppendCoinbaseOutputs(bb.coinbase,
                                          specie::node::CoinbaseReward(bb.txs, bb.releases, h.height),
                                          h.owner);
      uint256 blk_hash{};
      const CommitResult rc = h.ConnectBody(bb, blk_hash, Word{});
      BOOST_CHECK_EQUAL(static_cast<int>(rc), static_cast<int>(CommitResult::VALUE_FAIL));
      BOOST_CHECK_EQUAL(verifier.calls.size(), 0u);
    }
  }

  {
    DirectCommitHarness h("s1-empty-proof-vk");
    MockReleaseVerifier verifier;
    verifier.code = -1;
    h.commit.SetReleaseVerifier(&verifier);
    h.commit.SetRequireReleaseVerify(true);

    BOOST_REQUIRE(h.bridge.RegisterChain(cid, reg_p.anchor_genesis));
    h.bridge.SeedRegWordsForTest(cid, reg_p.release_vk_commit, reg_p.burn_contract);
    BOOST_REQUIRE(h.bridge.CreditReserve(cid, 300'000));
    const Word bridge_before = h.bridge.BridgeStateRoot();

    for (int mode = 0; mode < 2; ++mode) {
      BlockRelease r{};
      r.chain_id = cid;
      r.gross = 50'000;
      r.dest = W(static_cast<uint8_t>(0xDC + mode));
      r.nf = W(static_cast<uint8_t>(0xEC + mode));
      ReleaseWitness w = MakeWitness(1, reg_p);
      if (mode == 0)
        w.proof.clear();
      else
        w.vk.clear();
      BlockBody bb;
      bb.releases = {r};
      bb.witnesses = {std::move(w)};
      specie::node::AppendCoinbaseOutputs(bb.coinbase,
                                          specie::node::CoinbaseReward(bb.txs, bb.releases, h.height),
                                          h.owner);
      uint256 blk_hash{};
      const CommitResult rc = h.ConnectBody(bb, blk_hash, Word{});
      BOOST_CHECK_EQUAL(static_cast<int>(rc), static_cast<int>(CommitResult::VALUE_FAIL));
      BOOST_CHECK_EQUAL(verifier.calls.size(), 0u);
      BOOST_CHECK_EQUAL(h.bridge.Balance(cid), 300'000ULL);
      BOOST_CHECK(h.bridge.BridgeStateRoot() == bridge_before);
    }
  }

  // spec: rule:bridgeposition
  {
    DirectCommitHarness h("s1-combined-k32-cap");
    MockReleaseVerifier verifier;
    verifier.code = 0;
    h.commit.SetReleaseVerifier(&verifier);

    const auto in_reg = h.SeedLiveCoin(1'000'000, 0x16);
    const auto in_lock = h.SeedLiveCoin(2'000'000, 0x17);
    const auto tx_reg = h.MakeSignedRegister(in_reg, reg_p, 0x26);
    const auto tx_lock = h.MakeSignedLock(in_lock, cid, 1'500'000, 0x27);

    auto build_combined = [&](uint32_t n_rel) {
      BlockBody bb;
      bb.txs = {tx_reg, tx_lock};
      bb.releases.reserve(n_rel);
      for (uint32_t i = 0; i < n_rel; ++i) {
        BlockRelease r{};
        r.chain_id = cid;
        r.gross = 30'000;
        r.dest = W(static_cast<uint8_t>(0x10 + i));
        r.nf = W(static_cast<uint8_t>(0x60 + i));
        bb.releases.push_back(r);
      }
      bb.witnesses = {MakeWitness(n_rel, reg_p)};
      const uint64_t cb_val = specie::node::CoinbaseReward(bb.txs, bb.releases, h.height);
      specie::node::AppendCoinbaseOutputs(bb.coinbase, cb_val, h.owner);
      return bb;
    };

    const Word bridge_before = h.bridge.BridgeStateRoot();
    {
      BlockBody over = build_combined(31);
      uint256 blk_hash{};
      const CommitResult rc = h.ConnectBody(over, blk_hash, Word{});
      BOOST_CHECK_EQUAL(static_cast<int>(rc), static_cast<int>(CommitResult::STRUCTURE_FAIL));
      BOOST_CHECK_EQUAL(verifier.calls.size(), 0u);
      BOOST_CHECK(!h.bridge.IsRegistered(cid));
      BOOST_CHECK(h.bridge.BridgeStateRoot() == bridge_before);
    }
    {
      BlockBody exact = build_combined(30);
      uint256 blk_hash{};
      const CommitResult rc = h.ConnectBody(exact, blk_hash);
      BOOST_CHECK_EQUAL(static_cast<int>(rc), static_cast<int>(CommitResult::OK));
      BOOST_CHECK_EQUAL(verifier.calls.size(), 1u);
      BOOST_CHECK_EQUAL(verifier.calls[0].b_cnt, 30u);
      BOOST_CHECK(h.bridge.IsRegistered(cid));
      BOOST_CHECK_EQUAL(h.bridge.Balance(cid), 1'500'000ULL - 30ULL * 30'000ULL);
    }
  }
}

BOOST_AUTO_TEST_CASE(template_ordering_lock_before_register_connects, *boost::unit_test::label("slow")) {
  NodeFixture f("lock-before-reg-template");
  const int cb0 = f.MintMaturedCoinbases(2);

  const auto reg_p = ValidRegParams(0x7C);
  const Word cid = specie::tx::RegParamsChainId(reg_p);

  const auto tx_lock = f.BuildLock(cb0, cid, 250'000, 0x91);
  const auto tx_reg = f.BuildRegister(cb0 + 1, reg_p, 0x92);

  {
    BlockBody bb;
    bb.txs = {tx_lock, tx_reg};
    specie::node::RecomputeFloatingChange(bb.txs,
                                          specie::consensus::BASE_FEE_GENESIS,
                                          static_cast<uint64_t>(f.node->Height()) + 1);
    BOOST_REQUIRE_EQUAL(bb.txs.size(), 2u);
    {
      LOCK(::cs_main);
      f.node->PruneUnappliableBridgeTxs(bb,
                                        specie::consensus::BASE_FEE_GENESIS,
                                        static_cast<uint64_t>(f.node->Height()) + 1);
    }
    BOOST_REQUIRE_EQUAL(bb.txs.size(), 2u);
    specie::node::MoveBridgeTxLast(bb.txs);
    BOOST_CHECK_EQUAL(bb.txs[0].version, specie::consensus::TX_VERSION_BRIDGE_REGISTER);
    BOOST_CHECK_EQUAL(bb.txs[1].version, specie::consensus::TX_VERSION_BRIDGE_LOCK);
  }

  BOOST_REQUIRE(f.node->Mempool().Accept(tx_lock) == specie::mempool::AcceptResult::ACCEPTED);
  BOOST_REQUIRE(f.node->Mempool().Accept(tx_reg) == specie::mempool::AcceptResult::ACCEPTED);
  const Word bridge_before = f.node->BridgeRoot();
  BOOST_REQUIRE(f.MineAuto());
  BOOST_CHECK_EQUAL(f.node->BridgeBalanceForTest(cid), 250'000ULL);
  BOOST_REQUIRE(f.node->DisconnectTip());
  BOOST_CHECK_EQUAL(f.node->BridgeBalanceForTest(cid), 0ULL);
  BOOST_CHECK(f.node->BridgeRoot() == bridge_before);
}

BOOST_AUTO_TEST_CASE(witness_bundle_k32_sequential_roots_and_non_s_alignment) {
  using namespace specie::consensus::fold;

  specie_core::RegistryTree reg;
  specie_core::NullifierTree nul;
  const auto reg_p = ValidRegParams(0x7D);
  const Word cid = specie::tx::RegParamsChainId(reg_p);
  const Word nf1 = W(0xB1);
  const Word nf2 = W(0xB2);

  std::vector<BridgeOpInput> ops;
  {
    BridgeOpInput o;
    o.op = BridgeOpTag::Register;
    o.chain_id = cid;
    o.anchor_state = reg_p.anchor_genesis;
    ops.push_back(o);
  }
  {
    BridgeOpInput o;
    o.op = BridgeOpTag::Lock;
    o.chain_id = cid;
    o.amount = 200'000;
    ops.push_back(o);
  }
  {
    BridgeOpInput o;
    o.op = BridgeOpTag::Release;
    o.chain_id = cid;
    o.nf = nf1;
    o.amount = 60'000;
    ops.push_back(o);
  }
  {
    BridgeOpInput o;
    o.op = BridgeOpTag::Release;
    o.chain_id = cid;
    o.nf = nf2;
    o.amount = 40'000;
    ops.push_back(o);
  }

  std::vector<BridgeWitness> b0;
  BOOST_REQUIRE(BuildBridgeWitnessSequence(reg, nul, {}, b0) == BridgeEmitStatus::Ok);
  BOOST_CHECK(b0.empty());

  std::vector<BridgeWitness> b1;
  BOOST_REQUIRE(BuildBridgeWitnessSequence(reg, nul, std::span<const BridgeOpInput>(ops.data(), 1), b1) ==
                BridgeEmitStatus::Ok);
  BOOST_REQUIRE_EQUAL(b1.size(), 1u);

  std::vector<BridgeWitness> b4;
  BOOST_REQUIRE(BuildBridgeWitnessSequence(reg, nul, ops, b4) == BridgeEmitStatus::Ok);
  BOOST_REQUIRE_EQUAL(b4.size(), 4u);

  specie_core::RegistryTree sim_reg;
  specie_core::NullifierTree sim_nul;
  const auto cid_w12 = specie::ledger::WordFromBytes(cid.data());
  const auto anc_w12 = specie::ledger::WordFromBytes(reg_p.anchor_genesis.data());

  auto hash_reg_entry = [](const RegEntry& re) -> specie_core::W12 {
    specie_core::RegistryTree::Entry e;
    e.chain_id = specie::ledger::WordFromBytes(re.chain_id.data());
    e.anchor_state = specie::ledger::WordFromBytes(re.anchor_state.data());
    e.mono = re.mono;
    e.balance = re.balance;
    e.next_index = re.next_index;
    e.next_value = specie::ledger::WordFromBytes(re.next_value.data());
    return specie_core::RegistryTree::leaf_hash(e);
  };
  auto hash_null_low = [](const NullPath& np) -> specie_core::W12 {
    specie_core::NullifierTree::Leaf l;
    l.v = specie::ledger::WordFromBytes(np.low_key.data());
    l.next_value = specie::ledger::WordFromBytes(np.low_next_value.data());
    l.next_index = np.low_next_index;
    return specie_core::NullifierTree::leaf_hash(l);
  };

  {
    const auto R0 = sim_reg.root();
    const auto& low = b4[0].reg_splice.low;
    BOOST_CHECK(FoldPath(hash_reg_entry(low.entry), static_cast<uint32_t>(low.index), low.siblings) == R0);
    BOOST_REQUIRE(sim_reg.register_chain(cid_w12, anc_w12) != 0);
  }
  {
    const auto R1 = sim_reg.root();
    const auto& rl = b4[1].reg;
    BOOST_CHECK_EQUAL(rl.entry.balance, 0ULL);
    BOOST_CHECK(FoldPath(hash_reg_entry(rl.entry), static_cast<uint32_t>(rl.index), rl.siblings) == R1);
    BOOST_REQUIRE(sim_reg.credit(cid_w12, 200'000) == specie_core::RegistryTree::Err::Ok);
  }
  {
    const auto R2 = sim_reg.root();
    const auto N2 = sim_nul.root();
    const auto& rl = b4[2].reg;
    BOOST_CHECK_EQUAL(rl.entry.balance, 200'000ULL);
    BOOST_CHECK(FoldPath(hash_reg_entry(rl.entry), static_cast<uint32_t>(rl.index), rl.siblings) == R2);
    const auto& nl = b4[2].null_splice.low;
    BOOST_CHECK(FoldPath(hash_null_low(nl), static_cast<uint32_t>(nl.low_index), nl.siblings) == N2);
    BOOST_REQUIRE(sim_reg.debit(cid_w12, 60'000) == specie_core::RegistryTree::Err::Ok);
    const auto nf1_w12 = specie::ledger::WordFromBytes(nf1.data());
    BOOST_REQUIRE(sim_nul.insert(cid_w12, nf1_w12) != 0);
  }
  {
    const auto R3 = sim_reg.root();
    const auto N3 = sim_nul.root();
    const auto& rl = b4[3].reg;
    BOOST_CHECK_EQUAL(rl.entry.balance, 140'000ULL);
    BOOST_CHECK(FoldPath(hash_reg_entry(rl.entry), static_cast<uint32_t>(rl.index), rl.siblings) == R3);
    const auto& nl = b4[3].null_splice.low;
    BOOST_CHECK(FoldPath(hash_null_low(nl), static_cast<uint32_t>(nl.low_index), nl.siblings) == N3);
  }

  for (const auto& [vec, expected_flag] :
       std::vector<std::pair<std::vector<BridgeWitness>, uint8_t>>{{b0, 0}, {b1, 1}, {b4, 2}}) {
    WitnessBundle wb;
    wb.ring_depth = 3;
    wb.ring.siblings.assign(3, Word{});
    wb.bridges = vec;
    const std::vector<uint8_t> enc = EncodeWitnessBundle(wb);
    BOOST_REQUIRE(!enc.empty());
    WitnessBundle dec;
    BOOST_REQUIRE(DecodeWitnessBundle(enc, 3, dec) == BundleDecodeStatus::Ok);
    BOOST_CHECK_EQUAL(dec.bridges.size(), vec.size());
    const std::vector<uint8_t> reenc = EncodeWitnessBundle(dec);
    BOOST_CHECK(enc == reenc);
    BOOST_REQUIRE(enc.size() > 211);
    BOOST_CHECK_EQUAL(enc[211], expected_flag);
    if (expected_flag == 2) {
      BOOST_CHECK_EQUAL(enc[212], static_cast<uint8_t>(vec.size()));
    }
  }

  {
    const sfs::path tmp = sfs::temp_directory_path() / "specie-bridge-k32-non-s";
    sfs::remove_all(tmp);
    specie::ledger::CoinState view(tmp);
    std::vector<uint8_t> seed_eff;
    const uint32_t two = 2;
    seed_eff.push_back(two & 0xFF);
    seed_eff.push_back(0);
    seed_eff.push_back(0);
    seed_eff.push_back(0);
    const Word c1 = W(0x11), c2 = W(0x22), c3 = W(0x33);
    seed_eff.push_back(0);
    seed_eff.insert(seed_eff.end(), c1.begin(), c1.end());
    seed_eff.push_back(0);
    seed_eff.insert(seed_eff.end(), c2.begin(), c2.end());
    Word r_init{};
    std::vector<uint8_t> rec;
    BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(view, seed_eff, r_init, rec));
    const specie_core::W12 root_w12 = specie::ledger::WordFromBytes(view.Root().data());

    std::vector<uint8_t> blk_eff;
    const uint32_t three = 3;
    blk_eff.push_back(three & 0xFF);
    blk_eff.push_back(0);
    blk_eff.push_back(0);
    blk_eff.push_back(0);
    blk_eff.push_back(1);
    blk_eff.insert(blk_eff.end(), c1.begin(), c1.end());
    blk_eff.push_back(0);
    blk_eff.insert(blk_eff.end(), c3.begin(), c3.end());
    blk_eff.push_back(1);
    blk_eff.insert(blk_eff.end(), c2.begin(), c2.end());

    const std::vector<uint32_t> non_s = {1u, 2u};
    std::vector<StateWitness> sw;
    BOOST_REQUIRE(BuildStateWitnesses(view, blk_eff, 1, 7, sw, {}, non_s) == EmitStatus::Ok);
    BOOST_REQUIRE_EQUAL(sw.size(), 7u);
    BOOST_CHECK(sw[0].leaf == Word{});
    BOOST_CHECK(sw[1].leaf == c1);
    BOOST_CHECK(sw[2].leaf == Word{});
    BOOST_CHECK(sw[3].leaf == Word{});
    BOOST_CHECK(sw[4].leaf == Word{});
    BOOST_CHECK(sw[5].leaf == c2);
    BOOST_CHECK(sw[6].leaf == Word{});
    for (const auto& s : sw)
      BOOST_CHECK(FoldStateWitness(s) == root_w12);
    std::error_code ec;
    sfs::remove_all(tmp, ec);
  }
}

BOOST_AUTO_TEST_CASE(block_load_and_required_base_fee_count_releases) {
  const uint64_t load_0 = specie_block_load(1, 0, 0, 0, 0, 0);
  const uint64_t load_16 = specie_block_load(1, 0, 0, 0, 0, 16);
  BOOST_CHECK_GT(load_16, load_0);

  NodeFixture f("q4b-basefee");
  f.node->SeedBridgeForTest(f.chain_id, f.params.anchor_genesis, 2'000'000);
  std::vector<BlockRelease> rels;
  for (uint8_t i = 0; i < 8; ++i) {
    BlockRelease r{};
    r.chain_id = f.chain_id;
    r.gross = 50'000;
    r.dest = W(static_cast<uint8_t>(0xD0 + i));
    r.nf = W(static_cast<uint8_t>(0xE0 + i));
    rels.push_back(r);
  }
  auto blk = f.node->AssembleTemplateBlockBytesWithReleases(f.owner, rels, {MakeWitness(8, f.params)});
  BOOST_REQUIRE(blk.has_value());
  GrindTemplate(*blk);
  BOOST_REQUIRE_EQUAL(static_cast<int>(f.node->SubmitBlock(*blk)), static_cast<int>(O::CONNECTED));

  bool io_err = false;
  uint64_t next_fee = 0;
  {
    LOCK(::cs_main);
    const ::CBlockIndex* tip = f.node->Chainstate().GetTip();
    BOOST_REQUIRE(tip != nullptr);
    next_fee = f.node->RequiredBaseFeeForTest(tip, 100, &io_err);
  }
  BOOST_CHECK(!io_err);
  BOOST_CHECK_GT(next_fee, static_cast<uint64_t>(specie::consensus::BASE_FEE_GENESIS));
}

BOOST_AUTO_TEST_CASE(duplicate_nf_across_two_m_slots_different_idx_rejected, *boost::unit_test::label("slow")) {
  const auto p = ValidRegParams(0x5A);
  const Word cid = specie::tx::RegParamsChainId(p);

  auto make_two_m_body = [&](DirectCommitHarness& h, const Word& nf0, const Word& nf1) -> BlockBody {
    BlockRelease rel0{}, rel1{};
    rel0.chain_id = cid;
    rel0.gross = 50'000;
    rel0.dest = W(0xD1);
    rel0.nf = nf0;
    rel1.chain_id = cid;
    rel1.gross = 50'000;
    rel1.dest = W(0xD2);
    rel1.nf = nf1;

    BlockBody bb;
    bb.releases = {rel0, rel1};
    bb.witnesses = {MakeWitness(1, p), MakeWitness(1, p)};
    specie::node::AppendCoinbaseOutputs(bb.coinbase,
                                        specie::node::CoinbaseReward(bb.txs, bb.releases, h.height),
                                        h.owner);
    BOOST_REQUIRE(specie::chainstate::AssignPlacement(bb, h.eng, 0, h.height));
    BOOST_REQUIRE_NE(bb.releases[0].index, bb.releases[1].index);
    return bb;
  };

  {
    DirectCommitHarness h("dup-nf-cross-m-pos");
    BOOST_REQUIRE(h.bridge.RegisterChain(cid, p.anchor_genesis));
    h.bridge.SeedRegWordsForTest(cid, p.release_vk_commit, p.burn_contract);
    BOOST_REQUIRE(h.bridge.CreditReserve(cid, 1'000'000));

    BlockBody bb = make_two_m_body(h, W(0xC1), W(0xC2));
    uint256 blk_hash{};
    const CommitResult rc = h.ConnectBody(bb, blk_hash, std::nullopt, true);
    BOOST_REQUIRE_EQUAL(static_cast<int>(rc), static_cast<int>(CommitResult::OK));
    BOOST_CHECK_EQUAL(h.bridge.Balance(cid), 900'000ULL);
    BOOST_CHECK(h.bridge.IsNullifierSpent(cid, W(0xC1)));
    BOOST_CHECK(h.bridge.IsNullifierSpent(cid, W(0xC2)));
  }

  {
    DirectCommitHarness h("dup-nf-cross-m-neg");
    BOOST_REQUIRE(h.bridge.RegisterChain(cid, p.anchor_genesis));
    h.bridge.SeedRegWordsForTest(cid, p.release_vk_commit, p.burn_contract);
    BOOST_REQUIRE(h.bridge.CreditReserve(cid, 1'000'000));
    const Word root_before = h.bridge.BridgeStateRoot();

    const Word shared_nf = W(0xCC);
    BlockBody bb = make_two_m_body(h, shared_nf, shared_nf);

    auto scratch = h.bridge.ProjectionScratch();
    const auto apply_err =
        scratch.ApplyBlock(bb, specie::chainstate::BridgeState::BurnedFeeAt(h.base_fee, h.height), h.height);
    BOOST_CHECK_EQUAL(static_cast<int>(apply_err),
                      static_cast<int>(specie::chainstate::BridgeState::ApplyError::ReplayedNullifier));

    uint256 blk_hash{};
    const CommitResult rc = h.ConnectBody(bb, blk_hash, std::nullopt, true);
    BOOST_CHECK_EQUAL(static_cast<int>(rc), static_cast<int>(CommitResult::BRIDGE_MISMATCH));
    BOOST_CHECK_EQUAL(h.bridge.Balance(cid), 1'000'000ULL);
    BOOST_CHECK(h.bridge.BridgeStateRoot() == root_before);
    BOOST_CHECK(!h.bridge.IsNullifierSpent(cid, shared_nf));
  }
}

namespace {

std::vector<uint8_t> EncodeWitnessForTest(const ReleaseWitness& w) {
  std::vector<uint8_t> b;
  auto put32 = [&](uint32_t v) {
    for (int i = 0; i < 4; ++i)
      b.push_back(static_cast<uint8_t>(v >> (8 * i)));
  };
  put32(w.b_cnt);
  put32(static_cast<uint32_t>(w.proof.size()));
  b.insert(b.end(), w.proof.begin(), w.proof.end());
  put32(static_cast<uint32_t>(w.vk.size()));
  b.insert(b.end(), w.vk.begin(), w.vk.end());
  for (const auto& p : w.params)
    b.insert(b.end(), p.begin(), p.end());
  return b;
}

BlockBody ReleaseOnlyBody(DirectCommitHarness& h,
                          const Word& cid,
                          uint32_t n_rel,
                          const std::vector<uint32_t>& b_cnts,
                          const SpecieTransaction::RegParams& p,
                          uint8_t nf_base) {
  BlockBody bb;
  for (uint32_t i = 0; i < n_rel; ++i) {
    BlockRelease r{};
    r.chain_id = cid;
    r.gross = 30'000;
    r.dest = W(static_cast<uint8_t>(0x10 + i));
    r.nf = W(static_cast<uint8_t>(nf_base + i));
    bb.releases.push_back(r);
  }
  for (uint32_t c : b_cnts)
    bb.witnesses.push_back(MakeWitness(c, p));
  specie::node::AppendCoinbaseOutputs(bb.coinbase,
                                      specie::node::CoinbaseReward(bb.txs, bb.releases, h.height),
                                      h.owner);
  return bb;
}

}

BOOST_AUTO_TEST_CASE(release_only_k_and_m_boundaries_at_connect, *boost::unit_test::label("slow")) {
  constexpr uint32_t K = static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS);
  constexpr uint32_t M = static_cast<uint32_t>(specie::consensus::MAX_RELEASE_BATCHES);
  BOOST_REQUIRE_EQUAL(K, 32u);
  BOOST_REQUIRE_EQUAL(M, 4u);
  const auto reg_p = ValidRegParams(0x7E);
  const Word cid = specie::tx::RegParamsChainId(reg_p);

  auto setup = [&](DirectCommitHarness& h) {
    BOOST_REQUIRE(h.bridge.RegisterChain(cid, reg_p.anchor_genesis));
    h.bridge.SeedRegWordsForTest(cid, reg_p.release_vk_commit, reg_p.burn_contract);
    BOOST_REQUIRE(h.bridge.CreditReserve(cid, 5'000'000));
  };

  {
    DirectCommitHarness h("rel-only-k");
    MockReleaseVerifier verifier;
    verifier.code = 0;
    h.commit.SetReleaseVerifier(&verifier);
    setup(h);
    const Word root_before = h.bridge.BridgeStateRoot();

    BlockBody over = ReleaseOnlyBody(h, cid, K + 1, {K, 1}, reg_p, 0x40);
    BlockBody parsed;
    BOOST_CHECK_MESSAGE(!specie::tx::DeserializeBlockBody(specie::tx::SerializeBlockBody(over), parsed),
                        "a body with K+1 releases does not parse");
    BOOST_CHECK(specie::chainstate::PrescreenBody(over, h.height) == specie::chainstate::Prescreen::BridgeOps);
    uint256 blk_hash{};
    const CommitResult rc_over = h.ConnectBody(over, blk_hash, Word{});
    BOOST_CHECK_EQUAL(static_cast<int>(rc_over), static_cast<int>(CommitResult::STRUCTURE_FAIL));
    BOOST_CHECK_EQUAL(verifier.calls.size(), 0u);
    BOOST_CHECK_EQUAL(h.bridge.Balance(cid), 5'000'000ULL);
    BOOST_CHECK(h.bridge.BridgeStateRoot() == root_before);

    BlockBody exact = ReleaseOnlyBody(h, cid, K, {K}, reg_p, 0x40);
    BOOST_CHECK(specie::chainstate::PrescreenBody(exact, h.height) == specie::chainstate::Prescreen::Ok);
    const CommitResult rc_exact = h.ConnectBody(exact, blk_hash);
    BOOST_CHECK_EQUAL(static_cast<int>(rc_exact), static_cast<int>(CommitResult::OK));
    BOOST_REQUIRE_EQUAL(verifier.calls.size(), 1u);
    BOOST_CHECK_EQUAL(verifier.calls[0].b_cnt, K);
    BOOST_CHECK_EQUAL(h.bridge.Balance(cid), 5'000'000ULL - uint64_t{K} * 30'000ULL);
  }

  {
    DirectCommitHarness h("rel-only-m");
    MockReleaseVerifier verifier;
    verifier.code = 0;
    h.commit.SetReleaseVerifier(&verifier);
    setup(h);
    const Word root_before = h.bridge.BridgeStateRoot();

    BlockBody over = ReleaseOnlyBody(h, cid, M + 1, {1, 1, 1, 2}, reg_p, 0x50);
    std::vector<uint8_t> raw = specie::tx::SerializeBlockBody(over);
    size_t tail = 0;
    for (const auto& w : over.witnesses)
      tail += EncodeWitnessForTest(w).size();
    BOOST_REQUIRE(raw.size() > tail + 4);
    raw.resize(raw.size() - tail - 4);
    over.witnesses.assign(M + 1, MakeWitness(1, reg_p));
    for (int i = 0; i < 4; ++i)
      raw.push_back(static_cast<uint8_t>((M + 1) >> (8 * i)));
    for (const auto& w : over.witnesses) {
      const auto enc = EncodeWitnessForTest(w);
      raw.insert(raw.end(), enc.begin(), enc.end());
    }
    BlockBody parsed;
    BOOST_CHECK_MESSAGE(!specie::tx::DeserializeBlockBody(raw, parsed),
                        "a body with M+1 batch witnesses does not parse");

    auto direct = h.bridge.ProjectionScratch();
    BOOST_CHECK_EQUAL(
        static_cast<int>(direct.ApplyBlock(over,
                                           specie::chainstate::BridgeState::BurnedFeeAt(h.base_fee, h.height),
                                           h.height,
                                           &verifier,
                                           true)),
        static_cast<int>(specie::chainstate::BridgeState::ApplyError::BadReleaseProof));
    BOOST_CHECK_EQUAL(verifier.calls.size(), 0u);

    uint256 blk_hash{};
    const CommitResult rc_over = h.ConnectBody(over, blk_hash, Word{}, false, &raw);
    BOOST_CHECK_EQUAL(static_cast<int>(rc_over), static_cast<int>(CommitResult::STRUCTURE_FAIL));
    BOOST_CHECK_EQUAL(verifier.calls.size(), 0u);
    BOOST_CHECK_EQUAL(h.bridge.Balance(cid), 5'000'000ULL);
    BOOST_CHECK(h.bridge.BridgeStateRoot() == root_before);

    BlockBody exact = ReleaseOnlyBody(h, cid, M, {1, 1, 1, 1}, reg_p, 0x50);
    const CommitResult rc_exact = h.ConnectBody(exact, blk_hash);
    BOOST_CHECK_EQUAL(static_cast<int>(rc_exact), static_cast<int>(CommitResult::OK));
    BOOST_CHECK_EQUAL(verifier.calls.size(), static_cast<size_t>(M));
    BOOST_CHECK_EQUAL(h.bridge.Balance(cid), 5'000'000ULL - uint64_t{M} * 30'000ULL);
  }

  {
    DirectCommitHarness h("rel-only-shape");
    MockReleaseVerifier verifier;
    verifier.code = 0;
    setup(h);
    const auto fee = specie::chainstate::BridgeState::BurnedFeeAt(h.base_fee, h.height);
    using AE = specie::chainstate::BridgeState::ApplyError;

    BlockBody zero_cnt = ReleaseOnlyBody(h, cid, 2, {2, 0}, reg_p, 0x60);
    BlockBody short_cover = ReleaseOnlyBody(h, cid, 3, {2}, reg_p, 0x60);
    BlockBody over_cnt = ReleaseOnlyBody(h, cid, K + 1, {K + 1}, reg_p, 0x40);
    BlockBody no_witness = ReleaseOnlyBody(h, cid, 1, {}, reg_p, 0x60);
    for (const auto* bb : {&zero_cnt, &short_cover, &over_cnt, &no_witness}) {
      auto scratch = h.bridge.ProjectionScratch();
      BOOST_CHECK_EQUAL(static_cast<int>(scratch.ApplyBlock(*bb, fee, h.height, &verifier, true)),
                        static_cast<int>(AE::BadReleaseProof));
    }
    BOOST_CHECK_EQUAL(verifier.calls.size(), 0u);

    auto ok_scratch = h.bridge.ProjectionScratch();
    BlockBody exact_cnt = ReleaseOnlyBody(h, cid, 2, {2}, reg_p, 0x60);
    BOOST_CHECK_EQUAL(static_cast<int>(ok_scratch.ApplyBlock(exact_cnt, fee, h.height, &verifier, true)),
                      static_cast<int>(AE::Ok));
    BOOST_CHECK_EQUAL(verifier.calls.size(), 1u);
  }

  {
    DirectCommitHarness h("rel-only-mixed-cid");
    MockReleaseVerifier verifier;
    verifier.code = 0;
    h.commit.SetReleaseVerifier(&verifier);
    setup(h);
    const auto reg_q = ValidRegParams(0x7F);
    const Word cid_q = specie::tx::RegParamsChainId(reg_q);
    BOOST_REQUIRE(h.bridge.RegisterChain(cid_q, reg_q.anchor_genesis));
    h.bridge.SeedRegWordsForTest(cid_q, reg_q.release_vk_commit, reg_q.burn_contract);
    BOOST_REQUIRE(h.bridge.CreditReserve(cid_q, 5'000'000));
    const Word root_before = h.bridge.BridgeStateRoot();

    BlockBody mixed = ReleaseOnlyBody(h, cid, 2, {2}, reg_p, 0x70);
    mixed.releases[1].chain_id = cid_q;
    uint256 blk_hash{};
    const CommitResult rc = h.ConnectBody(mixed, blk_hash, Word{});
    BOOST_CHECK_EQUAL(static_cast<int>(rc), static_cast<int>(CommitResult::VALUE_FAIL));
    BOOST_CHECK_EQUAL(verifier.calls.size(), 0u);
    BOOST_CHECK_EQUAL(h.bridge.Balance(cid), 5'000'000ULL);
    BOOST_CHECK_EQUAL(h.bridge.Balance(cid_q), 5'000'000ULL);
    BOOST_CHECK(h.bridge.BridgeStateRoot() == root_before);

    BlockBody split = ReleaseOnlyBody(h, cid, 2, {1, 1}, reg_p, 0x70);
    split.releases[1].chain_id = cid_q;
    const CommitResult rc_split = h.ConnectBody(split, blk_hash);
    BOOST_CHECK_EQUAL(static_cast<int>(rc_split), static_cast<int>(CommitResult::OK));
    BOOST_CHECK_EQUAL(verifier.calls.size(), 2u);
    BOOST_CHECK_EQUAL(h.bridge.Balance(cid), 5'000'000ULL - 30'000ULL);
    BOOST_CHECK_EQUAL(h.bridge.Balance(cid_q), 5'000'000ULL - 30'000ULL);
  }
}

BOOST_AUTO_TEST_SUITE_END()
