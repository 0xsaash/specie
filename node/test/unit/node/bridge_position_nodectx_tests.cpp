// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests bridge-operation position rules through a full node context.
// Checks that a block whose bridge operation is not last is rejected on receipt and its header
// marked invalid before the parent body arrives, and that durable reconstruction rejects such a
// block before anything is committed, leaving the bridge state unchanged. Receipt also rejects a
// bridge tx followed by an ordinary tx even when the last tx is a bridge tx, and a body with K+1
// bridge ops (K = MAX_BRIDGE_PROOFS), while K ops are stored.

#include <node/node_context.hpp>
#include <chainstate/block.hpp>
#include <chainstate/block_submit_outcome.h>
#include <chainstate/block_transition.hpp>
#include <chainstate/body_store.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/chainstate_manager.hpp>
#include <chainstate/coin_state_commit_sink_graft.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/validation.hpp>
#include <consensus/consensus_constants.h>
#include <ledger/payload_root.hpp>
#include <ledger/i_coin_state.hpp>
#include <mempool/mempool.hpp>
#include <storage/block_db.hpp>
#include <specie/wallet/specie_wallet.h>
#include <tx/transaction.hpp>
#include <chain.h>
#include <kernel/cs_main.h>
#include <sync.h>
#include <univalue.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <memory>
#include <span>
#include <string>
#include <vector>

namespace specie::node {
struct BridgePositionTestAccess {
  static chainstate::CoinStateCommitSink& Sink(NodeContext& node) { return *node.m_sink; }
  static ledger::Word Root(NodeContext& node) { return node.m_state->Root(); }
  static ledger::Word Project(NodeContext& node, const std::vector<chainstate::TransitionOp>& ops) {
    ledger::PlacedBlock block;
    BOOST_REQUIRE(chainstate::BuildPlacedBlock(ops, block));
    ledger::Word root{}, restored{};
    const auto before = node.m_state->Root();
    std::vector<uint8_t> undo;
    BOOST_REQUIRE(node.m_state->ApplyPlaced(block, root, undo) == ledger::CoinStateStatus::OK);
    BOOST_REQUIRE(node.m_state->RevertPlaced(undo, restored) == ledger::CoinStateStatus::OK);
    BOOST_REQUIRE(restored == before);
    return root;
  }
  static chainstate::PayloadOutcome Reconstruct(NodeContext& node, const CBlockIndex& index) {
    std::vector<uint8_t> body, effects;
    return node.ReconstructConnectPayload(index, body, effects);
  }
  static std::vector<tx::Word> Matured(NodeContext& node,
                                       const CBlockIndex* parent,
                                       uint64_t height,
                                       const tx::BlockBody& body,
                                       uint384& ring) {
    std::vector<tx::Word> coinbase, matured;
    for (size_t j = 0; j < body.coinbase.size(); ++j) {
      tx::Word commitment{};
      BOOST_REQUIRE(tx::CoinbaseCommitment(height, j, body.coinbase[j].amount, body.coinbase[j].owner, commitment));
      coinbase.push_back(commitment);
    }
    BOOST_REQUIRE(node.ComputeRingTransition(parent, height, coinbase, matured, ring));
    return matured;
  }
};
}

namespace {
namespace fs = std::filesystem;
using specie::node::NodeContext;
using Access = specie::node::BridgePositionTestAccess;
using specie::tx::Word;
using specie::tx::SpecieTransaction;
using O = specie::chainstate::BlockSubmitOutcome;
using PO = specie::chainstate::PayloadOutcome;
using Result = specie::chainstate::IStateCommitSink::Result;

Word W(uint8_t value) {
  Word word{};
  word[0] = value;
  return word;
}

struct Fixture {
  fs::path dir;
  std::unique_ptr<NodeContext> node;
  explicit Fixture(const char* tag) : dir(fs::temp_directory_path() / tag) {
    fs::remove_all(dir);
    node = NodeContext::Create("regtest", dir);
    BOOST_REQUIRE(node->Startup());
    node->SetAggproofEnforce(false);
  }
  ~Fixture() {
    node.reset();
    fs::remove_all(dir);
  }
};

void Grind(CBlockHeader& header) {
  const auto params = specie::chainstate::ChainParams::CreateRegTest();
  uint256 hash;
  for (uint64_t nonce = 0; nonce <= UINT32_MAX; ++nonce) {
    header.nNonce = static_cast<uint32_t>(nonce);
    if (specie::consensus::CheckProofOfWork(header,
                                            header.nBits,
                                            *params,
                                            specie::crypto::POWVerifyMode::MINING,
                                            &hash))
      return;
  }
  BOOST_FAIL("regtest proof of work not found");
}

std::vector<uint8_t> Wire(CBlockHeader header, const specie::tx::BlockBody& body) {
  const auto root = specie::ledger::ComputePayloadRoot(body);
  std::memcpy(header.payloadRoot.begin(), root.data(), root.size());
  Grind(header);
  const auto encoded = header.Serialize();
  std::vector<uint8_t> bytes(encoded.begin(), encoded.end());
  const auto payload = specie::tx::SerializeBlockBody(body);
  bytes.insert(bytes.end(), payload.begin(), payload.end());
  return bytes;
}

CBlockHeader Header(const std::vector<uint8_t>& bytes) {
  CBlockHeader header;
  BOOST_REQUIRE(header.Deserialize(bytes.data(), CBlockHeader::HEADER_SIZE));
  return header;
}

CBlockIndex* IndexHeader(NodeContext& node, const CBlockHeader& header) {
  specie::validation::ValidationState state;
  auto* index = node.Chainstate().AcceptBlockHeader(header, state);
  BOOST_REQUIRE(index);
  BOOST_REQUIRE(!(index->nStatus & BLOCK_FAILED_VALID));
  return index;
}

void Mine(NodeContext& node, const Word& owner) {
  auto bytes = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(bytes);
  auto header = Header(*bytes);
  Grind(header);
  const auto encoded = header.Serialize();
  std::copy(encoded.begin(), encoded.end(), bytes->begin());
  BOOST_REQUIRE(node.SubmitBlock(*bytes) == O::CONNECTED);
}

SpecieTransaction::RegParams RegistrationParams() {
  std::ifstream file("conformance/tx_kats.json");
  BOOST_REQUIRE(file.good());
  const std::string contents((std::istreambuf_iterator<char>(file)), {});
  UniValue json;
  BOOST_REQUIRE(json.read(contents));
  const auto& vectors = json["vectors"];
  for (size_t i = 0; i < vectors.size(); ++i) {
    if (vectors[i]["name"].get_str() != "bridge_register_1in1out")
      continue;
    const auto hex = vectors[i]["serialized_hex"].get_str();
    std::vector<uint8_t> bytes;
    for (size_t j = 0; j < hex.size(); j += 2)
      bytes.push_back(static_cast<uint8_t>(std::stoul(hex.substr(j, 2), nullptr, 16)));
    SpecieTransaction tx;
    BOOST_REQUIRE(specie::tx::Deserialize(bytes, tx));
    return tx.reg_params;
  }
  BOOST_FAIL("registration parameters missing");
  return {};
}

void Sign(SpecieTransaction& tx, void* signer) {
  Word digest{};
  BOOST_REQUIRE(specie::tx::Txid(tx, 3, 0, digest));
  size_t size = 0;
  BOOST_REQUIRE_EQUAL(specie_xmss_sign(signer, digest.data(), nullptr, &size), 1);
  BOOST_REQUIRE(size > 0);
  tx.inputs[0].sig.resize(size);
  BOOST_REQUIRE_EQUAL(specie_xmss_sign(signer, digest.data(), tx.inputs[0].sig.data(), &size), 1);
  tx.inputs[0].sig.resize(size);
}

std::vector<uint8_t> SignedTemplate(NodeContext& node, uint8_t version) {
  std::array<uint8_t, 48> seed{};
  seed[0] = version;
  Word owner{};
  void* handle = nullptr;
  BOOST_REQUIRE_EQUAL(specie_xmss_keygen(seed.data(), owner.data(), &handle), 1);
  const std::unique_ptr<void, decltype(&specie_xmss_free)> signer(handle, specie_xmss_free);
  node.SetMiningOwner(owner);
  for (int i = 0; i < 9; ++i)
    Mine(node, owner);
  node.SeedBridgeForTest(W(0x33), W(0x90), 2'000'000);
  Mine(node, owner);
  for (uint64_t i = 1; i <= 2; ++i) {
    SpecieTransaction tx;
    tx.version = i == 1 ? 1 : version;
    tx.expiry_height = 1'000'000;
    tx.inputs.push_back({});
    tx.inputs[0].amount = specie::tx::Emission(i);
    tx.inputs[0].owner = owner;
    tx.inputs[0].salt = specie::tx::CoinbaseSalt(i, 0);
    tx.fee_max = tx.inputs[0].amount / 2;
    tx.outputs.push_back({0, W(0x40), W(static_cast<uint8_t>(i))});
    if (tx.version == 2) {
      tx.chain_id = W(0x33);
      tx.a_lock = 250'000;
      tx.dest = W(0x60);
      tx.nonce = W(0x61);
    } else if (tx.version == 3) {
      tx.reg_params = RegistrationParams();
      tx.reg_params.anchor_genesis = W(0x72);
    }
    Sign(tx, signer.get());
    BOOST_REQUIRE(node.Mempool().Accept(tx) == specie::mempool::AcceptResult::ACCEPTED);
  }
  auto bytes = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(bytes);
  return *bytes;
}
}

BOOST_AUTO_TEST_SUITE(bridge_position_nodectx)

BOOST_AUTO_TEST_CASE(receipt_rejects_and_marks_header_before_parent_body_arrives) {
  Fixture fixture("specie-bridge-position-receipt");
  auto& node = *fixture.node;
  auto parent_bytes = node.AssembleTemplateBlockBytes(W(0x11));
  BOOST_REQUIRE(parent_bytes);
  auto parent_header = Header(*parent_bytes);
  Grind(parent_header);
  LOCK(::cs_main);
  auto* parent = IndexHeader(node, parent_header);
  BOOST_REQUIRE(!parent->HaveNumChainTxs());
  BOOST_REQUIRE(!(parent->nStatus & BLOCK_HAVE_DATA));

  for (uint8_t version : {2, 3}) {
    BOOST_TEST_CONTEXT("bridge version " << unsigned(version)) {
      specie::tx::BlockBody body;
      body.coinbase.push_back({specie::tx::Emission(2), W(0x11)});
      SpecieTransaction ordinary, bridge;
      bridge.version = version;
      bridge.outputs.push_back({1000, W(0x40), W(0x41)});
      body.txs = {bridge, ordinary};
      auto header = parent_header;
      header.hashPrevBlock = parent_header.GetHash();
      ++header.nTime;
      auto bad = Wire(header, body);
      auto* bad_index = IndexHeader(node, Header(bad));
      BOOST_CHECK(node.SubmitBlock(bad) == O::INVALID);
      BOOST_CHECK(bad_index->nStatus & BLOCK_FAILED_VALID);
      BOOST_CHECK(!(bad_index->nStatus & BLOCK_HAVE_DATA));

      std::reverse(body.txs.begin(), body.txs.end());
      auto good = Wire(header, body);
      auto* good_index = IndexHeader(node, Header(good));
      BOOST_CHECK(node.SubmitBlock(good) == O::STORED);
      BOOST_CHECK(!(good_index->nStatus & BLOCK_FAILED_VALID));
      BOOST_CHECK(good_index->nStatus & BLOCK_HAVE_DATA);
      BOOST_CHECK_EQUAL(node.Height(), 0);
      BOOST_CHECK(!node.HadFatalError());
    }
  }
}

BOOST_AUTO_TEST_CASE(receipt_rejects_a_non_tail_bridge_tx_and_k_plus_one_bridge_ops) {
  Fixture fixture("specie-bridge-position-receipt-k");
  auto& node = *fixture.node;
  auto parent_bytes = node.AssembleTemplateBlockBytes(W(0x11));
  BOOST_REQUIRE(parent_bytes);
  auto parent_header = Header(*parent_bytes);
  Grind(parent_header);
  LOCK(::cs_main);
  auto* parent = IndexHeader(node, parent_header);
  BOOST_REQUIRE(!(parent->nStatus & BLOCK_HAVE_DATA));

  uint32_t bump = 0;
  auto submit = [&](const std::vector<SpecieTransaction>& txs) {
    specie::tx::BlockBody body;
    body.coinbase.push_back({specie::tx::Emission(2), W(0x11)});
    body.txs = txs;
    auto header = parent_header;
    header.hashPrevBlock = parent_header.GetHash();
    header.nTime += ++bump;
    auto bytes = Wire(header, body);
    auto* index = IndexHeader(node, Header(bytes));
    const O out = node.SubmitBlock(bytes);
    return std::make_pair(out, index);
  };

  SpecieTransaction ordinary, lock, reg;
  lock.version = 2;
  lock.outputs.push_back({1000, W(0x40), W(0x41)});
  reg.version = 3;
  reg.outputs.push_back({1000, W(0x42), W(0x43)});

  {
    const auto [out, index] = submit({lock, ordinary, reg});
    BOOST_CHECK(out == O::INVALID);
    BOOST_CHECK(index->nStatus & BLOCK_FAILED_VALID);
  }
  {
    const auto [out, index] = submit({ordinary, lock, reg});
    BOOST_CHECK(out == O::STORED);
    BOOST_CHECK(!(index->nStatus & BLOCK_FAILED_VALID));
  }

  const size_t K = static_cast<size_t>(specie::consensus::MAX_BRIDGE_PROOFS);
  {
    std::vector<SpecieTransaction> txs(K + 1, lock);
    txs.back() = reg;
    const auto [out, index] = submit(txs);
    BOOST_CHECK_MESSAGE(out == O::INVALID, "K+1 bridge ops are refused at receipt");
    BOOST_CHECK(index->nStatus & BLOCK_FAILED_VALID);
    BOOST_CHECK(!(index->nStatus & BLOCK_HAVE_DATA));
  }
  {
    std::vector<SpecieTransaction> txs(K, lock);
    txs.back() = reg;
    const auto [out, index] = submit(txs);
    BOOST_CHECK_MESSAGE(out == O::STORED, "exactly K bridge ops are stored");
    BOOST_CHECK(!(index->nStatus & BLOCK_FAILED_VALID));
    BOOST_CHECK(index->nStatus & BLOCK_HAVE_DATA);
  }
  BOOST_CHECK_EQUAL(node.Height(), 0);
  BOOST_CHECK(!node.HadFatalError());
}

BOOST_AUTO_TEST_CASE(durable_reconstruction_rejects_nonlast_bridge_before_commit, *boost::unit_test::label("slow")) {
  for (uint8_t version : {2, 3}) {
    BOOST_TEST_CONTEXT("bridge version " << unsigned(version)) {
      Fixture fixture("specie-bridge-position-reconnect");
      auto& node = *fixture.node;
      const auto good_bytes = SignedTemplate(node, version);
      const auto good_header = Header(good_bytes);
      specie::tx::BlockBody body;
      BOOST_REQUIRE(specie::tx::DeserializeBlockBody(std::span(good_bytes).subspan(CBlockHeader::HEADER_SIZE), body));
      BOOST_REQUIRE_EQUAL(body.txs.size(), 2);
      BOOST_REQUIRE_EQUAL(body.txs.back().version, version);

      auto bad_header = good_header;
      LOCK(::cs_main);
      auto* parent = node.Chainstate().LookupBlockIndex(node.Chainstate().GetTip()->GetBlockHash());
      const uint64_t height = parent->nHeight + 1;
      uint384 ring;
      const auto matured = Access::Matured(node, parent, height, body, ring);
      BOOST_REQUIRE(ring == good_header.ringRoot);
      std::reverse(body.txs.begin(), body.txs.end());
      std::vector<specie::chainstate::TransitionOp> ops;
      BOOST_REQUIRE(specie::chainstate::BuildBlockOps(matured, body, height, ops));
      const auto state = Access::Project(node, ops);
      BOOST_REQUIRE(std::memcmp(state.data(), good_header.stateRoot.begin(), state.size()) == 0);
      const auto exec = specie::chainstate::ComputeExecutionRoot(ops, height);
      std::memcpy(bad_header.executionRoot.begin(), exec.data(), exec.size());
      const auto bridge = node.ProjectedBridgeRoot(body, bad_header.baseFee, height);
      BOOST_REQUIRE(bridge);
      std::memcpy(bad_header.bridgeRoot.begin(), bridge->data(), bridge->size());
      const auto bad_bytes = Wire(bad_header, body);
      bad_header = Header(bad_bytes);
      const uint256 bad_hash = bad_header.GetHash();
      CBlockIndex index(bad_header);
      index.phashBlock = &bad_hash;
      index.pprev = const_cast<CBlockIndex*>(parent);
      index.nHeight = height;
      const auto pos = node.Bodies().WriteBody(specie::tx::SerializeBlockBody(body));
      BOOST_REQUIRE(!pos.IsNull());
      index.nFile = pos.nFile;
      index.nDataPos = pos.nPos;
      index.nStatus |= BLOCK_HAVE_DATA;
      auto& sink = Access::Sink(node);
      BOOST_REQUIRE_EQUAL(sink.PendingPayloadCount(), 0);
      const auto before = Access::Root(node);
      specie::storage::TipPointer tip_before{}, tip_after{};
      BOOST_REQUIRE(node.Db().ReadTip(tip_before));
      const auto balance = node.BridgeBalanceForTest(W(0x33));
      const auto bridge_before = node.BridgeRoot();

      BOOST_CHECK(Access::Reconstruct(node, index) == PO::Mismatch);
      BOOST_CHECK(sink.OnConnect(index) == Result::BODY_MISMATCH);
      BOOST_CHECK(sink.LastPayloadOutcome() == PO::Mismatch);
      BOOST_CHECK(Access::Root(node) == before);
      BOOST_REQUIRE(node.Db().ReadTip(tip_after));
      BOOST_CHECK(tip_before.hash == tip_after.hash && tip_before.height == tip_after.height &&
                  tip_before.root == tip_after.root);
      BOOST_CHECK_EQUAL(node.BridgeBalanceForTest(W(0x33)), balance);
      BOOST_CHECK(node.BridgeRoot() == bridge_before);
      BOOST_CHECK(!(index.nStatus & BLOCK_FAILED_VALID));
      BOOST_CHECK(!node.HadFatalError());

      auto good = Header(good_bytes);
      Grind(good);
      auto legal_bytes = good_bytes;
      const auto encoded = good.Serialize();
      std::copy(encoded.begin(), encoded.end(), legal_bytes.begin());
      BOOST_REQUIRE(node.SubmitBlock(legal_bytes) == O::CONNECTED);
      const uint256 good_hash = good.GetHash();
      const auto connected_root = Access::Root(node);
      BOOST_REQUIRE(node.InvalidateBlock(good_hash));
      BOOST_REQUIRE_EQUAL(node.Height(), height - 1);
      BOOST_REQUIRE_EQUAL(sink.PendingPayloadCount(), 0);
      auto* good_index = node.Chainstate().LookupBlockIndex(good_hash);
      BOOST_REQUIRE(good_index && (good_index->nStatus & BLOCK_HAVE_DATA));
      BOOST_CHECK(Access::Reconstruct(node, *good_index) == PO::Ok);
      BOOST_REQUIRE(node.ReconsiderBlock(good_hash));
      BOOST_CHECK_EQUAL(node.Height(), height);
      BOOST_CHECK(sink.LastPayloadOutcome() == PO::Ok);
      BOOST_CHECK(Access::Root(node) == connected_root);
      BOOST_CHECK(!node.HadFatalError());
    }
  }
}

BOOST_AUTO_TEST_SUITE_END()
