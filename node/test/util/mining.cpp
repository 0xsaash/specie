// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Minimal interfaces::Mining implementation for the vendored peerman tests, its only consumer.
// Only createNewBlock() and BlockTemplate::getBlock() are real, backed by
// NodeContext::AssembleTemplateBlockBytes on the regtest template-to-connect path; the rest throw.
// createNewBlock grinds a valid proof of work into the template before returning it.
// This is test infrastructure, not the node's production mining path.
// The file also defines a stub CheckProofOfWork that always returns true.

#include <interfaces/mining.h>
#include <pow.h>

#include <chainstate/block.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/chainparams.hpp>
#include <node/context.h>
#include <node/node_context.hpp>
#include <primitives/block.h>
#include <tx/transaction.hpp>
#include <validation.h>

#include <memory>
#include <stdexcept>

namespace {
using interfaces::BlockTemplate;
using interfaces::Mining;

[[noreturn]] void Unimplemented(const char* what) {
  throw std::logic_error(std::string{"SpecieMining: "} + what + " not implemented (test stub)");
}

struct SpecieBlockTemplate final : BlockTemplate {
  std::vector<uint8_t> m_bytes;
  explicit SpecieBlockTemplate(std::vector<uint8_t> bytes) : m_bytes(std::move(bytes)) {}

  CBlockHeader getBlockHeader() override {
    CBlockHeader h;
    h.Deserialize(m_bytes.data(), CBlockHeader::HEADER_SIZE);
    return h;
  }
  CBlock getBlock() override {
    CBlock block;
    static_cast<CBlockHeader&>(block).Deserialize(m_bytes.data(), CBlockHeader::HEADER_SIZE);
    block.m_specie_body.assign(m_bytes.begin() + CBlockHeader::HEADER_SIZE, m_bytes.end());
    return block;
  }
  std::vector<CAmount> getTxFees() override { Unimplemented("getTxFees"); }
  std::vector<int64_t> getTxSigops() override { Unimplemented("getTxSigops"); }
  node::CoinbaseTx getCoinbaseTx() override { Unimplemented("getCoinbaseTx"); }
  std::vector<uint256> getCoinbaseMerklePath() override { Unimplemented("getCoinbaseMerklePath"); }
  bool submitSolution(uint32_t, uint32_t, uint32_t, CTransactionRef, std::string&, std::string&) override {
    Unimplemented("submitSolution");
  }
  std::unique_ptr<BlockTemplate> waitNext(node::BlockWaitOptions) override { Unimplemented("waitNext"); }
  void interruptWait() override { Unimplemented("interruptWait"); }
};

struct SpecieMining final : Mining {
  const node::NodeContext& m_node;
  explicit SpecieMining(const node::NodeContext& node) : m_node(node) {}

  bool isTestChain() override { return true; }
  bool isInitialBlockDownload() override {
    return m_node.chainman != nullptr && m_node.chainman->IsInitialBlockDownload();
  }
  std::unique_ptr<BlockTemplate> createNewBlock(const node::BlockCreateOptions&, bool) override {
    if (m_node.unode == nullptr)
      return nullptr;
    specie::tx::Word owner{};
    owner[0] = 0x01;
    auto bytes = m_node.unode->AssembleTemplateBlockBytes(owner);
    if (!bytes)
      return nullptr;
    {
      auto p = specie::chainstate::ChainParams::CreateRegTest();
      CBlockHeader h;
      h.Deserialize(bytes->data(), CBlockHeader::HEADER_SIZE);
      uint256 s;
      for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
        h.nNonce = static_cast<uint32_t>(n);
        if (specie::consensus::CheckProofOfWork(h, h.nBits, *p, specie::crypto::POWVerifyMode::MINING, &s))
          break;
      }
      const auto ser = h.Serialize();
      std::copy(ser.begin(), ser.end(), bytes->begin());
    }
    return std::make_unique<SpecieBlockTemplate>(std::move(*bytes));
  }
  std::optional<interfaces::BlockRef> getTip() override { Unimplemented("getTip"); }
  std::optional<interfaces::BlockRef> waitTipChanged(uint256, MillisecondsDouble) override {
    Unimplemented("waitTipChanged");
  }
  void interrupt() override { Unimplemented("interrupt"); }
  bool checkBlock(const CBlock&, const node::BlockCheckOptions&, std::string&, std::string&) override {
    Unimplemented("checkBlock");
  }
  bool submitBlock(const CBlock&, std::string&, std::string&) override { Unimplemented("submitBlock"); }
  std::vector<CTransactionRef> getTransactionsByTxID(const std::vector<Txid>&) override {
    Unimplemented("getTransactionsByTxID");
  }
  std::vector<CTransactionRef> getTransactionsByWitnessID(const std::vector<Wtxid>&) override {
    Unimplemented("getTransactionsByWitnessID");
  }
};
}

namespace interfaces {
std::unique_ptr<Mining> MakeMining(const node::NodeContext& node, bool) {
  return std::make_unique<SpecieMining>(node);
}
}

// Test stub: the real proof of work is checked on the connect path, and a real hash-target
// check here would loop forever because the params carry no powLimit.
bool CheckProofOfWork(uint256, unsigned int, const Consensus::Params&) {
  return true;
}
