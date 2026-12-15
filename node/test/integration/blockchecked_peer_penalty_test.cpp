// Copyright (c) 2026 The Specie developers
// Tests that a peer relaying a consensus-invalid block is discouraged and disconnected, as in Bitcoin.
// The whole net path runs in-process over ConnmanTestMsg: a handshaked peer relays a block, which goes
// through ProcessMessages and the chainstate shim's ProcessNewBlock to BlockChecked(BLOCK_CONSENSUS),
// then Misbehaving and MaybeDiscourageAndDisconnect.
//   - A block with a wrong emission (10x) carries the ring and execution roots derived for its own
//     body, so every structural check passes and only the ledger value gate can reject it. The block
//     must reach the connect stage (index stored with data, then marked failed), its sender is
//     discouraged and disconnected, the tip does not move, and the node stays alive.
//   - A block with zeroed ring and execution roots is rejected structurally; its sender is punished too.
//   - A valid block from another peer leaves that peer unpunished and advances the tip.
// A recording CValidationInterface confirms the BlockChecked result. Compiled with the shim headers
// included first, like net_processing.cpp.

#include "util/specie_net_testing_setup.h"

#include <tx/transaction.hpp>
#include <ledger/payload_root.hpp>
#include <consensus/mmr.hpp>
#include <arith_uint256.h>
#include <chainstate/block.hpp>
#include <chainstate/block_transition.hpp>
#include <chainstate/coinbase_ring.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/chainparams.hpp>
#include <primitives/block.h>
#include <consensus/validation.h>
#include <validationinterface.h>
#include <protocol.h>
#include <netmessagemaker.h>
#include <net.h>
#include <node/connection_types.h>
#include <sync.h>

#include <atomic>
#include <cstdio>
#include <cstdint>
#include <filesystem>
#include <netinet/in.h>

using specie::test::SpecieRegTestingSetup;

namespace {
int g_fail = 0;
void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

struct Rec : CValidationInterface {
  int n{0};
  BlockValidationResult last{BlockValidationResult::BLOCK_RESULT_UNSET};
  void BlockChecked(const std::shared_ptr<const CBlock>&, const BlockValidationState& st) override {
    ++n;
    last = st.GetResult();
  }
};

CNode* MakePeer(SpecieRegTestingSetup& s, NodeId id, uint32_t ip_be) {
  in_addr ina{};
  ina.s_addr = ip_be;
  CAddress addr{CService{CNetAddr{ina}, 18444}, NODE_NONE};
  CNode* node = new CNode(id, nullptr, addr, 0, 0, CAddress(), "", ConnectionType::INBOUND, false, 0);
  s.connman->AddTestNode(*node);
  {
    LOCK(NetEventsInterface::g_msgproc_mutex);
    s.connman->Handshake(*node, true, ServiceFlags(NODE_NETWORK), ServiceFlags(NODE_NETWORK), PROTOCOL_VERSION, false);
  }
  return node;
}

std::shared_ptr<CBlock> BlockOnGenesis(SpecieRegTestingSetup& s,
                                       std::vector<uint8_t> body,
                                       uint32_t nonce,
                                       const uint384* stateroot = nullptr,
                                       uint32_t* ntime = nullptr,
                                       const uint384* ringroot = nullptr,
                                       const uint384* execroot = nullptr,
                                       bool skip_grind = false) {
  const auto gh = s.node->BlockHashAtHeightHex(0);
  const auto gi = s.node->GetBlockHeaderInfo(*gh);
  auto b = std::make_shared<CBlock>();
  b->nVersion = 1;
  b->hashPrevBlock = *uint256::FromHex(*gh);
  b->nTime = ntime ? *ntime : static_cast<uint32_t>(gi.time) + 1;
  b->nBits = static_cast<uint32_t>(gi.bits);
  b->nNonce = nonce;
  b->stateRoot = stateroot ? *stateroot : uint384{};
  b->rulesVersion = 1;
  b->extraNonce = 0;
  b->baseFee = 2;
  if (ringroot)
    b->ringRoot = *ringroot;
  if (execroot)
    b->executionRoot = *execroot;
  b->bridgeRoot = specie::chainstate::ChainParams::CreateRegTest()->GenesisBlock().bridgeRoot;
  b->payloadRoot.SetNull();
  specie::tx::BlockBody pbb;
  if (specie::tx::DeserializeBlockBody(body, pbb)) {
    const auto pr = specie::ledger::ComputePayloadRoot(pbb);
    std::memcpy(b->payloadRoot.begin(), pr.data(), 32);
  }
  b->m_specie_body = std::move(body);
  if (!skip_grind) {
    auto p = specie::chainstate::ChainParams::CreateRegTest();
    uint256 pw;
    for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
      b->nNonce = static_cast<uint32_t>(n);
      if (specie::consensus::CheckProofOfWork(*b, b->nBits, *p, specie::crypto::POWVerifyMode::MINING, &pw))
        break;
    }
  }
  return b;
}

void RelayBlock(SpecieRegTestingSetup& s, CNode& node, const std::shared_ptr<CBlock>& block) {
  std::atomic<bool> interrupt{false};
  s.connman->FlushSendBuffer(node);
  s.connman->ReceiveMsgFrom(node, NetMsg::Make(NetMsgType::BLOCK, *block));
  {
    LOCK(NetEventsInterface::g_msgproc_mutex);
    s.peerman->ProcessMessages(node, interrupt);
  }
  s.signals.SyncWithValidationInterfaceQueue();
  {
    LOCK(NetEventsInterface::g_msgproc_mutex);
    s.peerman->SendMessages(node);
  }
}

// Ring and execution roots of a height-1 block with the given body, derived the way the node derives
// them: the maturity ring is empty except for this block's coinbase, and no coinbase has matured.
bool RootsAtHeight1(const specie::tx::BlockBody& bb, uint384& ring_root, uint384& exec_root) {
  const auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::chainstate::CoinbaseMaturityRing ring(static_cast<size_t>(params->GetConsensus().nCoinbaseMaturity));
  std::vector<specie::chainstate::W12> cb;
  for (uint32_t j = 0; j < bb.coinbase.size(); ++j) {
    specie::tx::Word c{};
    if (!specie::tx::CoinbaseCommitment(1, j, bb.coinbase[j].amount, bb.coinbase[j].owner, c))
      return false;
    cb.push_back(specie::chainstate::WordToW12(c.data()));
  }
  ring.push(ring.slot_of(1), cb);
  specie::chainstate::W12ToWord(ring.root(), ring_root.begin());
  std::vector<specie::chainstate::TransitionOp> ops;
  if (!specie::chainstate::BuildBlockOps({}, bb, 1, ops))
    return false;
  const specie::tx::Word er = specie::chainstate::ComputeExecutionRoot(ops, 1);
  std::memcpy(exec_root.begin(), er.data(), 48);
  return true;
}
}

int main() {
  namespace fs = std::filesystem;
  const fs::path dir = fs::temp_directory_path() / "specie-blockchecked-peer-penalty";
  fs::remove_all(dir);

  SpecieRegTestingSetup s(dir);
  Check(s.node && s.node->Height() == 0, "regtest node up at genesis");
  Rec rec;
  s.signals.RegisterValidationInterface(&rec);

  specie::tx::Word owner{};
  owner[0] = 0x11;
  CNode* bad = MakePeer(s, 0, 0x04030201);
  CNode* good = MakePeer(s, 1, 0x08070605);
  CNode* ncp = MakePeer(s, 2, 0x0c0b0a09);
  CNode* rr = MakePeer(s, 3, 0x100f0e0d);
  Check(bad->fSuccessfullyConnected && good->fSuccessfullyConnected && ncp->fSuccessfullyConnected &&
            rr->fSuccessfullyConnected,
        "four peers version-handshaked");
  Check(!s.banman.IsDiscouraged(bad->addr) && !s.banman.IsDiscouraged(good->addr) &&
            !s.banman.IsDiscouraged(ncp->addr) && !s.banman.IsDiscouraged(rr->addr),
        "no peer starts discouraged");

  auto tmpl = s.node->AssembleTemplateBlockBytes(owner);
  Check(tmpl.has_value(), "assembled a valid template block");
  if (!tmpl) {
    std::printf("\nFAILED: %d failure(s)\n", g_fail);
    return 1;
  }
  const std::vector<uint8_t> tmpl_body(tmpl->begin() + CBlockHeader::HEADER_SIZE, tmpl->end());
  CBlockHeader th;
  th.Deserialize(tmpl->data(), CBlockHeader::HEADER_SIZE);
  specie::tx::BlockBody tbb;
  Check(specie::tx::DeserializeBlockBody(tmpl_body, tbb), "template body parses");
  Check(tbb.coinbase.size() == 1 && tbb.coinbase[0].amount == specie::tx::Emission(1) && tbb.txs.empty(),
        "template body is one coinbase paying exactly Emission(1)");
  {
    uint384 rr0, er0;
    Check(RootsAtHeight1(tbb, rr0, er0) && rr0 == th.ringRoot && er0 == th.executionRoot,
          "test root derivation reproduces the template's ringRoot and executionRoot");
  }

  std::printf("== peer relays a wrong-emission (10x) block -> discouraged + disconnected ==\n");
  {
    specie::tx::BlockBody bb = tbb;
    bb.coinbase[0].amount = specie::tx::Emission(1) * 10;
    uint384 ring10, exec10;
    Check(RootsAtHeight1(bb, ring10, exec10), "roots derived for the 10x body");
    Check(ring10 != th.ringRoot, "the 10x body changes the ring root (commitment binds the amount)");
    uint32_t nt = th.nTime;
    auto blk = BlockOnGenesis(s, specie::tx::SerializeBlockBody(bb), 7, &th.stateRoot, &nt, &ring10, &exec10);
    const uint256 bad_hash = blk->GetHash();
    const int before = rec.n;
    RelayBlock(s, *bad, blk);
    Check(rec.n == before + 1 && rec.last == BlockValidationResult::BLOCK_CONSENSUS,
          "BlockChecked fired with BLOCK_CONSENSUS");
    Check(bad->fDisconnect, "sending peer disconnected (MaybePunishNodeForBlock)");
    Check(s.banman.IsDiscouraged(bad->addr), "sending peer's address DISCOURAGED in the ban manager");
    Check(s.node->Height() == 0, "tip unmoved (invalid block not connected)");
    Check(!s.node->HadFatalError(), "node alive (no halt) — peer-DoS is non-fatal");
    {
      LOCK(::cs_main);
      const ::CBlockIndex* bi = s.node->Chainstate().LookupBlockIndex(bad_hash);
      Check(bi != nullptr && (bi->nStatus & BLOCK_HAVE_DATA),
            "10x block passed every structural check: header accepted and body stored");
      Check(bi != nullptr && (bi->nStatus & BLOCK_FAILED_VALID),
            "10x block marked failed at connect (the value gate is the check that fired)");
    }
  }

  std::printf("== peer relays a block with zeroed ring/execution roots -> rejected structurally, punished ==\n");
  {
    specie::tx::BlockBody bb;
    bb.coinbase.push_back({specie::tx::Emission(1) * 10, owner});
    auto blk = BlockOnGenesis(s, specie::tx::SerializeBlockBody(bb), 7);
    const int before = rec.n;
    RelayBlock(s, *rr, blk);
    Check(rec.n == before + 1 && rec.last == BlockValidationResult::BLOCK_CONSENSUS,
          "BlockChecked fired with BLOCK_CONSENSUS (wrong roots)");
    Check(rr->fDisconnect && s.banman.IsDiscouraged(rr->addr), "wrong-roots sender disconnected and discouraged");
    Check(s.node->Height() == 0, "tip unmoved (wrong-roots block not connected)");
  }

  std::printf("== another peer relays a VALID block -> not punished, tip advances ==\n");
  {
    auto bytes = s.node->AssembleTemplateBlockBytes(owner);
    Check(bytes.has_value(), "assembled a valid template block");
    std::vector<uint8_t> body(bytes->begin() + CBlockHeader::HEADER_SIZE, bytes->end());
    CBlockHeader h;
    h.Deserialize(bytes->data(), CBlockHeader::HEADER_SIZE);
    uint32_t nt = h.nTime;
    auto blk = BlockOnGenesis(s, body, 0, &h.stateRoot, &nt, &h.ringRoot, &h.executionRoot);
    RelayBlock(s, *good, blk);
    Check(!good->fDisconnect, "valid-block peer NOT punished");
    Check(!s.banman.IsDiscouraged(good->addr), "valid-block peer NOT discouraged");
    Check(s.node->Height() == 1, "tip advanced to height 1 (valid block connected)");
    Check(s.node->BlockHashAtHeightHex(1) == blk->GetHash().GetHex(), "the active tip is the relayed valid block");
  }

  std::printf("== a non-canonical block (GetHash NULL) is not recorded under the null id ==\n");
  {
    uint384 noncanon{};
    noncanon.begin()[0] = 0x01;
    noncanon.begin()[1] = 0x00;
    noncanon.begin()[2] = 0x00;
    noncanon.begin()[3] = 0x7f;
    specie::tx::BlockBody bb;
    bb.coinbase.push_back({specie::tx::Emission(1), owner});
    auto blk = BlockOnGenesis(s, specie::tx::SerializeBlockBody(bb), 0, &noncanon, nullptr, nullptr, nullptr, true);
    Check(blk->GetHash().IsNull(), "the non-canonical block's GetHash() is the null id");
    const int64_t tip_before = s.node->Height();
    RelayBlock(s, *ncp, blk);
    Check(!ncp->fDisconnect, "non-canonical sender NOT disconnected via a null mapBlockSource key");
    Check(!s.banman.IsDiscouraged(ncp->addr), "non-canonical sender NOT discouraged");
    Check(s.node->Height() == tip_before, "tip unmoved (non-canonical block not connected)");
    Check(!s.node->HadFatalError(), "node alive (non-canonical block handled cleanly)");
  }

  s.peerman->FinalizeNode(*bad);
  s.peerman->FinalizeNode(*good);
  s.peerman->FinalizeNode(*ncp);
  s.peerman->FinalizeNode(*rr);
  s.connman->ClearTestNodes();
  s.signals.UnregisterValidationInterface(&rec);
  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
