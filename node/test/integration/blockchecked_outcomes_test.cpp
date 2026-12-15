// Copyright (c) 2026 The Specie developers
// blockchecked_outcomes_test: pins the BlockSubmitOutcome to peer-punishment contract at the
// chainstate/net shim (validation_shim.cpp ProcessNewBlock).
//
// A fake block submitter returns each outcome on demand, so every classification is exercised
// without manufacturing the fault. Contract:
//   SYSTEM_ERROR: a local coin-state or IO fault; no BlockChecked signal, the peer is never punished.
//   CONNECTED: BlockChecked(valid); no punish.
//   INVALID: BlockChecked(BLOCK_CONSENSUS); the peer is disconnected.
//   ORPHAN: BlockChecked(BLOCK_MISSING_PREV); the peer is disconnected, as in Bitcoin.
//   STORED, AGG_PENDING: may become valid later; BlockChecked(BLOCK_RESULT_UNSET); no punish.
//   TIME_FUTURE, CACHED_INVALID, LOW_WORK, ALREADY_HAVE: see the cases below.
// A punished peer is both disconnected and has its address discouraged in the ban manager; a spared
// peer has neither.
//
// Compiled shim-include-first, like blockchecked_peer_penalty_test and net_processing.cpp.

#include "util/specie_net_testing_setup.h"

#include <tx/transaction.hpp>
#include <ledger/payload_root.hpp>
#include <consensus/mmr.hpp>
#include <arith_uint256.h>
#include <chainstate/block_submit_outcome.h>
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
#include <util/time.h>

#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <filesystem>
#include <netinet/in.h>

using specie::test::SpecieRegTestingSetup;
using O = specie::chainstate::BlockSubmitOutcome;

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

CNode* MakePeer(SpecieRegTestingSetup& s, NodeId id, uint32_t ip_be, ConnectionType ct = ConnectionType::INBOUND) {
  in_addr ina{};
  ina.s_addr = ip_be;
  CAddress addr{CService{CNetAddr{ina}, 18444}, NODE_NONE};
  CNode* node = new CNode(id, nullptr, addr, 0, 0, CAddress(), "", ct, false, 0);
  s.connman->AddTestNode(*node);
  {
    LOCK(NetEventsInterface::g_msgproc_mutex);
    s.connman->Handshake(*node, true, ServiceFlags(NODE_NETWORK), ServiceFlags(NODE_NETWORK), PROTOCOL_VERSION, false);
  }
  return node;
}

std::shared_ptr<CBlock> BlockOnGenesis(SpecieRegTestingSetup& s, uint32_t nonce) {
  const auto gh = s.node->BlockHashAtHeightHex(0);
  const auto gi = s.node->GetBlockHeaderInfo(*gh);
  specie::tx::Word owner{};
  owner[0] = 0x11;
  specie::tx::BlockBody bb;
  bb.coinbase.push_back({specie::tx::Emission(1), owner});
  std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);

  auto b = std::make_shared<CBlock>();
  b->nVersion = 1;
  b->hashPrevBlock = *uint256::FromHex(*gh);
  b->nTime = static_cast<uint32_t>(gi.time) + 1;
  b->nBits = static_cast<uint32_t>(gi.bits);
  b->nNonce = nonce;
  b->stateRoot = uint384{};
  b->rulesVersion = 1;
  b->extraNonce = 0;
  b->payloadRoot.SetNull();
  specie::tx::BlockBody pbb;
  if (specie::tx::DeserializeBlockBody(body, pbb)) {
    const auto pr = specie::ledger::ComputePayloadRoot(pbb);
    std::memcpy(b->payloadRoot.begin(), pr.data(), 32);
  }
  b->m_specie_body = std::move(body);
  {
    auto p = specie::chainstate::ChainParams::CreateRegTest();
    uint256 pw;
    for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
      b->nNonce = (uint32_t)n;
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

O g_forced = O::CONNECTED;
}

int main() {
  namespace fs = std::filesystem;
  const fs::path dir = fs::temp_directory_path() / "specie-blockchecked-outcomes";
  fs::remove_all(dir);

  SpecieRegTestingSetup s(dir);
  Check(s.node && s.node->Height() == 0, "regtest node up at genesis");
  Rec rec;
  s.signals.RegisterValidationInterface(&rec);

  s.chainman->SetBlockSubmitter([](const std::vector<uint8_t>&, bool, bool) { return g_forced; });

  uint32_t ip = 0x04030201, nonce = 1;
  auto relay_with_ct = [&](O outcome, ConnectionType ct, const char* label) -> CNode* {
    g_forced = outcome;
    CNode* peer = MakePeer(s, static_cast<NodeId>(ip), ip, ct);
    ip += 0x01010101;
    RelayBlock(s, *peer, BlockOnGenesis(s, nonce++));
    (void)label;
    return peer;
  };
  auto relay_with = [&](O outcome, const char* label) -> CNode* {
    return relay_with_ct(outcome, ConnectionType::INBOUND, label);
  };

  std::printf("== SYSTEM_ERROR: our fault -> NO BlockChecked, peer NOT punished ==\n");
  {
    const int before = rec.n;
    CNode* p = relay_with(O::SYSTEM_ERROR, "system_error");
    Check(rec.n == before, "BlockChecked did NOT fire (the OUR_FAULT disposition skips the signal)");
    Check(!p->fDisconnect, "peer NOT disconnected on SYSTEM_ERROR (honest peer, our fault)");
    Check(!s.banman.IsDiscouraged(p->addr), "peer NOT discouraged on SYSTEM_ERROR");
    Check(!s.node->HadFatalError(), "node state unaffected by the fake submitter");
  }

  std::printf("== CONNECTED: valid -> BlockChecked(valid), peer NOT punished ==\n");
  {
    const int before = rec.n;
    CNode* p = relay_with(O::CONNECTED, "connected");
    Check(rec.n == before + 1, "BlockChecked fired once");
    Check(rec.last == BlockValidationResult::BLOCK_RESULT_UNSET, "result is valid (no Invalid set)");
    Check(!p->fDisconnect, "valid-block peer NOT punished");
    Check(!s.banman.IsDiscouraged(p->addr), "valid-block peer NOT discouraged");
    Check(p->m_last_block_time.load().count() > 0,
          "CONNECTED sets new_block=TRUE and refreshes m_last_block_time (control for the STORED and "
          "ALREADY_HAVE checks below)");
  }

  std::printf("== INVALID: peer's fault -> BlockChecked(BLOCK_CONSENSUS) -> discouraged + disconnected ==\n");
  {
    const int before = rec.n;
    CNode* p = relay_with(O::INVALID, "invalid");
    Check(rec.n == before + 1 && rec.last == BlockValidationResult::BLOCK_CONSENSUS,
          "BlockChecked fired with BLOCK_CONSENSUS");
    Check(p->fDisconnect, "consensus-invalid peer disconnected");
    Check(s.banman.IsDiscouraged(p->addr), "consensus-invalid peer's address DISCOURAGED");
  }

  std::printf("== ORPHAN: BlockChecked(BLOCK_MISSING_PREV) -> vendored switch DOES Misbehaving ==\n");
  {
    const int before = rec.n;
    CNode* p = relay_with(O::ORPHAN, "orphan");
    Check(rec.n == before + 1 && rec.last == BlockValidationResult::BLOCK_MISSING_PREV,
          "BlockChecked fired with BLOCK_MISSING_PREV");
    Check(p->fDisconnect, "missing-prev peer disconnected (faithful to Bitcoin's MaybePunishNodeForBlock)");
    Check(s.banman.IsDiscouraged(p->addr), "missing-prev peer's address DISCOURAGED");
  }

  std::printf("== TIME_FUTURE: BlockChecked(BLOCK_TIME_FUTURE) -> vendored switch does NOT Misbehaving ==\n");
  {
    const int before = rec.n;
    CNode* p = relay_with(O::TIME_FUTURE, "time_future");
    Check(rec.n == before + 1 && rec.last == BlockValidationResult::BLOCK_TIME_FUTURE,
          "BlockChecked fired with BLOCK_TIME_FUTURE");
    Check(!p->fDisconnect, "future-time peer NOT punished (clock skew must not ban an honest peer)");
    Check(!s.banman.IsDiscouraged(p->addr), "future-time peer NOT discouraged");
  }

  std::printf("== STORED: BlockChecked(BLOCK_RESULT_UNSET) -> no punish, and new_block=FALSE ==\n");
  {
    const int before = rec.n;
    CNode* p = MakePeer(s, static_cast<NodeId>(ip), ip, ConnectionType::INBOUND);
    ip += 0x01010101;
    const auto lbt_before = p->m_last_block_time.load();
    g_forced = O::STORED;
    RelayBlock(s, *p, BlockOnGenesis(s, nonce++));
    Check(rec.n == before + 1 && rec.last == BlockValidationResult::BLOCK_RESULT_UNSET,
          "BlockChecked fired with BLOCK_RESULT_UNSET for a deferred/parked block");
    Check(!p->fDisconnect, "deferred (parent-body-missing) peer NOT punished — headers-first is normal");
    Check(!s.banman.IsDiscouraged(p->addr), "deferred peer NOT discouraged");
    Check(p->m_last_block_time.load() == lbt_before,
          "STORED sets new_block=FALSE, so m_last_block_time is NOT refreshed — a parked block is not "
          "validated progress; CONNECTED here would refresh it and mask a parent-body stall");
  }

  std::printf("== AGG_PENDING: BlockChecked(BLOCK_RESULT_UNSET) -> no punish (aggproof coverage pending) ==\n");
  {
    // spec: rule:aggproof
    const int before = rec.n;
    CNode* p = relay_with(O::AGG_PENDING, "agg_pending");
    Check(rec.n == before + 1 && rec.last == BlockValidationResult::BLOCK_RESULT_UNSET,
          "BlockChecked fired with BLOCK_RESULT_UNSET for an aggproof-coverage-pending block");
    Check(!p->fDisconnect, "coverage-pending peer NOT punished — a missing aggregate is OUR gap, not misbehaviour");
    Check(!s.banman.IsDiscouraged(p->addr), "coverage-pending peer NOT discouraged");
  }

  std::printf("== CACHED_INVALID: BlockChecked(BLOCK_CACHED_INVALID) -> inbound SPARED, outbound PUNISHED ==\n");
  {
    const int before = rec.n;
    CNode* in = relay_with_ct(O::CACHED_INVALID, ConnectionType::INBOUND, "cached_invalid_inbound");
    Check(rec.n == before + 1 && rec.last == BlockValidationResult::BLOCK_CACHED_INVALID,
          "BlockChecked fired with BLOCK_CACHED_INVALID");
    Check(!in->fDisconnect, "INBOUND peer NOT punished for a cached-invalid re-announce (Bitcoin spares inbound)");
    Check(!s.banman.IsDiscouraged(in->addr), "INBOUND cached-invalid peer NOT discouraged");

    CNode* out = relay_with_ct(O::CACHED_INVALID, ConnectionType::OUTBOUND_FULL_RELAY, "cached_invalid_outbound");
    Check(rec.n == before + 2 && rec.last == BlockValidationResult::BLOCK_CACHED_INVALID,
          "BlockChecked fired again with BLOCK_CACHED_INVALID for the outbound peer");
    Check(out->fDisconnect, "OUTBOUND peer disconnected for a cached-invalid re-announce");
    Check(s.banman.IsDiscouraged(out->addr), "OUTBOUND cached-invalid peer's address DISCOURAGED");
  }

  std::printf("== LOW_WORK: BlockChecked(BLOCK_HEADER_LOW_WORK) -> no punish ==\n");
  {
    const int before = rec.n;
    CNode* p = relay_with(O::LOW_WORK, "low_work");
    Check(rec.n == before + 1 && rec.last == BlockValidationResult::BLOCK_HEADER_LOW_WORK,
          "BlockChecked fired with BLOCK_HEADER_LOW_WORK (NOT BLOCK_CONSENSUS — a shim regression there "
          "would ban a peer on a chain we simply have not synced the work for)");
    Check(!p->fDisconnect, "low-work peer NOT punished (MaybePunishNodeForBlock breaks on BLOCK_HEADER_LOW_WORK)");
    Check(!s.banman.IsDiscouraged(p->addr), "low-work peer NOT discouraged");
  }

  std::printf("== ALREADY_HAVE: valid, no punish, and new_block=FALSE (no m_last_block_time refresh) ==\n");
  {
    const int before = rec.n;
    CNode* p = MakePeer(s, static_cast<NodeId>(ip), ip, ConnectionType::INBOUND);
    ip += 0x01010101;
    const auto lbt_before = p->m_last_block_time.load();
    g_forced = O::ALREADY_HAVE;
    RelayBlock(s, *p, BlockOnGenesis(s, nonce++));
    Check(rec.n == before + 1 && rec.last == BlockValidationResult::BLOCK_RESULT_UNSET,
          "BlockChecked fired valid (ALREADY_HAVE is valid+present, treated like CONNECTED for the signal)");
    Check(!p->fDisconnect, "re-delivering a held block is not misbehaviour — peer NOT punished");
    Check(!s.banman.IsDiscouraged(p->addr), "re-delivering peer NOT discouraged");
    Check(p->m_last_block_time.load() == lbt_before,
          "new_block=FALSE for a re-delivery, so m_last_block_time is NOT refreshed — CONNECTED here "
          "would refresh it and let a replaying peer look productive and shift outbound eviction");
  }

  std::printf("== headers-relay: future-time HEADER -> BLOCK_TIME_FUTURE (ProcessNewBlockHeaders) ==\n");
  {
    auto fb = BlockOnGenesis(s, nonce++);
    const int64_t now = GetTime<std::chrono::seconds>().count();
    fb->nTime = static_cast<uint32_t>(now + 7200 + 600);
    {
      auto p = specie::chainstate::ChainParams::CreateRegTest();
      uint256 pw;
      for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
        fb->nNonce = static_cast<uint32_t>(n);
        if (specie::consensus::CheckProofOfWork(*fb, fb->nBits, *p, specie::crypto::POWVerifyMode::MINING, &pw))
          break;
      }
    }
    std::vector<CBlockHeader> hdrs{static_cast<CBlockHeader>(*fb)};
    BlockValidationState st;
    const CBlockIndex* pp = nullptr;
    const bool ok = s.chainman->ProcessNewBlockHeaders(hdrs, true, st, &pp);
    Check(!ok, "future-time header rejected (not added to the header tree)");
    Check(st.GetResult() == BlockValidationResult::BLOCK_TIME_FUTURE,
          "headers path maps future-time to BLOCK_TIME_FUTURE (MaybePunishNodeForBlock breaks -> no ban)");
  }

  s.connman->ClearTestNodes();
  s.signals.UnregisterValidationInterface(&rec);
  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
