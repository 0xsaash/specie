// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// connect_tristate_tests: checks that the three results of the commit sink's OnConnect take
// three different chainstate paths in ConnectTip.
//   COMMITTED       -> CONNECTED: the tip advances.
//   REJECT_INVALID  -> INVALID: the block is marked BLOCK_FAILED_VALID, the node falls back to the
//                      next-best valid chain, and no fatal error is raised.
//   ENGINE_POISONED -> FATAL: fatalError() is raised and the app halts; the block is not marked
//                      invalid because the fault is in the local coin state, not the block.
// The same competing block is connected once per sink result on a shared setup. Only POISONED fires
// fatalError, and only REJECT_INVALID marks the block invalid. The test works at header-index level
// with a controllable sink double and a fatal-error recorder.

#include "chainstate_manager.hpp"
#include "state_commit_sink.hpp"
#include "chainstate/chainparams.hpp"
#include "chainstate/validation.hpp"
#include <chain.h>
#include <arith_uint256.h>
#include <sync.h>
#include <kernel/cs_main.h>
#include <kernel/notifications_interface.h>
#include <util/translation.h>

#include <boost/test/unit_test.hpp>

#include <string>
#include <vector>

namespace {
uint256 FillU256(uint8_t s) {
  uint256 w;
  for (int i = 0; i < 32; ++i)
    w.begin()[i] = static_cast<uint8_t>(s + i);
  return w;
}
uint384 FillU384(uint8_t s) {
  uint384 w;
  for (int i = 0; i < 48; ++i)
    w.begin()[i] = static_cast<uint8_t>(s + i);
  return w;
}
uint32_t g_powbits = 0;
CBlockHeader Hdr(const uint256& prev, uint32_t time, int salt) {
  CBlockHeader h;
  h.nVersion = 1;
  h.hashPrevBlock = prev;
  h.payloadRoot = FillU256(static_cast<uint8_t>(0x20 + salt));
  h.rulesVersion = static_cast<uint32_t>(specie::consensus::RULES_VERSION);
  h.nTime = time;
  h.nBits = g_powbits;
  h.nNonce = static_cast<uint32_t>(salt);
  h.stateRoot = FillU384(static_cast<uint8_t>(0x30 + (salt & 0x0f)));
  return h;
}

struct OneResultSink : specie::chainstate::IStateCommitSink {
  using Result = specie::chainstate::IStateCommitSink::Result;
  uint256 target;
  Result target_result{Result::COMMITTED};
  Result OnConnect(::CBlockIndex& idx) override {
    return idx.GetBlockHash() == target ? target_result : Result::COMMITTED;
  }
  Result OnDisconnect(const ::CBlockIndex&) override { return Result::COMMITTED; }
};

struct DisconnectFailSink : specie::chainstate::IStateCommitSink {
  using Result = specie::chainstate::IStateCommitSink::Result;
  Result OnConnect(::CBlockIndex&) override { return Result::COMMITTED; }
  Result OnDisconnect(const ::CBlockIndex&) override { return Result::ENGINE_POISONED; }
};

struct LatchOnTargetSink : specie::chainstate::IStateCommitSink {
  using Result = specie::chainstate::IStateCommitSink::Result;
  specie::chainstate::ChainstateManager* csm{nullptr};
  uint256 latch_on;
  int connects_after_latch{0};
  Result OnConnect(::CBlockIndex& idx) override {
    if (csm && csm->HadFatalError())
      ++connects_after_latch;
    if (csm && idx.GetBlockHash() == latch_on)
      csm->LatchFatalError();
    return Result::COMMITTED;
  }
  Result OnDisconnect(const ::CBlockIndex&) override { return Result::COMMITTED; }
};

struct FatalRec : kernel::Notifications {
  bool fired{false};
  std::string message;
  void fatalError(const bilingual_str& msg) override {
    fired = true;
    message = msg.original;
  }
};

struct Fixture {
  std::unique_ptr<specie::chainstate::ChainParams> params;
  std::unique_ptr<specie::chainstate::ChainstateManager> csm;
  uint256 c4;
  uint256 main3;
  std::vector<CBlockHeader> competing;

  Fixture() {
    params = specie::chainstate::ChainParams::CreateRegTest();
    g_powbits = UintToArith256(params->GetConsensus().powLimit).GetCompact();
    csm = std::make_unique<specie::chainstate::ChainstateManager>(*params);
    csm->TestSetSkipPoWChecks(true);
  }

  void init_and_build() {
    const uint32_t t0 = 1700000000u;
    const CBlockHeader genesis = Hdr(uint256(), t0, 0);
    BOOST_REQUIRE(csm->Initialize(genesis));
    uint256 prev = genesis.GetHash();
    for (int k = 1; k <= 3; ++k) {
      specie::validation::ValidationState st;
      CBlockHeader h = Hdr(prev, t0 + 600u * k, k);
      csm->ProcessNewBlockHeader(h, st);
      prev = h.GetHash();
    }
    BOOST_REQUIRE(csm->GetTip() && csm->GetTip()->nHeight == 3);
    main3 = prev;
    BOOST_REQUIRE(csm->GetTip()->GetBlockHash() == main3);
    uint256 cprev = genesis.GetHash();
    uint32_t ct = t0;
    for (int k = 1; k <= 4; ++k) {
      ct += 600u;
      competing.push_back(Hdr(cprev, ct, 20 + k));
      cprev = competing.back().GetHash();
    }
    c4 = competing.back().GetHash();
  }

  void feed_competing() {
    for (auto& h : competing) {
      specie::validation::ValidationState st;
      csm->ProcessNewBlockHeader(h, st);
    }
  }

  bool c4_reported_invalid() const {
    for (const auto& t : csm->GetChainTips())
      if (t.hash == c4 && t.status == specie::chainstate::ChainstateManager::ChainTip::Status::INVALID)
        return true;
    return false;
  }
};
}

BOOST_AUTO_TEST_SUITE(connect_tristate)

BOOST_AUTO_TEST_CASE(engine_poison_is_fatal_not_invalid) {
  LOCK(::cs_main);
  Fixture f;
  FatalRec fatal;
  f.csm->SetNotifications(&fatal);
  OneResultSink sink;
  f.csm->SetCommitSink(&sink);
  f.init_and_build();
  sink.target = f.c4;
  sink.target_result = OneResultSink::Result::ENGINE_POISONED;

  f.feed_competing();

  BOOST_CHECK_MESSAGE(fatal.fired, "ENGINE_POISONED at connect raised fatalError (FATAL path → app halt)");
  BOOST_CHECK_MESSAGE(f.csm->GetTip() && f.csm->GetTip()->GetBlockHash() != f.c4,
                      "poisoned block never became the tip");
  BOOST_CHECK_MESSAGE(!f.c4_reported_invalid(),
                      "FATAL (coin state fault) did NOT mark the block invalid — distinct from REJECT_INVALID");
}

BOOST_AUTO_TEST_CASE(consensus_reject_is_invalid_not_fatal) {
  LOCK(::cs_main);
  Fixture f;
  FatalRec fatal;
  f.csm->SetNotifications(&fatal);
  OneResultSink sink;
  f.csm->SetCommitSink(&sink);
  f.init_and_build();
  sink.target = f.c4;
  sink.target_result = OneResultSink::Result::REJECT_INVALID;

  f.feed_competing();

  BOOST_CHECK_MESSAGE(!fatal.fired, "REJECT_INVALID did NOT raise fatalError (peer-DoS is non-fatal)");
  BOOST_CHECK_MESSAGE(f.c4_reported_invalid(), "rejected block marked INVALID (InvalidBlockFound)");
  BOOST_CHECK_MESSAGE(f.csm->GetTip() && f.csm->GetTip()->nHeight == 3 && f.csm->GetTip()->GetBlockHash() != f.c4,
                      "fell back to a valid height-3 chain (invalid block not connected)");
  specie::validation::ValidationState st;
  CBlockHeader h = Hdr(f.csm->GetTip()->GetBlockHash(), 1700000000u + 600u * 9, 40);
  BOOST_CHECK_MESSAGE(f.csm->ProcessNewBlockHeader(h, st) && f.csm->GetTip()->nHeight == 4,
                      "node still functional after REJECT_INVALID: a valid block extends to height 4");
}

BOOST_AUTO_TEST_CASE(disconnect_failure_is_fatal) {
  LOCK(::cs_main);
  Fixture f;
  FatalRec fatal;
  f.csm->SetNotifications(&fatal);
  DisconnectFailSink sink;
  f.csm->SetCommitSink(&sink);
  f.init_and_build();

  f.feed_competing();

  BOOST_CHECK_MESSAGE(fatal.fired, "DisconnectTip failure (state revert refused) raised fatalError (app halt)");
  BOOST_CHECK_MESSAGE(
      f.csm->GetTip() && f.csm->GetTip()->GetBlockHash() == f.main3,
      "tip unchanged at the original main height-3: the failed disconnect aborted the switch (no partial reorg)");
}

BOOST_AUTO_TEST_CASE(fatal_error_latches_and_refuses_subsequent_chain_transitions) {
  LOCK(::cs_main);
  Fixture f;
  FatalRec fatal;
  f.csm->SetNotifications(&fatal);
  OneResultSink sink;
  f.csm->SetCommitSink(&sink);
  f.init_and_build();
  sink.target = f.c4;
  sink.target_result = OneResultSink::Result::ENGINE_POISONED;

  f.feed_competing();
  BOOST_REQUIRE(fatal.fired);
  BOOST_REQUIRE(f.csm->HadFatalError());
  const uint256 tip_hash = f.csm->GetTip()->GetBlockHash();

  sink.target_result = OneResultSink::Result::COMMITTED;
  specie::validation::ValidationState st;
  CBlockHeader next = Hdr(tip_hash, 1700000000u + 600u * 10, 50);
  BOOST_CHECK_MESSAGE(!f.csm->ProcessNewBlockHeader(next, st),
                      "ProcessNewBlockHeader must refuse once a fatal error is latched");
  BOOST_CHECK_MESSAGE(!f.csm->ActivateBestChain(nullptr),
                      "ActivateBestChain must refuse once a fatal error is latched");
  BOOST_CHECK_MESSAGE(!f.csm->InvalidateBlock(tip_hash), "InvalidateBlock must refuse once a fatal error is latched");
  BOOST_CHECK_MESSAGE(!f.csm->ReconsiderBlock(tip_hash), "ReconsiderBlock must refuse once a fatal error is latched");
  BOOST_CHECK_MESSAGE(!f.csm->MarkHeaderFailedOnStructuralReject(tip_hash),
                      "MarkHeaderFailedOnStructuralReject must refuse once a fatal error is latched");
  BOOST_CHECK(f.csm->GetTip() && f.csm->GetTip()->GetBlockHash() == tip_hash);
  const ::CBlockIndex* ti = f.csm->LookupBlockIndex(tip_hash);
  BOOST_REQUIRE(ti != nullptr);
  BOOST_CHECK(!(ti->nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)));
}

BOOST_AUTO_TEST_CASE(connect_tip_refuses_next_block_when_fatal_latches_mid_batch) {
  LOCK(::cs_main);
  Fixture f;
  FatalRec fatal;
  f.csm->SetNotifications(&fatal);
  LatchOnTargetSink sink;
  sink.csm = f.csm.get();
  f.csm->SetCommitSink(&sink);
  f.init_and_build();

  // Latch fatal during the first block of a 4-block reorg batch so ConnectFromFork reaches
  // ConnectTip for the second block without re-entering ActivateBestChain.
  sink.latch_on = f.competing[0].GetHash();
  for (const auto& h : f.competing) {
    specie::validation::ValidationState st;
    ::CBlockIndex* pi = f.csm->AcceptBlockHeader(h, st);
    BOOST_REQUIRE(pi != nullptr);
    f.csm->TryAddBlockIndexCandidate(pi);
  }
  BOOST_CHECK_MESSAGE(!f.csm->ActivateBestChain(nullptr),
                      "ActivateBestChain must abort when ConnectTip sees a mid-batch fatal latch");
  BOOST_CHECK(fatal.fired);
  BOOST_CHECK(f.csm->HadFatalError());
  BOOST_CHECK_EQUAL(sink.connects_after_latch, 0);
  BOOST_CHECK_MESSAGE(f.csm->GetTip() && f.csm->GetTip()->GetBlockHash() == f.competing[0].GetHash(),
                      "ConnectTip must refuse the second block once fatal latched on the first");
}

BOOST_AUTO_TEST_CASE(connect_tip_exception_latches_fatal_error) {
  struct ThrowingConnectSink : specie::chainstate::IStateCommitSink {
    uint256 throw_on;
    Result OnConnect(::CBlockIndex& idx) override {
      if (idx.GetBlockHash() == throw_on)
        throw std::runtime_error("simulated connect sink exception");
      return Result::COMMITTED;
    }
    Result OnDisconnect(const ::CBlockIndex&) override { return Result::COMMITTED; }
  };

  LOCK(::cs_main);
  Fixture f;
  FatalRec fatal;
  f.csm->SetNotifications(&fatal);
  ThrowingConnectSink sink;
  f.csm->SetCommitSink(&sink);
  f.init_and_build();
  sink.throw_on = f.c4;

  BOOST_REQUIRE_NO_THROW(f.feed_competing());
  BOOST_CHECK_MESSAGE(fatal.fired, "exception escaping OnConnect must raise fatalError");
  BOOST_CHECK_MESSAGE(f.csm->HadFatalError(), "exception escaping OnConnect must latch fatal error");
  const ::CBlockIndex* c4i = f.csm->LookupBlockIndex(f.c4);
  BOOST_REQUIRE(c4i != nullptr);
  BOOST_CHECK_MESSAGE(!(c4i->nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)),
                      "exception in OnConnect is a local fault and must not condemn the block");
}

BOOST_AUTO_TEST_CASE(disconnect_tip_exception_latches_fatal_error) {
  struct ThrowingDisconnectSink : specie::chainstate::IStateCommitSink {
    Result OnConnect(::CBlockIndex&) override { return Result::COMMITTED; }
    Result OnDisconnect(const ::CBlockIndex&) override {
      throw std::runtime_error("simulated disconnect sink exception");
    }
  };

  LOCK(::cs_main);
  Fixture f;
  FatalRec fatal;
  f.csm->SetNotifications(&fatal);
  ThrowingDisconnectSink sink;
  f.csm->SetCommitSink(&sink);
  f.init_and_build();

  BOOST_REQUIRE_NO_THROW(f.feed_competing());
  BOOST_CHECK_MESSAGE(fatal.fired, "exception escaping OnDisconnect must raise fatalError");
  BOOST_CHECK_MESSAGE(f.csm->HadFatalError(), "exception escaping OnDisconnect must latch fatal error");
  BOOST_CHECK(f.csm->GetTip() && f.csm->GetTip()->GetBlockHash() == f.main3);
}

BOOST_AUTO_TEST_SUITE_END()
