// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that a block failing to connect is marked invalid and skipped, with no node halt.
// The node falls back to the next-best valid chain, as in Bitcoin's ActivateBestChainStep and
// InvalidBlockFound.
// A commit-sink double rejects exactly one designated block as REJECT_INVALID, the only way to
// exercise the connect-time fallback, since the header-only csm_* suites have no commit sink.

#include "chainstate_manager.hpp"
#include "state_commit_sink.hpp"
#include "chainstate/chainparams.hpp"
#include "chainstate/validation.hpp"
#include <chain.h>
#include <arith_uint256.h>
#include <sync.h>
#include <kernel/cs_main.h>
#include <kernel/notifications_interface.h>

#include <boost/test/unit_test.hpp>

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
struct OneBadSink : specie::chainstate::IStateCommitSink {
  using Result = specie::chainstate::IStateCommitSink::Result;
  uint256 bad;
  Result OnConnect(::CBlockIndex& idx) override {
    return idx.GetBlockHash() == bad ? Result::REJECT_INVALID : Result::COMMITTED;
  }
  Result OnDisconnect(const ::CBlockIndex&) override { return Result::COMMITTED; }
};
struct FailingDisconnectSink : specie::chainstate::IStateCommitSink {
  using Result = specie::chainstate::IStateCommitSink::Result;
  Result OnConnect(::CBlockIndex&) override { return Result::COMMITTED; }
  Result OnDisconnect(const ::CBlockIndex&) override { return Result::REJECT_INVALID; }
};
struct FatalRec : kernel::Notifications {
  bool fired{false};
  void fatalError(const bilingual_str&) override { fired = true; }
};
}

BOOST_AUTO_TEST_SUITE(invalid_block)

BOOST_AUTO_TEST_CASE(connect_reject_falls_back_no_halt) {
  using namespace specie::chainstate;

  const auto params = specie::chainstate::ChainParams::CreateRegTest();
  g_powbits = UintToArith256(params->GetConsensus().powLimit).GetCompact();
  ChainstateManager csm(*params);
  LOCK(::cs_main);
  csm.TestSetSkipPoWChecks(true);
  OneBadSink sink;
  csm.SetCommitSink(&sink);

  const uint32_t t0 = 1700000000u;
  const CBlockHeader genesis = Hdr(uint256(), t0, 0);
  BOOST_REQUIRE_MESSAGE(csm.Initialize(genesis), "Initialize(genesis)");

  uint256 prev = genesis.GetHash();
  for (int k = 1; k <= 3; ++k) {
    specie::validation::ValidationState st;
    CBlockHeader h = Hdr(prev, t0 + 600u * k, k);
    csm.ProcessNewBlockHeader(h, st);
    prev = h.GetHash();
  }
  BOOST_REQUIRE_MESSAGE(csm.GetTip() && csm.GetTip()->nHeight == 3, "main chain at height 3");

  uint256 cprev = genesis.GetHash();
  uint32_t ct = t0;
  std::vector<CBlockHeader> chdr;
  for (int k = 1; k <= 4; ++k) {
    ct += 600u;
    chdr.push_back(Hdr(cprev, ct, 20 + k));
    cprev = chdr.back().GetHash();
  }
  const uint256 c4 = chdr.back().GetHash();
  sink.bad = c4;

  bool last_ok = false;
  for (auto& h : chdr) {
    specie::validation::ValidationState st;
    last_ok = csm.ProcessNewBlockHeader(h, st);
  }

  BOOST_CHECK_MESSAGE(last_ok, "activation that hit the invalid block returned SUCCESS (no fatal halt)");
  BOOST_CHECK_MESSAGE(csm.GetTip() && csm.GetTip()->nHeight == 3,
                      "fell back to a valid height-3 chain (C4 not connected)");
  BOOST_CHECK_MESSAGE(csm.GetTip() && csm.GetTip()->GetBlockHash() != c4, "tip is not the invalid block");

  bool c4_invalid = false;
  for (const auto& t : csm.GetChainTips())
    if (t.hash == c4 && t.status == ChainstateManager::ChainTip::Status::INVALID)
      c4_invalid = true;
  BOOST_CHECK_MESSAGE(c4_invalid, "invalid block C4 reported INVALID by GetChainTips");

  {
    specie::validation::ValidationState st;
    CBlockHeader h = Hdr(csm.GetTip()->GetBlockHash(), t0 + 600u * 9, 40);
    bool ok = csm.ProcessNewBlockHeader(h, st);
    BOOST_CHECK_MESSAGE(ok && csm.GetTip() && csm.GetTip()->nHeight == 4,
                        "node still functional: a valid block extends to height 4");
  }
}

BOOST_AUTO_TEST_CASE(failed_descendants_are_failed_valid_not_child) {
  using namespace specie::chainstate;

  const auto params = specie::chainstate::ChainParams::CreateRegTest();
  g_powbits = UintToArith256(params->GetConsensus().powLimit).GetCompact();
  ChainstateManager csm(*params);
  LOCK(::cs_main);
  csm.TestSetSkipPoWChecks(true);
  OneBadSink sink;
  csm.SetCommitSink(&sink);

  const uint32_t t0 = 1700000000u;
  const CBlockHeader genesis = Hdr(uint256(), t0, 0);
  BOOST_REQUIRE(csm.Initialize(genesis));

  uint256 cprev = genesis.GetHash();
  uint32_t ct = t0;
  std::vector<CBlockHeader> c;
  for (int k = 1; k <= 5; ++k) {
    ct += 600u;
    c.push_back(Hdr(cprev, ct, 20 + k));
    specie::validation::ValidationState st;
    ::CBlockIndex* idx = csm.AcceptBlockHeader(c.back(), st);
    BOOST_REQUIRE_MESSAGE(idx, "header C" << k << " accepted");
    csm.TryAddBlockIndexCandidate(idx);
    cprev = c.back().GetHash();
  }
  sink.bad = c[2].GetHash();

  csm.ActivateBestChain(nullptr);

  const ::CBlockIndex* c3 = csm.LookupBlockIndex(c[2].GetHash());
  const ::CBlockIndex* c5 = csm.LookupBlockIndex(c[4].GetHash());
  BOOST_REQUIRE(c3 && c5);
  BOOST_CHECK_MESSAGE(c3->nStatus & BLOCK_FAILED_VALID, "C3 (the bad block) is FAILED_VALID");
  BOOST_CHECK_MESSAGE((c5->nStatus & BLOCK_FAILED_VALID) && !(c5->nStatus & BLOCK_FAILED_CHILD),
                      "C5 (descendant) is FAILED_VALID, not the retired FAILED_CHILD (parity with Bitcoin Core)");

  CBlockHeader c6 = Hdr(c[4].GetHash(), ct + 600u, 99);
  specie::validation::ValidationState st;
  BOOST_CHECK_MESSAGE(csm.AcceptBlockHeader(c6, st) == nullptr, "header on a failed descendant must be rejected");
  BOOST_CHECK_EQUAL(st.GetRejectReason(), "bad-prevblk");
}

BOOST_AUTO_TEST_CASE(large_work_invalid_fork_sets_best_invalid_and_warns) {
  using namespace specie::chainstate;

  const auto params = specie::chainstate::ChainParams::CreateRegTest();
  g_powbits = UintToArith256(params->GetConsensus().powLimit).GetCompact();
  ChainstateManager csm(*params);
  LOCK(::cs_main);
  csm.TestSetSkipPoWChecks(true);
  OneBadSink sink;
  csm.SetCommitSink(&sink);

  const uint32_t t0 = 1700000000u;
  const CBlockHeader genesis = Hdr(uint256(), t0, 0);
  BOOST_REQUIRE(csm.Initialize(genesis));

  uint256 aprev = genesis.GetHash();
  for (int k = 1; k <= 5; ++k) {
    specie::validation::ValidationState st;
    CBlockHeader h = Hdr(aprev, t0 + 600u * k, k);
    csm.ProcessNewBlockHeader(h, st);
    aprev = h.GetHash();
  }
  BOOST_REQUIRE(csm.GetTip() && csm.GetTip()->nHeight == 5);
  BOOST_CHECK_MESSAGE(!csm.HasLargeWorkInvalidFork(), "no invalid fork yet");

  uint256 bprev = genesis.GetHash();
  uint32_t bt = t0;
  std::vector<CBlockHeader> b;
  for (int k = 1; k <= 15; ++k) {
    bt += 600u;
    b.push_back(Hdr(bprev, bt, 100 + k));
    specie::validation::ValidationState st;
    ::CBlockIndex* idx = csm.AcceptBlockHeader(b.back(), st);
    BOOST_REQUIRE(idx);
    csm.TryAddBlockIndexCandidate(idx);
    bprev = b.back().GetHash();
  }
  sink.bad = b[0].GetHash();

  csm.ActivateBestChain(nullptr);

  BOOST_CHECK_MESSAGE(csm.GetTip() && csm.GetTip()->nHeight == 5, "node stays on the short valid chain height 5");
  const ::CBlockIndex* bi = csm.GetBestInvalid();
  BOOST_REQUIRE_MESSAGE(bi, "m_best_invalid is set after the invalid chain");
  BOOST_CHECK_MESSAGE(bi->GetBlockHash() == b[14].GetHash(),
                      "m_best_invalid tracks the HEAVY invalid leaf B15, not the failing base B1");
  BOOST_CHECK_MESSAGE(csm.HasLargeWorkInvalidFork(),
                      "an invalid chain >6 blocks longer than the tip trips the large-work-invalid-fork alert");
}

BOOST_AUTO_TEST_CASE(short_invalid_fork_does_not_warn) {
  using namespace specie::chainstate;

  const auto params = specie::chainstate::ChainParams::CreateRegTest();
  g_powbits = UintToArith256(params->GetConsensus().powLimit).GetCompact();
  ChainstateManager csm(*params);
  LOCK(::cs_main);
  csm.TestSetSkipPoWChecks(true);
  OneBadSink sink;
  csm.SetCommitSink(&sink);

  const uint32_t t0 = 1700000000u;
  const CBlockHeader genesis = Hdr(uint256(), t0, 0);
  BOOST_REQUIRE(csm.Initialize(genesis));

  uint256 aprev = genesis.GetHash();
  for (int k = 1; k <= 3; ++k) {
    specie::validation::ValidationState st;
    CBlockHeader h = Hdr(aprev, t0 + 600u * k, k);
    csm.ProcessNewBlockHeader(h, st);
    aprev = h.GetHash();
  }
  uint256 bprev = genesis.GetHash();
  uint32_t bt = t0;
  std::vector<CBlockHeader> b;
  for (int k = 1; k <= 4; ++k) {
    bt += 600u;
    b.push_back(Hdr(bprev, bt, 100 + k));
    specie::validation::ValidationState st;
    ::CBlockIndex* idx = csm.AcceptBlockHeader(b.back(), st);
    BOOST_REQUIRE(idx);
    csm.TryAddBlockIndexCandidate(idx);
    bprev = b.back().GetHash();
  }
  sink.bad = b[0].GetHash();
  csm.ActivateBestChain(nullptr);

  BOOST_CHECK(csm.GetBestInvalid());
  BOOST_CHECK_MESSAGE(!csm.HasLargeWorkInvalidFork(), "a fork only ~1 block longer must NOT trip the >6-block alert");
}

namespace {
bool LargeWorkAlertForInvalidForkOfLength(int tip_len, int fork_len) {
  using namespace specie::chainstate;
  const auto params = specie::chainstate::ChainParams::CreateRegTest();
  g_powbits = UintToArith256(params->GetConsensus().powLimit).GetCompact();
  ChainstateManager csm(*params);
  LOCK(::cs_main);
  csm.TestSetSkipPoWChecks(true);
  OneBadSink sink;
  csm.SetCommitSink(&sink);
  const uint32_t t0 = 1700000000u;
  const CBlockHeader genesis = Hdr(uint256(), t0, 0);
  BOOST_REQUIRE(csm.Initialize(genesis));
  uint256 aprev = genesis.GetHash();
  for (int k = 1; k <= tip_len; ++k) {
    specie::validation::ValidationState st;
    CBlockHeader h = Hdr(aprev, t0 + 600u * k, k);
    BOOST_REQUIRE(csm.ProcessNewBlockHeader(h, st));
    aprev = h.GetHash();
  }
  BOOST_REQUIRE(csm.GetTip() && csm.GetTip()->nHeight == tip_len);
  uint256 bprev = genesis.GetHash();
  uint256 b1, bn;
  for (int k = 1; k <= fork_len; ++k) {
    CBlockHeader h = Hdr(bprev, t0 + 600u * k + 7, 100 + k);
    specie::validation::ValidationState st;
    ::CBlockIndex* idx = csm.AcceptBlockHeader(h, st);
    BOOST_REQUIRE(idx);
    csm.TryAddBlockIndexCandidate(idx);
    bprev = h.GetHash();
    if (k == 1)
      b1 = bprev;
    bn = bprev;
  }
  sink.bad = b1;
  csm.ActivateBestChain(nullptr);
  BOOST_REQUIRE(csm.GetTip() && csm.GetTip()->nHeight == tip_len);
  BOOST_REQUIRE(csm.GetBestInvalid() && csm.GetBestInvalid()->GetBlockHash() == bn);
  return csm.HasLargeWorkInvalidFork();
}
}

BOOST_AUTO_TEST_CASE(large_work_invalid_fork_alert_boundary_is_strictly_more_than_six_blocks) {
  BOOST_CHECK_MESSAGE(!LargeWorkAlertForInvalidForkOfLength(5, 11),
                      "an invalid fork exactly six blocks of work ahead of the tip does not trip the alert");
  BOOST_CHECK_MESSAGE(LargeWorkAlertForInvalidForkOfLength(5, 12),
                      "an invalid fork seven blocks of work ahead of the tip trips the alert");
}

BOOST_AUTO_TEST_CASE(disconnect_failure_during_invalidate_is_fatal_not_silent) {
  using namespace specie::chainstate;

  const auto params = specie::chainstate::ChainParams::CreateRegTest();
  g_powbits = UintToArith256(params->GetConsensus().powLimit).GetCompact();
  ChainstateManager csm(*params);
  LOCK(::cs_main);
  csm.TestSetSkipPoWChecks(true);
  FailingDisconnectSink sink;
  csm.SetCommitSink(&sink);
  FatalRec fatal;
  csm.SetNotifications(&fatal);

  const uint32_t t0 = 1700000000u;
  const CBlockHeader genesis = Hdr(uint256(), t0, 0);
  BOOST_REQUIRE_MESSAGE(csm.Initialize(genesis), "Initialize(genesis)");

  uint256 prev = genesis.GetHash();
  uint256 h1hash;
  for (int k = 1; k <= 3; ++k) {
    specie::validation::ValidationState st;
    CBlockHeader h = Hdr(prev, t0 + 600u * k, k);
    csm.ProcessNewBlockHeader(h, st);
    if (k == 1)
      h1hash = h.GetHash();
    prev = h.GetHash();
  }
  BOOST_REQUIRE_MESSAGE(csm.GetTip() && csm.GetTip()->nHeight == 3, "chain at height 3");

  const bool ok = csm.InvalidateBlock(h1hash);
  BOOST_CHECK_MESSAGE(!ok, "InvalidateBlock reports failure when a disconnect is refused");
  BOOST_CHECK_MESSAGE(fatal.fired,
                      "a refused DisconnectTip during InvalidateBlock must raise fatalError (halt), not return false "
                      "silently and leave the bridge a block behind the tip — the next connect would self-eclipse");
}

BOOST_AUTO_TEST_SUITE_END()
