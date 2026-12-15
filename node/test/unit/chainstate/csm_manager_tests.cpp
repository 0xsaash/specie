// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Unit tests for the core behavior of the chainstate manager (ChainstateManager), driven through
// the CsmHarness fixture.
// Covers block lookup, locators, active-chain queries, initial-block-download state (including the
// 24-hour tip-age boundary), contextual header checks (difficulty, median-time-past, future
// timestamps), proof-of-work rejection, the regtest-only PoW skip guard, network expiration, common-ancestor and fork finding, chain tips,
// and the cumulative transaction-count consistency predicates.
// Reorg and invalidation cases live in csm_reorg_tests and csm_candidate_tests.

#include "util/csm_setup.h"
#include <chainstate/pow.hpp>
#include <util/time.h>

#include <boost/test/unit_test.hpp>

#include <ctime>
#include <stdexcept>
#include <vector>

using specie::test::CsmHarness;
using specie::test::CsmHeader;
using specie::test::FatalRecorder;
using specie::chainstate::ChainstateManager;
using CM = specie::chainstate::ChainstateManager;

BOOST_AUTO_TEST_SUITE(csm_manager)

BOOST_AUTO_TEST_CASE(lookup_block_index) {
  CsmHarness h;
  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_CHECK(h.Lookup(b1->GetBlockHash()) == b1);

  uint256 fake;
  std::memset(fake.begin(), 0xff, 32);
  BOOST_CHECK(h.Lookup(fake) == nullptr);
}

BOOST_AUTO_TEST_CASE(get_locator) {
  CsmHarness h;
  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  {
    CBlockLocator loc = h.csm->GetLocator();
    BOOST_REQUIRE(!loc.vHave.empty());
    BOOST_CHECK(loc.vHave[0] == b1->GetBlockHash());
  }
  auto* b2 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.Activate();
  {
    CBlockLocator loc = h.csm->GetLocator(b1);
    BOOST_REQUIRE(!loc.vHave.empty());
    BOOST_CHECK(loc.vHave[0] == b1->GetBlockHash());
  }
  BOOST_CHECK(b2 == h.Tip());
}

BOOST_AUTO_TEST_CASE(get_locator_structure) {
  CsmHarness h;
  for (int i = 1; i <= 25; ++i) {
    auto* p = h.Accept(CsmHeader(h.Tip()->GetBlockHash(), h.base_time + 600u * i, i, h.powbits));
    BOOST_REQUIRE(p);
    h.Activate();
  }
  BOOST_REQUIRE_EQUAL(h.Tip()->nHeight, 25);

  CBlockLocator loc = h.csm->GetLocator();
  BOOST_REQUIRE(!loc.vHave.empty());
  BOOST_CHECK(loc.vHave[0] == h.Tip()->GetBlockHash());

  const size_t checkN = std::min<size_t>(11, loc.vHave.size());
  for (size_t i = 1; i < checkN; ++i) {
    const ::CBlockIndex* prev = h.Lookup(loc.vHave[i - 1]);
    const ::CBlockIndex* cur = h.Lookup(loc.vHave[i]);
    BOOST_REQUIRE(prev && cur);
    BOOST_CHECK_EQUAL(cur->nHeight, prev->nHeight - 1);
  }

  bool has_genesis = false;
  for (const auto& e : loc.vHave)
    if (e == h.genesis_hash)
      has_genesis = true;
  BOOST_CHECK(has_genesis);
}

BOOST_AUTO_TEST_CASE(is_on_active_chain) {
  CsmHarness h;
  BOOST_CHECK(h.csm->IsOnActiveChain(h.Tip()));
  BOOST_CHECK(!h.csm->IsOnActiveChain(nullptr));

  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_CHECK(h.csm->IsOnActiveChain(a1));

  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 700, 2, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a1);
  BOOST_CHECK(!h.csm->IsOnActiveChain(b1));
}

BOOST_AUTO_TEST_CASE(get_block_at_height) {
  CsmHarness h;
  const ::CBlockIndex* g = h.csm->GetBlockAtHeight(0);
  BOOST_REQUIRE(g != nullptr);
  BOOST_CHECK(g->GetBlockHash() == h.genesis_hash);

  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_CHECK(h.csm->GetBlockAtHeight(1) == b1);
  BOOST_CHECK(h.csm->GetBlockAtHeight(-1) == nullptr);
  BOOST_CHECK(h.csm->GetBlockAtHeight(999) == nullptr);
}

BOOST_AUTO_TEST_CASE(block_count_and_chain_height) {
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  ChainstateManager empty(*params);
  LOCK(::cs_main);
  BOOST_CHECK_EQUAL(empty.GetBlockCount(), 0u);
  BOOST_CHECK_EQUAL(empty.GetChainHeight(), -1);

  CsmHarness h;
  BOOST_CHECK_EQUAL(h.csm->GetBlockCount(), 1u);
  BOOST_CHECK_EQUAL(h.csm->GetChainHeight(), 0);

  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.Activate();
  BOOST_CHECK_EQUAL(h.csm->GetBlockCount(), 3u);
  BOOST_CHECK_EQUAL(h.csm->GetChainHeight(), 2);
}

BOOST_AUTO_TEST_CASE(find_fork) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  auto* a3 = h.Accept(CsmHeader(a2->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a3);
  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 700, 11, h.powbits));
  auto* b2 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1300, 12, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a3);

  const ::CChain& chain = h.csm->ActiveChain();
  BOOST_CHECK(chain.FindFork(*b2) == h.Lookup(h.genesis_hash));
  BOOST_CHECK(chain.FindFork(*a3) == a3);
}

BOOST_AUTO_TEST_CASE(ibd_states) {
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  ChainstateManager bare(*params);
  LOCK(::cs_main);
  BOOST_CHECK(bare.IsInitialBlockDownload());

  CsmHarness h;
  BOOST_CHECK(h.csm->IsInitialBlockDownload());

  h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_CHECK(h.csm->IsInitialBlockDownload());

  const bool first = h.csm->IsInitialBlockDownload();
  for (int i = 0; i < 5; ++i)
    BOOST_CHECK_EQUAL(h.csm->IsInitialBlockDownload(), first);

  CsmHarness h2;
  const auto nowt = static_cast<uint32_t>(std::time(nullptr));
  BOOST_REQUIRE(h2.Accept(CsmHeader(h2.genesis_hash, nowt, 1, h2.powbits)));
  h2.Activate();
  BOOST_CHECK(!h2.csm->IsInitialBlockDownload());
  BOOST_CHECK(!h2.csm->IsInitialBlockDownload());
}

BOOST_AUTO_TEST_CASE(ibd_exit_is_one_way) {
  CsmHarness h;
  BOOST_CHECK(h.csm->IsInitialBlockDownload());

  h.csm->TestJumpOutOfIbd();
  BOOST_CHECK(!h.csm->IsInitialBlockDownload());
  h.csm->TestResetIbd();
  BOOST_CHECK(h.csm->IsInitialBlockDownload());

  const auto nowt = static_cast<uint32_t>(std::time(nullptr));
  auto* recent = h.Accept(CsmHeader(h.genesis_hash, nowt, 1, h.powbits));
  h.Activate();
  BOOST_REQUIRE(!h.csm->IsInitialBlockDownload());
  BOOST_REQUIRE(h.csm->InvalidateBlock(recent->GetBlockHash()));
  BOOST_REQUIRE_EQUAL(h.Tip()->nHeight, 0);
  BOOST_CHECK(!h.csm->IsInitialBlockDownload());
}

BOOST_AUTO_TEST_CASE(ibd_exit_requires_a_tip_newer_than_24_hours) {
  const int64_t now = 1800000000;
  ::SetMockTime(std::chrono::seconds{now});
  struct ResetMock {
    ~ResetMock() { ::SetMockTime(std::chrono::seconds{0}); }
  } reset;
  constexpr int64_t day = 24 * 60 * 60;
  const auto genesis_time = static_cast<uint32_t>(now - 30 * day);

  CsmHarness stale(genesis_time);
  BOOST_REQUIRE(stale.Accept(CsmHeader(stale.genesis_hash, static_cast<uint32_t>(now - day - 600), 1, stale.powbits)));
  stale.Activate();
  BOOST_REQUIRE_EQUAL(stale.Tip()->nHeight, 1);
  BOOST_CHECK_MESSAGE(stale.csm->IsInitialBlockDownload(), "a tip ten minutes older than 24 hours stays in IBD");

  CsmHarness fresh(genesis_time);
  BOOST_REQUIRE(fresh.Accept(CsmHeader(fresh.genesis_hash, static_cast<uint32_t>(now - day + 600), 1, fresh.powbits)));
  fresh.Activate();
  BOOST_REQUIRE_EQUAL(fresh.Tip()->nHeight, 1);
  BOOST_CHECK_MESSAGE(!fresh.csm->IsInitialBlockDownload(), "a tip ten minutes newer than 24 hours leaves IBD");
}

BOOST_AUTO_TEST_CASE(ibd_insufficient_chain_work) {
  CsmHarness h;
  auto& cons = const_cast<specie::chainstate::ConsensusParams&>(h.params->GetConsensus());
  cons.nMinimumChainWork = ArithToUint256(arith_uint256{1000});

  const auto nowt = static_cast<uint32_t>(std::time(nullptr));
  BOOST_REQUIRE(h.Accept(CsmHeader(h.genesis_hash, nowt, 1, h.powbits)));
  h.Activate();
  BOOST_REQUIRE_EQUAL(h.Tip()->nHeight, 1);
  BOOST_CHECK(h.csm->IsInitialBlockDownload());
}

BOOST_AUTO_TEST_CASE(duplicate_invalid_reannounce) {
  CsmHarness h;
  ::CBlockHeader b1 = CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits);
  BOOST_REQUIRE(h.Accept(b1) != nullptr);
  BOOST_REQUIRE(h.csm->InvalidateBlock(b1.GetHash()));

  specie::validation::ValidationState st;
  BOOST_CHECK(h.csm->AcceptBlockHeader(b1, st) == nullptr);
  BOOST_CHECK(!st.IsValid());
  BOOST_CHECK_EQUAL(st.GetRejectReason(), "duplicate");
}

BOOST_AUTO_TEST_CASE(contextual_bad_difficulty) {
  CsmHarness h;
  ::CBlockHeader bad = CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits ^ 1);
  specie::validation::ValidationState st;
  BOOST_CHECK(h.csm->AcceptBlockHeader(bad, st) == nullptr);
  BOOST_CHECK(!st.IsValid());
  BOOST_CHECK_EQUAL(st.GetRejectReason(), "bad-diffbits");
}

BOOST_AUTO_TEST_CASE(contextual_timestamp_too_old) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  ::CBlockHeader old = CsmHeader(a1->GetBlockHash(), h.base_time + 600, 2, h.powbits);
  specie::validation::ValidationState st;
  BOOST_CHECK(h.csm->AcceptBlockHeader(old, st) == nullptr);
  BOOST_CHECK_EQUAL(st.GetRejectReason(), "time-too-old");
}

BOOST_AUTO_TEST_CASE(contextual_timestamp_too_new) {
  CsmHarness h;
  const auto future = static_cast<uint32_t>(std::time(nullptr) + 3 * 3600);
  ::CBlockHeader newh = CsmHeader(h.genesis_hash, future, 1, h.powbits);
  specie::validation::ValidationState st;
  BOOST_CHECK(h.csm->AcceptBlockHeader(newh, st) == nullptr);
  const std::string r = st.GetRejectReason();
  BOOST_CHECK(r == "time-too-new" || r == "time-too-new-absolute");
}

BOOST_AUTO_TEST_CASE(contextual_accepts_within_valid_range) {
  CsmHarness h;
  ::CBlockHeader ok = CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits);
  specie::validation::ValidationState st;
  BOOST_CHECK(h.csm->AcceptBlockHeader(ok, st) != nullptr);
  BOOST_CHECK(st.IsValid());
}

BOOST_AUTO_TEST_CASE(accept_rejects_high_hash) {
  CsmHarness h;
  h.csm->TestSetSkipPoWChecks(false);
  ::CBlockHeader unmined;
  for (int salt = 1;; ++salt) {
    unmined = CsmHeader(h.genesis_hash, h.base_time + 600, salt, h.powbits);
    uint256 pw;
    if (!specie::consensus::CheckProofOfWork(unmined,
                                             unmined.nBits,
                                             *h.params,
                                             specie::crypto::POWVerifyMode::MINING,
                                             &pw))
      break;
  }
  specie::validation::ValidationState st;
  BOOST_CHECK(h.csm->AcceptBlockHeader(unmined, st) == nullptr);
  BOOST_CHECK(!st.IsValid());
  BOOST_CHECK_EQUAL(st.GetRejectReason(), "high-hash");
}

BOOST_AUTO_TEST_CASE(initialize_twice_fails) {
  CsmHarness h;
  ::CBlockHeader genesis2 = CsmHeader(uint256(), h.base_time, 0, h.powbits);
  BOOST_CHECK_MESSAGE(!h.csm->Initialize(genesis2), "a second Initialize on an initialized CSM must fail");
  BOOST_CHECK(h.Tip() && h.Tip()->GetBlockHash() == h.genesis_hash);
}

BOOST_AUTO_TEST_CASE(median_time_span_is_11) {
  BOOST_CHECK_EQUAL(::CBlockIndex::nMedianTimeSpan, 11);
}

BOOST_AUTO_TEST_CASE(check_headers_pow) {
  CsmHarness h;
  std::vector<::CBlockHeader> headers{CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits),
                                      CsmHeader(h.genesis_hash, h.base_time + 1200, 2, h.powbits)};
  BOOST_CHECK(h.csm->CheckHeadersPoW(headers));
  BOOST_CHECK(h.csm->CheckHeadersPoW({}));

  std::vector<::CBlockHeader> many;
  for (int i = 0; i < 100; ++i)
    many.push_back(CsmHeader(h.genesis_hash, h.base_time + i, i, h.powbits));
  BOOST_CHECK(h.csm->CheckHeadersPoW(many));

  h.csm->TestSetSkipPoWChecks(false);
  ::CBlockHeader badpow = CsmHeader(h.genesis_hash, h.base_time + 600, 1, 0x03000001);
  BOOST_CHECK(!h.csm->CheckHeadersPoW({badpow}));
}

BOOST_AUTO_TEST_CASE(skip_pow_network_guard) {
  {
    auto p = specie::chainstate::ChainParams::CreateRegTest();
    ChainstateManager csm(*p);
    BOOST_CHECK_NO_THROW(csm.TestSetSkipPoWChecks(true));
    BOOST_CHECK(csm.TestGetSkipPoWChecks());
    BOOST_CHECK_NO_THROW(csm.TestSetSkipPoWChecks(false));
    BOOST_CHECK(!csm.TestGetSkipPoWChecks());
  }
  {
    auto p = specie::chainstate::ChainParams::CreateMainNet();
    ChainstateManager csm(*p);
    BOOST_CHECK_THROW(csm.TestSetSkipPoWChecks(true), std::runtime_error);
    BOOST_CHECK(!csm.TestGetSkipPoWChecks());
  }
  {
    auto p = specie::chainstate::ChainParams::CreateTestNet();
    ChainstateManager csm(*p);
    BOOST_CHECK_THROW(csm.TestSetSkipPoWChecks(true), std::runtime_error);
  }
  {
    auto p = specie::chainstate::ChainParams::CreateMainNet();
    ChainstateManager csm(*p);
    try {
      csm.TestSetSkipPoWChecks(true);
      BOOST_FAIL("expected a throw");
    } catch (const std::runtime_error& e) {
      const std::string m = e.what();
      BOOST_CHECK(m.find("regtest") != std::string::npos);
      BOOST_CHECK(m.find("PoW") != std::string::npos);
    }
  }
}

BOOST_AUTO_TEST_CASE(network_expiration) {
  CsmHarness h;
  auto& cons = const_cast<specie::chainstate::ConsensusParams&>(h.params->GetConsensus());
  cons.nNetworkExpirationInterval = 3;
  cons.nNetworkExpirationGracePeriod = 1;

  FatalRecorder rec;
  h.csm->SetNotifications(&rec);

  h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_REQUIRE_EQUAL(h.Tip()->nHeight, 1);
  BOOST_CHECK(!rec.fired);

  h.Accept(CsmHeader(h.Tip()->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.Activate();
  BOOST_REQUIRE_EQUAL(h.Tip()->nHeight, 2);
  BOOST_CHECK(!rec.fired);

  h.Accept(CsmHeader(h.Tip()->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 3);
  BOOST_CHECK(rec.fired);
  BOOST_CHECK(rec.message.find("expiration") != std::string::npos);
}

BOOST_AUTO_TEST_CASE(last_common_ancestor_disjoint) {
  auto chain = [](int n) {
    std::vector<::CBlockIndex> v(n);
    for (int i = 0; i < n; ++i) {
      v[i].nHeight = i;
      v[i].pprev = (i ? &v[i - 1] : nullptr);
    }
    return v;
  };
  auto a = chain(6);
  auto b = chain(2);
  BOOST_CHECK(LastCommonAncestor(&a[5], &b[1]) == nullptr);
  BOOST_CHECK(LastCommonAncestor(&a[1], &b[1]) == nullptr);
  BOOST_CHECK(LastCommonAncestor(&a[0], &b[0]) == nullptr);

  auto c = chain(4), d = chain(4);
  for (int i = 0; i < 4; ++i)
    for (int j = 0; j < 4; ++j)
      BOOST_CHECK(LastCommonAncestor(&c[i], &d[j]) == nullptr);

  auto e = chain(50), f = chain(50);
  BOOST_CHECK(LastCommonAncestor(&e[49], &f[49]) == nullptr);
}

BOOST_AUTO_TEST_CASE(chaintips_genesis_only) {
  CsmHarness h;
  auto tips = h.csm->GetChainTips();
  BOOST_REQUIRE_EQUAL(tips.size(), 1u);
  BOOST_CHECK_EQUAL(tips[0].height, 0);
  BOOST_CHECK(tips[0].hash == h.genesis_hash);
  BOOST_CHECK_EQUAL(tips[0].branchlen, 0);
  BOOST_CHECK(tips[0].status == CM::ChainTip::Status::ACTIVE);
}

BOOST_AUTO_TEST_CASE(chaintips_linear) {
  CsmHarness h;
  BOOST_REQUIRE(h.Process(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits)));
  BOOST_REQUIRE(h.Process(CsmHeader(h.Tip()->GetBlockHash(), h.base_time + 1200, 2, h.powbits)));
  auto* b3 = h.Accept(CsmHeader(h.Tip()->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();

  auto tips = h.csm->GetChainTips();
  BOOST_REQUIRE_EQUAL(tips.size(), 1u);
  BOOST_CHECK_EQUAL(tips[0].height, 3);
  BOOST_CHECK(tips[0].hash == b3->GetBlockHash());
  BOOST_CHECK(tips[0].status == CM::ChainTip::Status::ACTIVE);
}

BOOST_AUTO_TEST_CASE(chaintips_simple_fork) {
  CsmHarness h;
  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  auto* b2 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1200, 10, h.powbits));
  h.Activate();
  auto* fork1 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1200, 20, h.powbits));
  h.Activate();

  auto tips = h.csm->GetChainTips();
  BOOST_REQUIRE_EQUAL(tips.size(), 2u);
  const CM::ChainTip *active = nullptr, *fork = nullptr;
  for (const auto& t : tips) {
    if (t.status == CM::ChainTip::Status::ACTIVE)
      active = &t;
    else if (t.status == CM::ChainTip::Status::HEADERS_ONLY)
      fork = &t;
  }
  BOOST_REQUIRE(active && fork);
  BOOST_CHECK(active->hash == b2->GetBlockHash());
  BOOST_CHECK_EQUAL(active->branchlen, 0);
  BOOST_CHECK(fork->hash == fork1->GetBlockHash());
  BOOST_CHECK_EQUAL(fork->height, 2);
  BOOST_CHECK_EQUAL(fork->branchlen, 1);
}

BOOST_AUTO_TEST_CASE(chaintips_multiple_forks) {
  CsmHarness h;
  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.Activate();
  h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 20, h.powbits));
  h.Activate();
  h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 30, h.powbits));
  h.Activate();

  auto tips = h.csm->GetChainTips();
  BOOST_REQUIRE_EQUAL(tips.size(), 3u);
  int active = 0, forks = 0;
  for (const auto& t : tips) {
    if (t.status == CM::ChainTip::Status::ACTIVE) {
      ++active;
      BOOST_CHECK_EQUAL(t.height, 2);
    } else if (t.status == CM::ChainTip::Status::HEADERS_ONLY) {
      ++forks;
      BOOST_CHECK_EQUAL(t.height, 1);
      BOOST_CHECK_EQUAL(t.branchlen, 1);
    }
  }
  BOOST_CHECK_EQUAL(active, 1);
  BOOST_CHECK_EQUAL(forks, 2);
}

BOOST_AUTO_TEST_CASE(chaintips_invalid) {
  CsmHarness h;
  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  auto* b2 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1200, 10, h.powbits));
  h.Activate();
  auto* f1 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1200, 20, h.powbits));
  auto* f2 = h.Accept(CsmHeader(f1->GetBlockHash(), h.base_time + 1800, 21, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == f2);

  BOOST_REQUIRE(h.csm->InvalidateBlock(b2->GetBlockHash()));

  auto tips = h.csm->GetChainTips();
  const CM::ChainTip *invalid = nullptr, *active = nullptr;
  for (const auto& t : tips) {
    if (t.status == CM::ChainTip::Status::INVALID)
      invalid = &t;
    else if (t.status == CM::ChainTip::Status::ACTIVE)
      active = &t;
  }
  BOOST_REQUIRE(invalid && active);
  BOOST_CHECK(invalid->hash == b2->GetBlockHash());
  BOOST_CHECK(active->hash == f2->GetBlockHash());
}

BOOST_AUTO_TEST_CASE(cumulative_count_consistency_holds_and_catches_each_corrupt_shape) {
  using specie::chainstate::CumulativeCountIsConsistent;

  ::CBlockIndex g;
  g.nTx = 0;
  g.m_chain_tx_count = 0;
  BOOST_CHECK_MESSAGE(CumulativeCountIsConsistent(&g),
                      "genesis with both counts 0 is consistent (Specie leaves genesis uncounted)");
  g.nTx = 5;
  g.m_chain_tx_count = 5;
  BOOST_CHECK_MESSAGE(CumulativeCountIsConsistent(&g), "genesis with cumulative == own nTx is consistent");
  g.m_chain_tx_count = 6;
  BOOST_CHECK_MESSAGE(!CumulativeCountIsConsistent(&g),
                      "genesis whose cumulative differs from its own nTx is INCONSISTENT");

  ::CBlockIndex parent;
  parent.nTx = 3;
  parent.m_chain_tx_count = 10;
  ::CBlockIndex child;
  child.pprev = &parent;
  child.nTx = 4;
  child.m_chain_tx_count = 14;
  BOOST_CHECK_MESSAGE(CumulativeCountIsConsistent(&child),
                      "cumulative == own nTx + the parent's CUMULATIVE is consistent");
  child.m_chain_tx_count = 7;
  BOOST_CHECK_MESSAGE(
      !CumulativeCountIsConsistent(&child),
      "own nTx + the parent's OWN nTx is INCONSISTENT -- this is the wrong-field sum, and it is the one a "
      "fixture with parent.nTx == parent.m_chain_tx_count cannot see");
  child.m_chain_tx_count = 15;
  BOOST_CHECK_MESSAGE(!CumulativeCountIsConsistent(&child),
                      "an off-by-one running sum is INCONSISTENT -- the mis-summed cumulative count class");
  child.m_chain_tx_count = 4;
  BOOST_CHECK_MESSAGE(!CumulativeCountIsConsistent(&child),
                      "a cumulative equal to own nTx alone, with the parent's sum dropped, is INCONSISTENT");

  ::CBlockIndex bodyless;
  bodyless.pprev = &parent;
  bodyless.nTx = 0;
  bodyless.m_chain_tx_count = 0;
  BOOST_CHECK_MESSAGE(CumulativeCountIsConsistent(&bodyless), "a body-less block with cumulative 0 is consistent");
  bodyless.m_chain_tx_count = 3;
  BOOST_CHECK_MESSAGE(
      !CumulativeCountIsConsistent(&bodyless),
      "a body-less block carrying its PARENT's count is INCONSISTENT -- wrongly propagated, and the exact "
      "shape that would otherwise only bite a later reconsiderblock");

  ::CBlockIndex uncounted_parent;
  uncounted_parent.nTx = 2;
  uncounted_parent.m_chain_tx_count = 0;
  ::CBlockIndex below;
  below.pprev = &uncounted_parent;
  below.nTx = 2;
  below.m_chain_tx_count = 0;
  BOOST_CHECK_MESSAGE(CumulativeCountIsConsistent(&below),
                      "an unknown parent count leaves the cumulative at 0, which is consistent");
  below.m_chain_tx_count = 2;
  BOOST_CHECK_MESSAGE(!CumulativeCountIsConsistent(&below),
                      "claiming a nonzero cumulative while the parent's count is unknown is INCONSISTENT");

  BOOST_CHECK_MESSAGE(!CumulativeCountIsConsistent(nullptr), "a null index is never consistent");
}

BOOST_AUTO_TEST_CASE(count_predicates_keep_64_bit_arithmetic_across_the_32_bit_boundary) {
  using specie::chainstate::ArrivingCountIsUnsetOrCorrect;
  using specie::chainstate::CumulativeCountIsConsistent;

  constexpr uint64_t k32 = 4294967296ull;

  ::CBlockIndex parent;
  parent.nTx = 1;
  parent.m_chain_tx_count = k32 - 1;
  ::CBlockIndex child;
  child.pprev = &parent;
  child.nTx = 1;
  child.m_chain_tx_count = k32;

  BOOST_CHECK_MESSAGE(
      ArrivingCountIsUnsetOrCorrect(&child),
      "a correct cumulative of 2^32 must be accepted -- a 32-bit sum wraps it to 0 and rejects a valid chain");
  BOOST_CHECK_MESSAGE(CumulativeCountIsConsistent(&child), "same boundary through the invariant-6 predicate");

  child.m_chain_tx_count = k32 + 1;
  BOOST_CHECK_MESSAGE(!ArrivingCountIsUnsetOrCorrect(&child), "2^32 + 1 is not the running sum and must be rejected");
  BOOST_CHECK_MESSAGE(!CumulativeCountIsConsistent(&child), "same, through the invariant-6 predicate");

  ::CBlockIndex big_parent;
  big_parent.nTx = 7;
  big_parent.m_chain_tx_count = k32 * 3 + 500;
  ::CBlockIndex big_child;
  big_child.pprev = &big_parent;
  big_child.nTx = 11;
  big_child.m_chain_tx_count = k32 * 3 + 511;
  BOOST_CHECK_MESSAGE(ArrivingCountIsUnsetOrCorrect(&big_child), "3*2^32 + 511 is the correct running sum");
  BOOST_CHECK_MESSAGE(CumulativeCountIsConsistent(&big_child), "same, through the invariant-6 predicate");
  big_child.m_chain_tx_count = 511;
  BOOST_CHECK_MESSAGE(!ArrivingCountIsUnsetOrCorrect(&big_child),
                      "the value a 32-bit wrap would yield must NOT be accepted as the running sum");
}

BOOST_AUTO_TEST_CASE(best_header_tie_keeps_the_first_seen_header) {
  CsmHarness h;
  auto* x = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* y = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 700, 2, h.powbits));
  BOOST_REQUIRE(x && y && x->nChainWork == y->nChainWork);
  BOOST_CHECK_MESSAGE(h.csm->GetBestHeader() == x, "an equal-work header does not replace the best header");
  auto* z = h.Accept(CsmHeader(y->GetBlockHash(), h.base_time + 1300, 3, h.powbits));
  BOOST_CHECK_MESSAGE(h.csm->GetBestHeader() == z, "a heavier header becomes the best header");
}

BOOST_AUTO_TEST_SUITE_END()
