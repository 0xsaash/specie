// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the headers-sync PRESYNC state machine (HeadersSyncState) over the ASERT difficulty gate.
// A well-formed mainnet ASERT header chain must sync through presync and redownload, and a
// wrong nBits must abort the sync, including at the anchor height and with extreme timestamps.
// The presync gate is reachable at launch even with zero minimum chain work, because the
// near-chaintip work term can exceed it. No real proof of work is needed; headers only connect.

#include <headerssync.h>

#include <chainstate/block_manager.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/consensus_graft.hpp>

#include <arith_uint256.h>
#include <consensus/params.h>
#include <kernel/chainparams.h>
#include <primitives/block.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <vector>

using specie::chainstate::BlockManager;
using specie::chainstate::GetNextWorkRequired;

namespace {
uint256 Fill(uint8_t s) {
  uint256 w;
  for (int i = 0; i < 32; ++i)
    w.begin()[i] = static_cast<uint8_t>(s + i);
  return w;
}
uint384 Fill384(uint8_t s) {
  uint384 w;
  for (int i = 0; i < 48; ++i)
    w.begin()[i] = static_cast<uint8_t>(s + i);
  return w;
}

CBlockHeader Hdr(const uint256& prev, uint32_t time, uint32_t bits, int k) {
  CBlockHeader h;
  h.nVersion = 1;
  h.hashPrevBlock = prev;
  h.payloadRoot = Fill(static_cast<uint8_t>(0x20 + k));
  h.nTime = time;
  h.nBits = bits;
  h.nNonce = static_cast<uint32_t>(k);
  h.stateRoot = Fill384(static_cast<uint8_t>(0x30 + k));
  h.rulesVersion = 1;
  h.extraNonce = k;
  return h;
}

struct BuiltChain {
  const CBlockIndex* genesis{nullptr};
  std::vector<CBlockHeader> headers;
  arith_uint256 work_at_mid;
  const CBlockIndex* mid{nullptr};
  uint32_t anchor_time{0};
};
BuiltChain BuildAsertChain(BlockManager& bm,
                           const specie::chainstate::ChainParams& mp,
                           int n,
                           const std::vector<uint32_t>& abs_times = {}) {
  const uint32_t mp_pow = UintToArith256(mp.GetConsensus().powLimit).GetCompact();
  const uint32_t t0 = 1700000000u;
  BOOST_REQUIRE(bm.Initialize(Hdr(uint256(), t0, mp_pow, 0)));
  BuiltChain c;
  c.genesis = bm.GetTip();

  const int kTimes[] = {300, 150, 450, 60, 600, 200, 90, 600, 300, 120, 600, 240, 75, 600};
  uint256 prev = c.genesis->GetBlockHash();
  uint32_t t = t0;
  for (int k = 1; k <= n; ++k) {
    const uint32_t bits = GetNextWorkRequired(bm.GetTip(), mp);
    if (abs_times.empty())
      t += static_cast<uint32_t>(kTimes[(k - 1) % 14]);
    else
      t = abs_times[k - 1];
    CBlockIndex* pi = bm.AddToBlockIndex(Hdr(prev, t, bits, k));
    BOOST_REQUIRE(pi);
    bm.SetActiveTip(*pi);
    prev = pi->GetBlockHash();
    c.headers.push_back(pi->GetBlockHeader());
    if (k == n / 2) {
      c.work_at_mid = pi->nChainWork;
      c.mid = pi;
    }
    if (k == mp.GetConsensus().nASERTAnchorHeight)
      c.anchor_time = pi->nTime;
  }
  return c;
}
}

BOOST_AUTO_TEST_SUITE(headerssync_presync_asert)

BOOST_AUTO_TEST_CASE(presync_syncs_valid_asert_chain_aborts_on_wrong_bits) {
  const auto mp = specie::chainstate::ChainParams::CreateMainNet();

  BlockManager bm;
  const BuiltChain chain = BuildAsertChain(bm, *mp, 14);
  BOOST_REQUIRE(chain.headers.size() == 14);
  const uint32_t mp_pow = UintToArith256(mp->GetConsensus().powLimit).GetCompact();
  BOOST_REQUIRE_MESSAGE(chain.headers.back().nBits != mp_pow, "ASERT tightened below powLimit over the chain");

  const Consensus::Params dummy_consensus{};
  const HeadersSyncParams hsp{50, 50};
  const arith_uint256 unreachable_work = ~arith_uint256(0);

  {
    HeadersSyncState hss(0, dummy_consensus, hsp, *chain.genesis, unreachable_work, *mp, -1);
    auto res = hss.ProcessNextHeaders(chain.headers, true);
    BOOST_CHECK_MESSAGE(res.success, "presync accepts a well-formed ASERT header chain");
    BOOST_CHECK_MESSAGE(hss.GetState() == HeadersSyncState::State::PRESYNC,
                        "presync stays in PRESYNC on a valid chain");
    BOOST_CHECK_MESSAGE(res.request_more, "a full message during presync asks for more headers");
  }

  {
    std::vector<CBlockHeader> bad = chain.headers;
    const size_t k = 8;
    BOOST_REQUIRE(bad[k].nBits != mp_pow);
    bad[k].nBits = bad[k].nBits + 1;

    HeadersSyncState hss(0, dummy_consensus, hsp, *chain.genesis, unreachable_work, *mp, -1);
    auto res = hss.ProcessNextHeaders(bad, true);
    BOOST_CHECK_MESSAGE(!res.success, "presync REJECTS a header with the wrong ASERT nBits");
    BOOST_CHECK_MESSAGE(hss.GetState() == HeadersSyncState::State::FINAL, "presync FINALized the aborted sync");
  }

  {
    BOOST_REQUIRE(chain.work_at_mid > arith_uint256(0));
    const HeadersSyncParams hsp_rd{50, 4};
    HeadersSyncState hss(0, dummy_consensus, hsp_rd, *chain.genesis, chain.work_at_mid, *mp, -1);

    const std::vector<CBlockHeader> batch_a(chain.headers.begin(), chain.headers.begin() + 5);
    const std::vector<CBlockHeader> batch_b(chain.headers.begin() + 5, chain.headers.end());

    auto a = hss.ProcessNextHeaders(batch_a, true);
    BOOST_CHECK_MESSAGE(a.success, "presync accepts the first (sub-threshold) batch");
    BOOST_CHECK_MESSAGE(hss.GetState() == HeadersSyncState::State::PRESYNC,
                        "still PRESYNC after a below-threshold batch (presync genuinely entered, not bypassed)");

    auto b = hss.ProcessNextHeaders(batch_b, true);
    BOOST_CHECK_MESSAGE(b.success, "presync accepts the second batch and crosses the threshold");
    BOOST_CHECK_MESSAGE(hss.GetState() == HeadersSyncState::State::REDOWNLOAD,
                        "presync transitioned to REDOWNLOAD once accumulated work crossed min-work");

    auto rd = hss.ProcessNextHeaders(chain.headers, true);
    BOOST_CHECK_MESSAGE(rd.success, "redownload accepts the valid chain through the ASERT gate (no abort)");
    BOOST_REQUIRE_EQUAL(rd.pow_validated_headers.size(), chain.headers.size());
    for (size_t i = 0; i < chain.headers.size(); ++i)
      BOOST_CHECK_MESSAGE(rd.pow_validated_headers[i].GetHash() == chain.headers[i].GetHash(),
                          "released header " << i << " is rebuilt bit for bit, including hashPrevBlock");
  }

  {
    // The work threshold is inclusive in both phases: work exactly equal to the minimum moves
    // presync to REDOWNLOAD, and in redownload releases every buffered header at once.
    BOOST_REQUIRE(chain.mid->nHeight == 7);
    const HeadersSyncParams hsp_rd{50, 4};
    HeadersSyncState hss(0, dummy_consensus, hsp_rd, *chain.genesis, chain.work_at_mid, *mp, -1);
    const std::vector<CBlockHeader> first7(chain.headers.begin(), chain.headers.begin() + 7);
    const std::vector<CBlockHeader> first6(chain.headers.begin(), chain.headers.begin() + 6);

    auto p6 = hss.ProcessNextHeaders(first6, true);
    BOOST_REQUIRE(p6.success);
    BOOST_CHECK_MESSAGE(hss.GetState() == HeadersSyncState::State::PRESYNC,
                        "one header short of min-work stays PRESYNC");

    HeadersSyncState hss7(0, dummy_consensus, hsp_rd, *chain.genesis, chain.work_at_mid, *mp, -1);
    auto p7 = hss7.ProcessNextHeaders(first7, true);
    BOOST_REQUIRE(p7.success);
    BOOST_CHECK_MESSAGE(hss7.GetState() == HeadersSyncState::State::REDOWNLOAD,
                        "work exactly equal to min-work moves presync to REDOWNLOAD");

    if (hss7.GetState() == HeadersSyncState::State::REDOWNLOAD) {
      auto rd = hss7.ProcessNextHeaders(first7, false);
      BOOST_CHECK(rd.success);
      BOOST_CHECK_MESSAGE(rd.pow_validated_headers.size() == 7,
                          "redownload reaching exactly min-work releases all 7 headers, got "
                              << rd.pow_validated_headers.size());
      BOOST_CHECK(hss7.GetState() == HeadersSyncState::State::FINAL);
    }
  }

  {
    const HeadersSyncParams hsp_rd{50, 4};
    HeadersSyncState hss(0, dummy_consensus, hsp_rd, *chain.genesis, chain.work_at_mid, *mp, -1);

    auto p1 = hss.ProcessNextHeaders(chain.headers, true);
    BOOST_REQUIRE(p1.success && hss.GetState() == HeadersSyncState::State::REDOWNLOAD);

    std::vector<CBlockHeader> bad = chain.headers;
    BOOST_REQUIRE(bad.back().nBits != mp_pow);
    bad.back().nBits = bad.back().nBits + 1;
    auto rd = hss.ProcessNextHeaders(bad, true);
    BOOST_CHECK_MESSAGE(!rd.success, "redownload REJECTS a header with the wrong ASERT nBits");
    BOOST_CHECK_MESSAGE(hss.GetState() == HeadersSyncState::State::FINAL, "redownload FINALized the aborted sync");
  }

  {
    BOOST_REQUIRE(chain.mid != nullptr);
    BOOST_REQUIRE(chain.mid->nHeight >= mp->GetConsensus().nASERTAnchorHeight);
    BOOST_REQUIRE(chain.anchor_time != 0);
    const int mid_h = chain.mid->nHeight;
    const std::vector<CBlockHeader> suffix(chain.headers.begin() + mid_h, chain.headers.end());
    BOOST_REQUIRE(!suffix.empty());
    const int64_t anchor_t = static_cast<int64_t>(chain.anchor_time);

    HeadersSyncState hss(0, dummy_consensus, hsp, *chain.mid, unreachable_work, *mp, anchor_t);
    auto res = hss.ProcessNextHeaders(suffix, true);
    BOOST_CHECK_MESSAGE(res.success, "indexed-anchor presync accepts a valid continuation");
    BOOST_CHECK_MESSAGE(hss.GetState() != HeadersSyncState::State::FINAL,
                        "indexed-anchor presync did not abort on a valid continuation");

    HeadersSyncState hss_bad_anchor(0, dummy_consensus, hsp, *chain.mid, unreachable_work, *mp, anchor_t + 100000);
    auto res_ba = hss_bad_anchor.ProcessNextHeaders(suffix, true);
    BOOST_CHECK_MESSAGE(!res_ba.success, "a WRONG anchor time rejects the valid suffix (anchor is load-bearing)");

    std::vector<CBlockHeader> bad = suffix;
    const size_t j = bad.size() - 1;
    BOOST_REQUIRE(bad[j].nBits != mp_pow);
    bad[j].nBits = bad[j].nBits + 1;
    HeadersSyncState hss2(0, dummy_consensus, hsp, *chain.mid, unreachable_work, *mp, anchor_t);
    auto res2 = hss2.ProcessNextHeaders(bad, true);
    BOOST_CHECK_MESSAGE(!res2.success, "indexed-anchor presync REJECTS a wrong-nBits continuation");
  }

  {
    std::vector<CBlockHeader> bad = chain.headers;
    BOOST_REQUIRE_EQUAL(bad[0].nBits, mp_pow);
    bad[0].nBits = mp_pow - 1;
    HeadersSyncState hss(0, dummy_consensus, hsp, *chain.genesis, unreachable_work, *mp, -1);
    auto res = hss.ProcessNextHeaders(bad, true);
    BOOST_CHECK_MESSAGE(!res.success, "presync REJECTS a height-1 (anchor) header with non-powLimit nBits");
  }

  {
    BlockManager bmx;
    const std::vector<uint32_t> times = {1700000000u, 1700000900u, 4200000000u, 4200000600u, 10000u, 11000u};
    const BuiltChain xc = BuildAsertChain(bmx, *mp, 6, times);
    BOOST_REQUIRE(xc.headers.size() == 6);
    BOOST_REQUIRE_MESSAGE(xc.headers[3].nBits == mp_pow, "forward jump clamped block 4 to powLimit");
    BOOST_REQUIRE_MESSAGE(xc.headers[5].nBits != mp_pow, "backward jump floored block 6 below powLimit");

    HeadersSyncState hss(0, dummy_consensus, hsp, *xc.genesis, unreachable_work, *mp, -1);
    auto res = hss.ProcessNextHeaders(xc.headers, true);
    BOOST_CHECK_MESSAGE(res.success, "presync accepts a valid extreme-timestamp chain (gate agrees, no abort)");
    BOOST_CHECK_MESSAGE(hss.GetState() != HeadersSyncState::State::FINAL, "no abort on the extreme chain");

    std::vector<CBlockHeader> bad = xc.headers;
    bad[5].nBits = bad[5].nBits + 1;
    HeadersSyncState hss2(0, dummy_consensus, hsp, *xc.genesis, unreachable_work, *mp, -1);
    auto res2 = hss2.ProcessNextHeaders(bad, true);
    BOOST_CHECK_MESSAGE(!res2.success, "presync still REJECTS a wrong nBits in the extreme-timestamp regime");
  }
}

BOOST_AUTO_TEST_SUITE_END()
