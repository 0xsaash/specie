// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests CBlockIndex median-time-past and block-proof (work) computation.
// Complements the vendored skiplist tests, which already cover the skiplist, GetAncestor and locator
// logic. Covers GetMedianTimePast (single block, 11-block window, longer chains, unsorted and
// duplicate times) and GetBlockProof (zero, negative and overflowing nBits give zero work, harder
// targets give more work, and work = ~target/(target+1) + 1, pinned to literal values).

#include <chain.h>
#include <arith_uint256.h>

#include <boost/test/unit_test.hpp>

#include <vector>

BOOST_AUTO_TEST_SUITE(csm_blockindex)

BOOST_AUTO_TEST_CASE(median_time_past) {
  {
    CBlockIndex i;
    i.nTime = 1000;
    BOOST_CHECK_EQUAL(i.GetMedianTimePast(), 1000);
  }
  {
    std::vector<CBlockIndex> c(11);
    for (int i = 0; i < 11; ++i) {
      c[i].nTime = 1000 + i * 100;
      if (i)
        c[i].pprev = &c[i - 1];
    }
    BOOST_CHECK_EQUAL(c[10].GetMedianTimePast(), 1500);
  }
  {
    std::vector<CBlockIndex> c(20);
    for (int i = 0; i < 20; ++i) {
      c[i].nTime = 1000 + i * 100;
      if (i)
        c[i].pprev = &c[i - 1];
    }
    BOOST_CHECK_EQUAL(c[19].GetMedianTimePast(), 2400);
  }
  {
    CBlockIndex a, b, d;
    a.nTime = 5000;
    b.nTime = 3000;
    b.pprev = &a;
    d.nTime = 4000;
    d.pprev = &b;
    BOOST_CHECK_EQUAL(d.GetMedianTimePast(), 4000);
  }
  {
    std::vector<CBlockIndex> c(5);
    c[0].nTime = 1000;
    c[1].nTime = 1000;
    c[1].pprev = &c[0];
    c[2].nTime = 2000;
    c[2].pprev = &c[1];
    c[3].nTime = 2000;
    c[3].pprev = &c[2];
    c[4].nTime = 3000;
    c[4].pprev = &c[3];
    BOOST_CHECK_EQUAL(c[4].GetMedianTimePast(), 2000);
  }
}

BOOST_AUTO_TEST_CASE(block_proof_work) {
  {
    CBlockIndex i;
    i.nBits = 0x00800000;
    BOOST_CHECK(GetBlockProof(i) == 0);
    i.nBits = 0x00000000;
    BOOST_CHECK(GetBlockProof(i) == 0);
    i.nBits = 0x01000000;
    BOOST_CHECK(GetBlockProof(i) == 0);
  }
  {
    CBlockIndex i;
    i.nBits = 0x1d00ffff;
    BOOST_CHECK(GetBlockProof(i) > 0);
  }
  {
    CBlockIndex easy, hard;
    easy.nBits = 0x1d00ffff;
    hard.nBits = 0x1c00ffff;
    BOOST_CHECK(GetBlockProof(hard) > GetBlockProof(easy));
  }
  {
    CBlockIndex i;
    i.nBits = 0x1d00ffff;
    arith_uint256 t;
    bool neg, over;
    t.SetCompact(i.nBits, &neg, &over);
    BOOST_REQUIRE(!neg && !over && t != 0);
    BOOST_CHECK(GetBlockProof(i) == (~t / (t + 1)) + 1);
    BOOST_CHECK_MESSAGE(GetBlockProof(i) == arith_uint256(0x100010001ull),
                        "the work of one 0x1d00ffff block is 0x100010001, as for Bitcoin's genesis");
  }
  {
    CBlockIndex i;
    i.nBits = 0x2200ffff;
    BOOST_CHECK_MESSAGE(GetBlockProof(i) == 0, "an overflowing compact target gives zero work");
    i.nBits = 0x01810000;
    BOOST_CHECK_MESSAGE(GetBlockProof(i) == 0, "a negative compact target gives zero work");
  }
  {
    CBlockIndex i;
    i.nBits = 0x207fffff;
    BOOST_CHECK(GetBlockProof(i) == 2);
  }
}

BOOST_AUTO_TEST_SUITE_END()
