// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Unit tests for the transaction-less validation functions in specie::validation: ValidationState
// (valid, invalid and error states with reject class, reason and debug text), header chain continuity,
// cumulative header work, and CheckBlockHeader (version floor, rulesVersion, proof of work).
// Also checks that non-canonical headers collide on the null id yet are rejected, so they cannot
// be used as free collision keys.

#include <chain.h>
#include <chainstate/validation.hpp>
#include <chainstate/chainparams.hpp>
#include <arith_uint256.h>

#include <boost/test/unit_test.hpp>
#include <consensus/consensus_constants.h>

#include <string>
#include <vector>

using specie::validation::ValidationState;
using specie::validation::CheckHeadersAreContinuous;
using specie::validation::CalculateHeadersWork;
using specie::validation::CheckBlockHeader;

namespace {
::CBlockHeader MkHeader(int salt, uint32_t nBits = 0x207fffff) {
  ::CBlockHeader h;
  h.nVersion = 1;
  h.rulesVersion = 1;
  h.nTime = 1000 + salt;
  h.nBits = nBits;
  h.nNonce = static_cast<uint32_t>(salt);
  for (int i = 0; i < 32; ++i)
    h.payloadRoot.begin()[i] = static_cast<uint8_t>(0x20 + salt + i);
  return h;
}
}

BOOST_AUTO_TEST_SUITE(csm_validation)

BOOST_AUTO_TEST_CASE(validation_state) {
  {
    ValidationState s;
    BOOST_CHECK(s.IsValid());
    BOOST_CHECK(!s.IsInvalid());
    BOOST_CHECK(!s.IsError());
  }
  using RC = ValidationState::RejectClass;
  {
    ValidationState s;
    BOOST_CHECK(!s.Invalid(RC::CONSENSUS, "bad-header", "test failure"));
    BOOST_CHECK(s.IsInvalid() && !s.IsValid() && !s.IsError());
    BOOST_CHECK(s.GetRejectClass() == RC::CONSENSUS);
    BOOST_CHECK_EQUAL(s.GetRejectReason(), "bad-header");
    BOOST_CHECK_EQUAL(s.GetDebugMessage(), "test failure");
  }
  {
    ValidationState s;
    s.Invalid(RC::TIME_FUTURE, "bad-block");
    BOOST_CHECK(s.GetRejectClass() == RC::TIME_FUTURE);
    BOOST_CHECK_EQUAL(s.GetRejectReason(), "bad-block");
    BOOST_CHECK_EQUAL(s.GetDebugMessage(), "");
  }
  {
    ValidationState s;
    BOOST_CHECK(!s.Error("disk-failure", "I/O error"));
    BOOST_CHECK(s.IsError() && !s.IsValid() && !s.IsInvalid());
    BOOST_CHECK(s.GetRejectClass() == RC::STORAGE);
    BOOST_CHECK_EQUAL(s.GetRejectReason(), "disk-failure");
    BOOST_CHECK_EQUAL(s.GetDebugMessage(), "I/O error");
  }
}

BOOST_AUTO_TEST_CASE(headers_are_continuous) {
  BOOST_CHECK(CheckHeadersAreContinuous({}));
  BOOST_CHECK(CheckHeadersAreContinuous({MkHeader(1)}));

  auto h1 = MkHeader(1), h2 = MkHeader(2), h3 = MkHeader(3);
  h2.hashPrevBlock = h1.GetHash();
  h3.hashPrevBlock = h2.GetHash();
  BOOST_CHECK(CheckHeadersAreContinuous({h1, h2}));
  BOOST_CHECK(CheckHeadersAreContinuous({h1, h2, h3}));

  BOOST_CHECK(!CheckHeadersAreContinuous({MkHeader(1), MkHeader(2)}));
  auto g3 = MkHeader(3);
  BOOST_CHECK(!CheckHeadersAreContinuous({h1, h2, g3}));

  std::vector<::CBlockHeader> chain{MkHeader(0)};
  for (int i = 1; i < 100; ++i) {
    auto n = MkHeader(i);
    n.hashPrevBlock = chain.back().GetHash();
    chain.push_back(n);
  }
  BOOST_CHECK(CheckHeadersAreContinuous(chain));
}

BOOST_AUTO_TEST_CASE(headers_work) {
  BOOST_CHECK(CalculateHeadersWork({}) == 0);

  auto easy = MkHeader(1, 0x1d00ffff);
  BOOST_CHECK(CalculateHeadersWork({easy}) > 0);

  const arith_uint256 one = CalculateHeadersWork({easy});
  const arith_uint256 two = CalculateHeadersWork({easy, MkHeader(2, 0x1d00ffff)});
  BOOST_CHECK(two > one && two < one * 3);
  BOOST_CHECK_MESSAGE(one == arith_uint256(0x100010001ull), "one 0x1d00ffff header is 0x100010001 work");
  BOOST_CHECK_MESSAGE(two == one * 2, "work sums exactly across headers");
  BOOST_CHECK_MESSAGE(CalculateHeadersWork({MkHeader(1, 0x2200ffff)}) == 0, "an overflowing target adds no work");
  BOOST_CHECK_MESSAGE(CalculateHeadersWork({MkHeader(1, 0x01810000)}) == 0, "a negative target adds no work");

  BOOST_CHECK(CalculateHeadersWork({MkHeader(1, 0x00800000)}) == 0);
  BOOST_CHECK(CalculateHeadersWork({MkHeader(1, 0x00000000)}) == 0);

  auto v1 = MkHeader(1, 0x1d00ffff), bad = MkHeader(2, 0x00000000), v2 = MkHeader(3, 0x1d00ffff);
  BOOST_CHECK(CalculateHeadersWork({v1, bad, v2}) == CalculateHeadersWork({v1}) + CalculateHeadersWork({v2}));

  BOOST_CHECK(CalculateHeadersWork({MkHeader(1, 0x1c00ffff)}) > CalculateHeadersWork({MkHeader(1, 0x1d00ffff)}));

  ::CBlockIndex idx;
  idx.nBits = 0x1d00ffff;
  BOOST_CHECK(CalculateHeadersWork({MkHeader(1, 0x1d00ffff)}) == GetBlockProof(idx));
}

BOOST_AUTO_TEST_CASE(check_block_header_version) {
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  {
    ValidationState s;
    auto h = MkHeader(1);
    h.nVersion = 0;
    BOOST_CHECK(!CheckBlockHeader(h, *params, s));
    BOOST_CHECK_EQUAL(s.GetRejectReason(), "bad-version");
    BOOST_CHECK(s.GetDebugMessage().find("version too old") != std::string::npos);
  }
  {
    ValidationState s;
    auto h = MkHeader(1);
    h.nVersion = -1;
    BOOST_CHECK(!CheckBlockHeader(h, *params, s));
    BOOST_CHECK_EQUAL(s.GetRejectReason(), "bad-version");
  }
  for (int32_t bad_v : {2, 7}) {
    ValidationState s;
    auto h = MkHeader(1);
    h.nVersion = bad_v;
    BOOST_CHECK(!CheckBlockHeader(h, *params, s));
    BOOST_CHECK_EQUAL(s.GetRejectReason(), "bad-version");
  }
  {
    ValidationState s;
    auto h = MkHeader(1);
    h.nVersion = 1;
    if (!CheckBlockHeader(h, *params, s))
      BOOST_CHECK(s.GetRejectReason() != "bad-version");
  }
}

BOOST_AUTO_TEST_CASE(check_block_header_bad_pow) {
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  {
    ValidationState s;
    auto h = MkHeader(1, 0x03000001);
    h.nVersion = 1;
    BOOST_CHECK(!CheckBlockHeader(h, *params, s));
    BOOST_CHECK_EQUAL(s.GetRejectReason(), "high-hash");
  }
}

BOOST_AUTO_TEST_CASE(check_block_header_rules_version) {
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const uint32_t RV = static_cast<uint32_t>(specie::consensus::RULES_VERSION);

  for (uint32_t bad : {RV + 1, 0u}) {
    ValidationState s;
    auto h = MkHeader(1);
    h.rulesVersion = bad;
    BOOST_CHECK_MESSAGE(!CheckBlockHeader(h, *params, s), "rulesVersion=" << bad << " must be rejected");
    BOOST_CHECK_EQUAL(s.GetRejectReason(), "bad-rulesversion");
  }

  {
    ValidationState s;
    auto h = MkHeader(1);
    h.rulesVersion = RV;
    if (!CheckBlockHeader(h, *params, s))
      BOOST_CHECK(s.GetRejectReason() != "bad-rulesversion");
  }
}

BOOST_AUTO_TEST_CASE(non_canonical_headers_collide_on_the_null_id_but_are_rejected) {
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  auto mk_noncanon = [](int salt) {
    ::CBlockHeader h = MkHeader(salt);
    for (int i = 0; i < 4; ++i)
      h.stateRoot.begin()[i] = 0xFF;
    return h;
  };
  ::CBlockHeader a = mk_noncanon(1), b = mk_noncanon(2);
  BOOST_REQUIRE_MESSAGE(a.nNonce != b.nNonce, "the two headers genuinely differ");

  BOOST_CHECK_MESSAGE(a.GetHash() == uint256(), "a non-canonical header derives the NULL id");
  BOOST_CHECK_MESSAGE(a.GetHash() == b.GetHash(),
                      "DISTINCT non-canonical headers COLLIDE on that id — free collision keys, no PoW");

  {
    ValidationState s;
    BOOST_CHECK_MESSAGE(!CheckBlockHeader(a, *params, s), "non-canonical header rejected");
  }
  {
    ValidationState s;
    BOOST_CHECK_MESSAGE(!CheckBlockHeader(b, *params, s), "non-canonical header rejected");
  }

  BOOST_CHECK_MESSAGE(!(MkHeader(1).GetHash() == uint256()), "a canonical header has a real, distinct id");
}

BOOST_AUTO_TEST_SUITE_END()
