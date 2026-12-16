// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// csm_header_reject_tests: the reject side of ChainstateManager::AcceptBlockHeader.
// Checks the early-return rejections: fake genesis, orphan headers, known-invalid re-announcements,
// non-canonical headers, children of failed blocks, and the context-free field checks (nVersion,
// rulesVersion), which still run when the test harness skips the PoW recompute. Each reject pins its
// reason and its reject class, since the class decides how the sending peer is treated.
// Full PoW rejects and difficulty or timestamp contextual rejects are tested elsewhere.

#include "util/csm_setup.h"

#include <boost/test/unit_test.hpp>

using specie::test::CsmHarness;
using specie::test::CsmHeader;
using RC = specie::validation::ValidationState::RejectClass;

BOOST_AUTO_TEST_SUITE(csm_header_reject)

BOOST_AUTO_TEST_CASE(fake_genesis_rejected) {
  CsmHarness h;
  const ::CBlockHeader fake = CsmHeader(uint256(), h.base_time, 7, h.powbits);
  BOOST_REQUIRE(fake.GetHash() != h.genesis_hash);

  specie::validation::ValidationState st;
  BOOST_CHECK_MESSAGE(h.csm->AcceptBlockHeader(fake, st) == nullptr, "fake genesis is rejected");
  BOOST_CHECK_EQUAL(st.GetRejectReason(), "bad-genesis");
  BOOST_CHECK(st.GetRejectClass() == RC::CONSENSUS);
  BOOST_CHECK_EQUAL(h.csm->GetBlockCount(), 1u);
}

// spec: rule:headervalid
BOOST_AUTO_TEST_CASE(orphan_header_rejected) {
  CsmHarness h;
  const uint256 unknown_prev = CsmHeader(uint256(), h.base_time, 999, h.powbits).GetHash();
  const ::CBlockHeader orphan = CsmHeader(unknown_prev, h.base_time + 600, 3, h.powbits);

  specie::validation::ValidationState st;
  BOOST_CHECK_MESSAGE(h.csm->AcceptBlockHeader(orphan, st) == nullptr, "orphan header is rejected");
  BOOST_CHECK_EQUAL(st.GetRejectReason(), "prev-blk-not-found");
  BOOST_CHECK_MESSAGE(
      st.GetRejectClass() == RC::MISSING_PREV,
      "an orphan header is MISSING_PREV (fetch the parent), not a consensus fault that punishes the peer");
  BOOST_CHECK(h.Lookup(orphan.GetHash()) == nullptr);
}

BOOST_AUTO_TEST_CASE(duplicate_valid_header_returns_existing) {
  CsmHarness h;
  const ::CBlockHeader child = CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits);

  specie::validation::ValidationState st1;
  ::CBlockIndex* first = h.csm->AcceptBlockHeader(child, st1);
  BOOST_REQUIRE_MESSAGE(first != nullptr, "first accept of a valid child succeeds");

  specie::validation::ValidationState st2;
  ::CBlockIndex* again = h.csm->AcceptBlockHeader(child, st2);
  BOOST_CHECK_MESSAGE(again == first, "re-accepting the same valid header returns the existing index");
  BOOST_CHECK(st2.IsValid());
  BOOST_CHECK_EQUAL(h.csm->GetBlockCount(), 2u);
}

BOOST_AUTO_TEST_CASE(known_invalid_header_reannounce_rejected) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a1);

  BOOST_REQUIRE(h.csm->InvalidateBlock(a1->GetBlockHash()));

  const ::CBlockHeader a1_again = CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits);
  BOOST_REQUIRE(a1_again.GetHash() == a1->GetBlockHash());

  specie::validation::ValidationState st;
  ::CBlockIndex* re = h.csm->AcceptBlockHeader(a1_again, st);
  BOOST_CHECK_MESSAGE(re == nullptr, "a known-invalid header is rejected on re-announce, not returned");
  BOOST_CHECK_EQUAL(st.GetRejectReason(), "duplicate");
  BOOST_CHECK(st.GetRejectClass() == RC::CACHED_INVALID);
}

BOOST_AUTO_TEST_CASE(descendant_of_invalidated_block_is_duplicate_on_reannounce_and_bad_prevblk_for_new_child) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  BOOST_REQUIRE(a1 && a2);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a2);

  BOOST_REQUIRE(h.csm->InvalidateBlock(a1->GetBlockHash()));
  BOOST_REQUIRE_MESSAGE(a2->nStatus & BLOCK_FAILED_VALID, "the invalidation reaches the descendant A2");

  specie::validation::ValidationState st_dup;
  BOOST_CHECK(h.csm->AcceptBlockHeader(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits), st_dup) ==
              nullptr);
  BOOST_CHECK_EQUAL(st_dup.GetRejectReason(), "duplicate");
  BOOST_CHECK(st_dup.GetRejectClass() == RC::CACHED_INVALID);

  const ::CBlockHeader a3 = CsmHeader(a2->GetBlockHash(), h.base_time + 1800, 3, h.powbits);
  specie::validation::ValidationState st_child;
  BOOST_CHECK(h.csm->AcceptBlockHeader(a3, st_child) == nullptr);
  BOOST_CHECK_EQUAL(st_child.GetRejectReason(), "bad-prevblk");
  BOOST_CHECK(st_child.GetRejectClass() == RC::CONSENSUS);
  BOOST_CHECK_MESSAGE(h.Lookup(a3.GetHash()) == nullptr, "a child of a failed block is never indexed");
}

BOOST_AUTO_TEST_CASE(distinct_non_canonical_headers_share_the_null_id_and_are_all_rejected) {
  CsmHarness h;
  auto make_non_canonical = [&](int salt) {
    ::CBlockHeader hdr = CsmHeader(h.genesis_hash, h.base_time + 600, salt, h.powbits);
    for (int i = 0; i < 4; ++i)
      hdr.stateRoot.begin()[i] = 0xFF;
    return hdr;
  };
  const ::CBlockHeader a = make_non_canonical(1);
  const ::CBlockHeader b = make_non_canonical(2);

  BOOST_REQUIRE_MESSAGE(a.Serialize() != b.Serialize(), "the two non-canonical headers are distinct");
  BOOST_CHECK_MESSAGE(a.GetHash() == uint256() && b.GetHash() == uint256(),
                      "every non-canonical header derives the null id (PowHash cannot answer -> uint256())");
  specie::validation::ValidationState sa, sb;
  BOOST_CHECK_MESSAGE(h.csm->AcceptBlockHeader(a, sa) == nullptr, "non-canonical header a rejected");
  BOOST_CHECK_MESSAGE(h.csm->AcceptBlockHeader(b, sb) == nullptr, "non-canonical header b rejected");
  BOOST_CHECK_EQUAL(sa.GetRejectReason(), "high-hash");
  BOOST_CHECK_EQUAL(sb.GetRejectReason(), "high-hash");
  BOOST_CHECK(sa.GetRejectClass() == RC::CONSENSUS && sb.GetRejectClass() == RC::CONSENSUS);
  BOOST_CHECK_MESSAGE(h.Lookup(uint256()) == nullptr, "the null id is never indexed");
}

BOOST_AUTO_TEST_CASE(skip_pow_seam_still_enforces_field_checks) {
  CsmHarness h;

  const ::CBlockHeader good = CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits);
  BOOST_REQUIRE_MESSAGE(h.Accept(good) != nullptr, "valid-field control is accepted with PoW skipped");

  ::CBlockHeader bad_v = CsmHeader(h.genesis_hash, h.base_time + 600, 11, h.powbits);
  bad_v.nVersion = 0;
  BOOST_REQUIRE(bad_v.GetHash() != good.GetHash());
  specie::validation::ValidationState sv;
  BOOST_CHECK_MESSAGE(h.csm->AcceptBlockHeader(bad_v, sv) == nullptr, "nVersion 0 is rejected even with PoW skipped");
  BOOST_CHECK_EQUAL(sv.GetRejectReason(), "bad-version");
  BOOST_CHECK(sv.GetRejectClass() == RC::CONSENSUS);
  BOOST_CHECK_MESSAGE(h.Lookup(bad_v.GetHash()) == nullptr, "a field-rejected header is never indexed");

  ::CBlockHeader bad_v2 = CsmHeader(h.genesis_hash, h.base_time + 600, 13, h.powbits);
  bad_v2.nVersion = 2;
  BOOST_REQUIRE(bad_v2.GetHash() != good.GetHash());
  specie::validation::ValidationState sv2;
  BOOST_CHECK_MESSAGE(h.csm->AcceptBlockHeader(bad_v2, sv2) == nullptr, "nVersion 2 is rejected even with PoW skipped");
  BOOST_CHECK_EQUAL(sv2.GetRejectReason(), "bad-version");
  BOOST_CHECK(sv2.GetRejectClass() == RC::CONSENSUS);
  BOOST_CHECK_MESSAGE(h.Lookup(bad_v2.GetHash()) == nullptr, "an unsupported-version header is never indexed");

  ::CBlockHeader bad_r = CsmHeader(h.genesis_hash, h.base_time + 600, 12, h.powbits);
  bad_r.rulesVersion = static_cast<uint32_t>(specie::consensus::RULES_VERSION + 1);
  BOOST_REQUIRE(bad_r.GetHash() != good.GetHash());
  specie::validation::ValidationState sr;
  BOOST_CHECK_MESSAGE(h.csm->AcceptBlockHeader(bad_r, sr) == nullptr,
                      "an unknown rulesVersion is rejected even with PoW skipped");
  BOOST_CHECK_EQUAL(sr.GetRejectReason(), "bad-rulesversion");
  BOOST_CHECK_MESSAGE(h.Lookup(bad_r.GetHash()) == nullptr, "a field-rejected header is never indexed");
}

BOOST_AUTO_TEST_SUITE_END()
