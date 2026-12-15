// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests how a FOLD reply code is classified (node/specs/FOLD-PRODUCER-STATE-MACHINE.md,
// sections 3 and 9). Zero is success, positive is a permanent consensus fault (halt), and
// negative is retriable. A decode, version or size error must never take the halt sign, and a
// bundle-decode code is a distinct disposition from a transient one. The numeric codes are
// pinned in lockstep with the prover's return-code taxonomy.

#include <consensus/fold/stateless_fold.hpp>

#include <boost/test/unit_test.hpp>

using namespace specie::consensus::fold;

BOOST_AUTO_TEST_SUITE(stateless_fold)

BOOST_AUTO_TEST_CASE(zero_is_success) {
  BOOST_CHECK(ClassifyFold(kFoldSuccess) == FoldDisposition::Success);
  BOOST_CHECK(ClassifyFold(0) == FoldDisposition::Success);
}

BOOST_AUTO_TEST_CASE(positive_is_permanent) {
  for (int32_t rc : {1, 2, 5, 7, 100, 2147483647}) {
    BOOST_CHECK_MESSAGE(ClassifyFold(rc) == FoldDisposition::Permanent, "rc " << rc << " must be Permanent");
  }
}

BOOST_AUTO_TEST_CASE(transient_code_is_transient) {
  BOOST_CHECK(ClassifyFold(kFoldTransient) == FoldDisposition::Transient);
}

BOOST_AUTO_TEST_CASE(bundle_decode_code_is_its_own_disposition) {
  BOOST_CHECK(ClassifyFold(kFoldBundleDecode) == FoldDisposition::BundleDecode);
  BOOST_CHECK(kFoldBundleDecode < 0);
  BOOST_CHECK(ClassifyFold(kFoldBundleDecode) != FoldDisposition::Transient);
  BOOST_CHECK(ClassifyFold(kFoldBundleDecode) != FoldDisposition::Permanent);
}

BOOST_AUTO_TEST_CASE(no_negative_rc_is_ever_permanent) {
  for (int32_t rc : {-1, -2, -3, -42, -1000, -2147483647 - 1}) {
    BOOST_CHECK_MESSAGE(ClassifyFold(rc) != FoldDisposition::Permanent,
                        "negative rc " << rc << " must never be Permanent (3: decode/size errors never HALT)");
  }
  BOOST_CHECK(ClassifyFold(-99) == FoldDisposition::Transient);
}

BOOST_AUTO_TEST_CASE(rc_codes_match_prover_fold_rc_taxonomy) {
  static_assert(kFoldRcCodesFrozenWithProver, "rc codes must be frozen against prover 6.1 (fold_rc.rs P1.d)");

  BOOST_CHECK_EQUAL(kFoldBundleDecode, -10);
  BOOST_CHECK_EQUAL(kFoldTransient, -11);
  BOOST_CHECK(ClassifyFold(-10) == FoldDisposition::BundleDecode);
  BOOST_CHECK(ClassifyFold(-11) == FoldDisposition::Transient);

  BOOST_CHECK_EQUAL(kFoldHaltSRootMismatch, 10);
  BOOST_CHECK_EQUAL(kFoldHaltProveFailedDeterministic, 15);
  for (int32_t rc : {kFoldHaltSRootMismatch,
                     kFoldHaltStaleRegNull,
                     kFoldHaltReleasePiGate,
                     kFoldHaltStateRootUnreachable,
                     kFoldHaltBindingFailed,
                     kFoldHaltProveFailedDeterministic}) {
    BOOST_CHECK_MESSAGE(ClassifyFold(rc) == FoldDisposition::Permanent, "halt rc " << rc << " must be Permanent");
  }

  for (int32_t live_opcode : {2, 4, 5, 6, 7}) {
    BOOST_CHECK(live_opcode < kFoldHaltSRootMismatch);
    BOOST_CHECK(ClassifyFold(live_opcode) == FoldDisposition::Permanent);
  }
}

BOOST_AUTO_TEST_SUITE_END()
