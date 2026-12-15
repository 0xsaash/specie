// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks that the fee-model constants VSIZE_REF and WIRE_SIG_LEN agree between the native
// consensus header and the vendored ledger. Each is declared independently in both places and
// drives fee arithmetic. A mismatch would make the fee a node charges differ from the fee it
// validates, a consensus split. static_assert fails the build on drift; a runtime case also
// pins the current values so a change must be deliberate.
#include <consensus/consensus_constants.h>
#include <consensus/ledger.hpp>

#include <boost/test/unit_test.hpp>

static_assert(specie::consensus::VSIZE_REF == (int64_t)specie_core::VSIZE_REF,
              "VSIZE_REF disagrees between consensus_constants.h and the vendored ledger.hpp — the fee a "
              "node charges would differ from the fee it validates (a consensus split)");
static_assert(specie::consensus::WIRE_SIG_LEN == (int64_t)specie_core::WIRE_SIG_LEN,
              "WIRE_SIG_LEN disagrees between consensus_constants.h and the vendored ledger.hpp");

BOOST_AUTO_TEST_SUITE(fee_constant_lockstep)

BOOST_AUTO_TEST_CASE(native_and_vendored_fee_constants_agree) {
  BOOST_CHECK_EQUAL(specie::consensus::WIRE_SIG_LEN, (int64_t)specie_core::WIRE_SIG_LEN);
  BOOST_CHECK_EQUAL(specie::consensus::VSIZE_REF, (int64_t)specie_core::VSIZE_REF);
  BOOST_CHECK_EQUAL(specie::consensus::WIRE_SIG_LEN, 7192);
  BOOST_CHECK_EQUAL(specie::consensus::VSIZE_REF, 7527);
}

BOOST_AUTO_TEST_SUITE_END()
