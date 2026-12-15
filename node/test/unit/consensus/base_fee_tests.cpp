// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the EIP-1559-style base-fee update kernel BaseFeeNext and the fee ABI functions. The
// base fee adjusts multiplicatively with the parent block's fullness against a target of half
// the maximum payload, changes by at most 1/8 per block, never falls below the floor, and
// starts at the floor at genesis. Also covers saturation on large deltas, realized fee, the
// security fee schedule, and tx vsize and payload-byte accounting, checked against reference
// and hand-computed values.

#include <consensus/base_fee.h>
#include <consensus/consensus_constants.h>
#include <ledger/ledger_abi.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>

using specie::consensus::BaseFeeNext;

BOOST_AUTO_TEST_SUITE(base_fee)

BOOST_AUTO_TEST_CASE(base_fee_next_kernel) {
  constexpr uint64_t TAU = 16744448;
  constexpr uint64_t MAXP = 33488896;
  constexpr uint64_t FFEE = 2;

  BOOST_CHECK_EQUAL(specie::consensus::TARGET_PAYLOAD_BYTES, static_cast<int64_t>(TAU));
  BOOST_CHECK_EQUAL(specie::consensus::BASE_FEE_GENESIS, static_cast<int64_t>(FFEE));

  BOOST_CHECK_EQUAL(BaseFeeNext(1000, TAU, 0), 1000u);
  BOOST_CHECK_EQUAL(BaseFeeNext(1000000, TAU, 0), 1000000u);

  BOOST_CHECK_EQUAL(BaseFeeNext(FFEE, 0, 0), FFEE);

  BOOST_CHECK_EQUAL(BaseFeeNext(1000000, MAXP, 0), 1000000u + 1000000u / 8);
  BOOST_CHECK_EQUAL(BaseFeeNext(1000000, 0, 0), 1000000u - 1000000u / 8);

  BOOST_CHECK_EQUAL(BaseFeeNext(FFEE, MAXP, 0), 3u);

  BOOST_CHECK_GE(BaseFeeNext(1000000, TAU + 100000, 0), BaseFeeNext(1000000, TAU, 0));
  BOOST_CHECK_LE(BaseFeeNext(1000000, TAU - 100000, 0), BaseFeeNext(1000000, TAU, 0));

  BOOST_CHECK_GE(BaseFeeNext(FFEE, 0, 0), FFEE);
  BOOST_CHECK_GE(BaseFeeNext(3, 0, 0), FFEE);
  BOOST_CHECK_GE(BaseFeeNext(FFEE, MAXP, 0), FFEE);

  constexpr uint64_t TAUL = 256;
  BOOST_CHECK_EQUAL(specie::consensus::TARGET_LOAD, TAUL);
  BOOST_CHECK_EQUAL(BaseFeeNext(1000, 0, TAUL), 1000u);
  BOOST_CHECK_GT(BaseFeeNext(1000, 0, 512), 1000u);
  BOOST_CHECK_LT(BaseFeeNext(1000, 0, 100), 1000u);
  BOOST_CHECK_GT(BaseFeeNext(1000, 0, 512), BaseFeeNext(1000, 0, 0));

  BOOST_CHECK_EQUAL(BaseFeeNext(1000, 2048, 0, 2048), 1000u);
  BOOST_CHECK_GT(BaseFeeNext(2, 4485, 0, 2048), 2u);
  BOOST_CHECK_LE(BaseFeeNext(100, 50, 0, 2048), 100u);
  BOOST_CHECK_LT(BaseFeeNext(1000000, 4485, 0), 1000000u);
}

BOOST_AUTO_TEST_CASE(base_fee_next_saturates_on_a_128bit_delta) {
  const uint64_t TAUL = specie::consensus::TARGET_LOAD;
  const uint64_t BFMAX = specie::consensus::BASE_FEE_MAX;
  const uint64_t b = uint64_t{1} << 63;
  BOOST_CHECK_EQUAL(BaseFeeNext(b, 0, 33 * TAUL), BFMAX);

  BOOST_CHECK_EQUAL(BaseFeeNext(UINT64_MAX - 1, 0, 512), BFMAX);
  BOOST_CHECK_EQUAL(BaseFeeNext(UINT64_MAX, 0, 512), BFMAX);
}

BOOST_AUTO_TEST_CASE(realized_fee_abi) {
  BOOST_CHECK_EQUAL(specie_realized_fee(2, 1, 1, 1), 1u);
  BOOST_CHECK_EQUAL(specie_realized_fee(2, 1, 1, 2), 2u);
  BOOST_CHECK_EQUAL(specie_realized_fee(2, 2, 1, 2), 2u);
  BOOST_CHECK_EQUAL(specie_realized_fee(1000, 1, 1, 2), 1000u);
  BOOST_CHECK_EQUAL(specie_realized_fee(1, 1, 1, 2), 1u);
  BOOST_CHECK_EQUAL(specie_realized_fee(0, 1, 1, 2), 0u);
}

BOOST_AUTO_TEST_CASE(realized_fee_shape_sensitivity) {
  using specie::consensus::VSIZE_REF;
  using specie::consensus::WIRE_SIG_LEN;
  const uint64_t FIXED = 19;
  const uint64_t PER_IN = 8 + 48 + 48 + 4 + (uint64_t)WIRE_SIG_LEN;
  const uint64_t PER_OUT = 8 + 48 + 48;
  BOOST_REQUIRE_EQUAL((uint64_t)VSIZE_REF, FIXED + PER_IN + 2 * PER_OUT);
  auto vsize = [&](uint32_t nin, uint32_t nout) { return FIXED + nin * PER_IN + nout * PER_OUT; };
  auto expected = [&](uint64_t b, uint32_t nin, uint32_t nout) {
    return (uint64_t)((unsigned __int128)b * vsize(nin, nout) / (uint64_t)VSIZE_REF);
  };
  const struct {
    uint64_t b;
    uint32_t nin, nout;
  } K[] = {
      {21000, 2, 2},
      {21000, 3, 1},
      {1000, 2, 2},
      {1000, 3, 1},
      {1000000, 4, 2},
  };
  for (const auto& k : K)
    BOOST_CHECK_MESSAGE(specie_realized_fee(k.b, 1, k.nin, k.nout) == expected(k.b, k.nin, k.nout),
                        "realized_fee(" << k.b << ",v1," << k.nin << "in" << k.nout << "out)");
  BOOST_CHECK_EQUAL(specie_realized_fee(123456, 1, 1, 2), 123456u);
}

// floor(b * vsize / 7527), vsize = 19 + extra + 7300*in + 104*out, extra 156 (v2) or 200 (v3).
BOOST_AUTO_TEST_CASE(realized_fee_above_vsize_ref_pinned) {
  // 21000 * 14827 = 311367000; / 7527 = 41366 rem 5118
  BOOST_CHECK_EQUAL(specie_realized_fee(21000, 1, 2, 2), 41366u);
  // 21000 * 22023 = 462483000; / 7527 = 61443 rem 1539
  BOOST_CHECK_EQUAL(specie_realized_fee(21000, 1, 3, 1), 61443u);
  // 1000 * 14827 / 7527 = 1969 rem 6337
  BOOST_CHECK_EQUAL(specie_realized_fee(1000, 1, 2, 2), 1969u);
  // 1000 * 22023 / 7527 = 2925 rem 6525
  BOOST_CHECK_EQUAL(specie_realized_fee(1000, 1, 3, 1), 2925u);
  // 1000000 * 29427 / 7527 = 3909525 rem 5325
  BOOST_CHECK_EQUAL(specie_realized_fee(1000000, 1, 4, 2), 3909525u);
  // v2: 1000 * 7683 / 7527 = 1020 rem 5460
  BOOST_CHECK_EQUAL(specie_realized_fee(1000, 2, 1, 2), 1020u);
  // v3: 1000 * 7727 / 7527 = 1026 rem 4298
  BOOST_CHECK_EQUAL(specie_realized_fee(1000, 3, 1, 2), 1026u);
  // 2^62 * 14827 overflows 64 bits; the quotient fits.
  BOOST_CHECK_EQUAL(specie_realized_fee(uint64_t{1} << 62, 1, 2, 2), 9084292360199665265ull);
}

// Native kernel at payload target 2048, load target 256, d = 8, floor 2.
BOOST_AUTO_TEST_CASE(base_fee_next_target_2048_pinned) {
  // used == tau
  BOOST_CHECK_EQUAL(BaseFeeNext(1000, 2048, 0, 2048), 1000u);
  // 1000 * 2048 / 16384 = 125
  BOOST_CHECK_EQUAL(BaseFeeNext(1000, 4096, 0, 2048), 1125u);
  BOOST_CHECK_EQUAL(BaseFeeNext(1000, 0, 0, 2048), 875u);
  // 1000 * 1024 / 16384 = 62
  BOOST_CHECK_EQUAL(BaseFeeNext(1000, 3072, 0, 2048), 1062u);
  // 2 * 2437 / 16384 = 0, raised to 1
  BOOST_CHECK_EQUAL(BaseFeeNext(2, 4485, 0, 2048), 3u);
  // 100 * 1998 / 16384 = 12
  BOOST_CHECK_EQUAL(BaseFeeNext(100, 50, 0, 2048), 88u);
  // 1000000 * 1 / 16384 = 61
  BOOST_CHECK_EQUAL(BaseFeeNext(1000000, 2049, 0, 2048), 1000061u);
  // 2 - 1 = 1, clamped to the floor
  BOOST_CHECK_EQUAL(BaseFeeNext(2, 0, 0, 2048), 2u);
  // load steers: 100*256 < 512*2048; 1000 * 256 / 2048 = 125
  BOOST_CHECK_EQUAL(BaseFeeNext(1000, 100, 512, 2048), 1125u);
  // load steers: 2048*256 < 300*2048; 1000 * 44 / 2048 = 21
  BOOST_CHECK_EQUAL(BaseFeeNext(1000, 2048, 300, 2048), 1021u);
}

BOOST_AUTO_TEST_CASE(sec_fee_abi) {
  const uint64_t HALVING = 210000, SIN = 1'000'000;
  BOOST_CHECK_EQUAL(specie_sec_fee(0, SIN), 400u);
  BOOST_CHECK_EQUAL(specie_sec_fee(6 * HALVING - 1, SIN), 400u);
  BOOST_CHECK_EQUAL(specie_sec_fee(6 * HALVING, SIN), 400u);
  BOOST_CHECK_EQUAL(specie_sec_fee(7 * HALVING, SIN), 1200u);
  BOOST_CHECK_EQUAL(specie_sec_fee(11 * HALVING, SIN), 2000u);
  BOOST_CHECK_EQUAL(specie_sec_fee(100 * HALVING, SIN), 2000u);
  BOOST_CHECK_EQUAL(specie_sec_fee(6 * HALVING, 2000), 0u);
}

BOOST_AUTO_TEST_CASE(occupancy_payload_vbytes_and_tx_vsize_are_count_determined) {
  BOOST_CHECK_EQUAL(specie_tx_vsize(1, 1, 2), 7527u);
  BOOST_CHECK_EQUAL(specie_tx_vsize(1, 0, 1), 19u + 104u);
  BOOST_CHECK_EQUAL(specie_tx_vsize(1, 2, 2), 19u + 2u * 7300u + 2u * 104u);
  BOOST_CHECK_EQUAL(specie_tx_vsize(2, 1, 1), 19u + 156u + 7300u + 104u);
  BOOST_CHECK_EQUAL(specie_tx_vsize(3, 1, 1), 19u + 200u + 7300u + 104u);
  BOOST_CHECK(specie_tx_vsize(1, 2, 2) > specie_tx_vsize(1, 1, 2));
  BOOST_CHECK(specie_tx_vsize(1, 1, 3) > specie_tx_vsize(1, 1, 2));
  BOOST_CHECK(specie_tx_vsize(3, 1, 1) > specie_tx_vsize(2, 1, 1));

  BOOST_CHECK_EQUAL(specie_payload_vbytes(1, 0, 0), 13u + 56u);
  BOOST_CHECK_EQUAL(specie_payload_vbytes(2, 0, 0), 13u + 112u);
  const uint64_t v = specie_tx_vsize(1, 1, 2);
  BOOST_CHECK_EQUAL(specie_payload_vbytes(1, v, 0), 13u + 56u + v);
  BOOST_CHECK_EQUAL(specie_payload_vbytes(1, v, 1), 13u + 56u + v + 152u);
}

BOOST_AUTO_TEST_SUITE_END()
