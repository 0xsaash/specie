// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Boundary tests for the coinbase value rule, driven through the production ledger check
// specie_ledger_check_block_view. A block's coinbase sum must equal emission(height) plus the
// security fees of its transactions plus the release fees passed in by the caller. Realized fees
// are burned and must not be claimed. Expected verdicts and fee amounts are pinned literals.
#include <ledger/ledger_abi.h>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <cstring>

namespace {
using specie::tx::Word;

// BlockReject ordinals (node/consensus/ledger.hpp): None = 0, CoinbaseWrongEmission = 1.
constexpr int32_t ACCEPT = 0;
constexpr int32_t WRONG_EMISSION = 1;

// One v1 spend at base fee 2: input 1,000,000, realized floor(2 * 7423 / 7527) = 1,
// security fee 4 bps of 1,000,000 = 400 (epochs 0..6), output 1,000,000 - 401.
constexpr uint64_t BASE_FEE = 2;
constexpr uint64_t IN_AMT = 1000000;
constexpr uint64_t OUT_AMT = 999599;

Word Pat(uint8_t base) {
  Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(base + i);
  return w;
}

Word g_live_input{};
int32_t LiveFn(const uint8_t* c, void*) {
  return std::memcmp(c, g_live_input.data(), 48) == 0 ? 1 : 0;
}

int32_t Check(uint64_t height, uint64_t coinbase_sum, bool with_tx, uint64_t release_fees) {
  SpecieOutputView cb{};
  cb.amount = coinbase_sum;
  const Word cb_owner = Pat(0x30);
  const Word cb_salt = specie::tx::CoinbaseSalt(height, 0);
  std::memcpy(cb.owner, cb_owner.data(), 48);
  std::memcpy(cb.salt, cb_salt.data(), 48);
  cb.index = 0;

  SpecieOutputView in{};
  in.amount = IN_AMT;
  std::memcpy(in.owner, Pat(0xA0).data(), 48);
  std::memcpy(in.salt, Pat(0x11).data(), 48);
  in.index = 10;
  BOOST_REQUIRE(specie::tx::Commitment(IN_AMT, Pat(0xA0), Pat(0x11), g_live_input));

  SpecieOutputView out{};
  out.amount = OUT_AMT;
  std::memcpy(out.owner, Pat(0xC0).data(), 48);
  std::memcpy(out.salt, Pat(0xC1).data(), 48);
  out.index = 11;

  SpecieTxView tx{};
  tx.version = 1;
  tx.fee_max = 1000;
  tx.expiry_height = 2000000;
  tx.inputs = &in;
  tx.n_in = 1;
  tx.outputs = &out;
  tx.n_out = 1;

  SpecieBlockView view{};
  view.coinbase = &cb;
  view.n_coinbase = 1;
  view.txs = with_tx ? &tx : nullptr;
  view.n_txs = with_tx ? 1 : 0;
  int32_t sub = -1;
  return specie_ledger_check_block_view(&view, height, BASE_FEE, LiveFn, nullptr, &sub, nullptr, release_fees);
}

struct Case {
  const char* name;
  uint64_t height;
  bool with_tx;
  uint64_t release_fees;
  uint64_t coinbase_sum;
  int32_t expect;
};

// Release fees at height 1 (8 bps): gross 1,000,000 -> 800; 21,084 -> 16; 100,000,000 -> 80,000.
constexpr Case cases[] = {
    {"height1_emission_only", 1, false, 0, 50000000, ACCEPT},
    {"halving_1", 210000, false, 0, 25000000, ACCEPT},
    {"halving_1_old_emission", 210000, false, 0, 50000000, WRONG_EMISSION},
    {"epoch6_with_sec_fee", 1260000, true, 0, 781650, ACCEPT},
    {"under_claim", 1, false, 0, 49999999, WRONG_EMISSION},
    {"over_claim", 1, false, 0, 50000001, WRONG_EMISSION},
    {"height1_with_sec_fee", 1, true, 0, 50000400, ACCEPT},
    {"sec_fee_omitted", 1, true, 0, 50000000, WRONG_EMISSION},
    {"sec_fee_double_counted", 1, true, 0, 50000800, WRONG_EMISSION},
    {"burned_realized_fee_claimed", 1, true, 0, 50000401, WRONG_EMISSION},
    {"one_release", 1, false, 800, 50000800, ACCEPT},
    {"release_fee_omitted", 1, false, 800, 50000000, WRONG_EMISSION},
    {"release_fee_flat_model", 1, false, 800, 50000002, WRONG_EMISSION},
    {"release_fee_double_paid", 1, false, 800, 50001600, WRONG_EMISSION},
    {"fee_claimed_with_no_release", 1, false, 0, 50000800, WRONG_EMISSION},
    {"three_releases", 1, false, 80816, 50080816, ACCEPT},
    {"mixed_sec_and_release", 1, true, 1600, 50002000, ACCEPT},
    {"mixed_release_part_dropped", 1, true, 1600, 50001200, WRONG_EMISSION},
};
}

BOOST_AUTO_TEST_SUITE(coinbase_value)

BOOST_AUTO_TEST_CASE(release_fee_inputs_pinned) {
  BOOST_CHECK_EQUAL(specie_release_fee(1, 1000000), 800u);
  BOOST_CHECK_EQUAL(specie_release_fee(1, 21084), 16u);
  BOOST_CHECK_EQUAL(specie_release_fee(1, 100000000), 80000u);
  BOOST_CHECK_EQUAL(specie_realized_fee(BASE_FEE, 1, 1, 1), 1u);
  BOOST_CHECK_EQUAL(specie_sec_fee(1, IN_AMT), 400u);
  BOOST_CHECK_EQUAL(specie_sec_fee(1260000, IN_AMT), 400u);
}

BOOST_AUTO_TEST_CASE(reward_and_claim_boundaries) {
  for (const auto& c : cases) {
    const int32_t r = Check(c.height, c.coinbase_sum, c.with_tx, c.release_fees);
    BOOST_CHECK_MESSAGE(r == c.expect, c.name << ": got " << r << " want " << c.expect);
  }
}

BOOST_AUTO_TEST_CASE(coinbase_output_count_bounds) {
  // spec: rule:coinbase — 1 <= n_cb <= MAXCB (2), even when total coinbase value equals emission.
  const uint64_t height = 1;
  const uint64_t em = 50000000;
  auto mk = [&](uint64_t idx, uint64_t amt, uint8_t pat) {
    SpecieOutputView cb{};
    cb.amount = amt;
    const Word owner = Pat(pat);
    const Word salt = specie::tx::CoinbaseSalt(height, idx);
    std::memcpy(cb.owner, owner.data(), 48);
    std::memcpy(cb.salt, salt.data(), 48);
    cb.index = idx;
    return cb;
  };
  SpecieOutputView two[2] = {mk(0, em / 2, 0x30), mk(1, em - em / 2, 0x40)};
  SpecieBlockView v2{};
  v2.coinbase = two;
  v2.n_coinbase = 2;
  int32_t sub = -1;
  BOOST_CHECK_EQUAL(specie_ledger_check_block_view(&v2, height, BASE_FEE, LiveFn, nullptr, &sub, nullptr, 0), ACCEPT);

  SpecieOutputView three[3] = {
      mk(0, em / 3, 0x30),
      mk(1, em / 3, 0x40),
      mk(2, em - 2 * (em / 3), 0x50),
  };
  SpecieBlockView v3{};
  v3.coinbase = three;
  v3.n_coinbase = 3;
  BOOST_CHECK_EQUAL(specie_ledger_check_block_view(&v3, height, BASE_FEE, LiveFn, nullptr, &sub, nullptr, 0),
                    WRONG_EMISSION);
}

BOOST_AUTO_TEST_SUITE_END()
