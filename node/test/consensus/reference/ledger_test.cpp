// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Boost.Test unit suite for the C++ ledger (ledger.hpp); header-only Boost, no compiled library.
// Covers the emission schedule, the fee model (realized per-vbyte fee burned, fee ceiling, gross-input
// security fee, floor of 21,000 with the single-output consolidation exemption), the full reject
// taxonomy, and bridge-lock transaction validation.
// It complements check_ledger.cpp, the differential gate that checks this engine against the Rust
// reference.
#define BOOST_TEST_MODULE specie_ledger
#include <boost/test/included/unit_test.hpp>

#include "ledger.hpp"

using namespace specie_core;

namespace {

W12 w(uint32_t tag) {
  W12 x;
  for (int i = 0; i < 12; ++i)
    x[i] = (uint32_t)(((uint64_t)tag * 2654435761u + i) % KB::P);
  return x;
}

Output out(uint64_t amount, uint32_t tag) {
  return Output{amount, w(tag), w(tag + 1000), tag};
}

struct LedgerFixture {
  Params p{F_FEE, FLOOR};
  FeeCtx fx{BASE_FEE_GENESIS, 1};
  uint64_t height = 1;
  uint64_t e = emission(1);
  uint64_t R11 = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
  uint64_t R12 = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 2));
  uint64_t R2v1 = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
  uint64_t R2v0 = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 0));
  StateTree st{32};
  Output coin = out(50000, 1);
  uint64_t S1 = sec_fee(1, 50000);
  uint64_t S2 = sec_fee(1, 2 * 50000);

  LedgerFixture() { st.insert(coin.commit()); }

  Output cbf(uint64_t sec) const {
    Output o{e + sec, w(999), {}};
    coinbase_salt_12(height, 0, o.salt.data());
    return o;
  }
};

}

BOOST_AUTO_TEST_SUITE(emission_schedule)

BOOST_AUTO_TEST_CASE(halving_kat_points) {
  BOOST_CHECK_EQUAL(emission(0), 50000000ull);
  BOOST_CHECK_EQUAL(emission(209999), 50000000ull);
  BOOST_CHECK_EQUAL(emission(210000), 25000000ull);
  BOOST_CHECK_EQUAL(emission(420000), 12500000ull);
  BOOST_CHECK_EQUAL(emission(5250000), 1ull);
  BOOST_CHECK_EQUAL(emission(5460000), 0ull);
}

BOOST_AUTO_TEST_CASE(total_supply_over_h_ge_1) {
  unsigned __int128 total = 0;
  for (uint64_t h = 0; emission(h) > 0; h += HALVING_INTERVAL)
    total += (unsigned __int128)emission(h) * HALVING_INTERVAL;
  total -= emission(0);
  BOOST_CHECK(total == (unsigned __int128)20999947480000ull);
}

BOOST_AUTO_TEST_SUITE_END()

BOOST_AUTO_TEST_SUITE(fee_model)

BOOST_AUTO_TEST_CASE(vsize_and_reference) {
  BOOST_CHECK_EQUAL(VSIZE_REF, 7527ull);
  BOOST_CHECK_EQUAL(VSIZE_REF, WIRE_FIXED + (8 + 48 + 48 + 4 + WIRE_SIG_LEN) + 2 * WIRE_PER_OUTPUT);
  BOOST_CHECK_EQUAL(vsize(1, 1, 2), 7527ull);
  BOOST_CHECK_EQUAL(vsize(1, 1, 1), 7423ull);
  BOOST_CHECK_EQUAL(vsize(2, 1, 1), 7579ull);
  BOOST_CHECK_EQUAL(vsize(1, 4, 2), 29427ull);
  BOOST_CHECK_EQUAL(vsize(3, 1, 1), 7623ull);
  BOOST_CHECK_EQUAL(vsize(3, 1, 1), vsize(1, 1, 1) + 200ull);
  BOOST_CHECK_EQUAL(vsize(3, 1, 0), vsize(1, 1, 0) + 200ull);
}

BOOST_AUTO_TEST_CASE(realized_fee_per_vbyte) {
  BOOST_CHECK_EQUAL(realized_fee(F_FEE, VSIZE_REF), F_FEE);
  BOOST_CHECK_EQUAL(realized_fee(F_FEE, vsize(1, 1, 1)), 1ull);
  BOOST_CHECK_EQUAL(realized_fee(F_FEE, vsize(1, 4, 2)), 7ull);
}

BOOST_AUTO_TEST_CASE(base_fee_update_law) {
  BOOST_CHECK_EQUAL(base_fee_next(1000, TARGET_PAYLOAD, 0), 1000ull);
  BOOST_CHECK_EQUAL(base_fee_next(8000000, MAX_PAYLOAD, 0), 9000000ull);
  BOOST_CHECK_EQUAL(base_fee_next(8000000, 0, 0), 7000000ull);
  BOOST_CHECK_EQUAL(base_fee_next(F_FEE, 0, 0), F_FEE);
  BOOST_CHECK_EQUAL(base_fee_next(1, TARGET_PAYLOAD + 1, 0), 2ull);
  BOOST_CHECK_EQUAL(base_fee_next(BASE_FEE_MAX, MAX_PAYLOAD, 0), BASE_FEE_MAX);
  BOOST_CHECK_EQUAL(base_fee_next(BASE_FEE_MAX - 1, MAX_PAYLOAD, 0), BASE_FEE_MAX);
  BOOST_CHECK_EQUAL(base_fee_next(UINT64_MAX, MAX_PAYLOAD, 0), BASE_FEE_MAX);
}

BOOST_AUTO_TEST_CASE(sec_fee_schedule) {
  BOOST_CHECK_EQUAL(sec_fee(0, 1000000), 400ull);
  BOOST_CHECK_EQUAL(sec_fee(5 * HALVING_INTERVAL, 1000000), 400ull);
  BOOST_CHECK_EQUAL(sec_fee(6 * HALVING_INTERVAL, 1000000), 400ull);
  BOOST_CHECK_EQUAL(sec_fee(0, 2499), 0ull);
  BOOST_CHECK_EQUAL(sec_fee(0, 2500), 1ull);
  BOOST_CHECK_EQUAL(sec_fee(7 * HALVING_INTERVAL - 1, 1000000), 400ull);
  BOOST_CHECK_EQUAL(sec_fee(7 * HALVING_INTERVAL, 1000000), 1200ull);
  BOOST_CHECK_EQUAL(sec_fee(10 * HALVING_INTERVAL, 1000000), 1900ull);
  BOOST_CHECK_EQUAL(sec_fee(11 * HALVING_INTERVAL, 1000000), 2000ull);
  BOOST_CHECK_EQUAL(sec_fee(50 * HALVING_INTERVAL, 1000000), 2000ull);
}

BOOST_AUTO_TEST_SUITE_END()

BOOST_FIXTURE_TEST_SUITE(reject_taxonomy, LedgerFixture)

// spec: rule:indep
BOOST_AUTO_TEST_CASE(chained_spend) {
  Reject sub;
  Output mid = out(coin.amount - R11 - S1, 2);
  auto rej =
      validate_block({cbf(S1)}, {Tx{{coin}, {mid}}, Tx{{mid}, {out(mid.amount - R11 - S1, 3)}}}, st, p, fx, &sub);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::ChainedSpendNotAllowed);
}

BOOST_AUTO_TEST_CASE(coinbase_spent_in_same_block) {
  Reject sub;
  Output cbo = cbf(0);
  auto rej = validate_block({cbo}, {Tx{{cbo}, {out(cbo.amount - R11, 4)}}}, st, p, fx, &sub);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::UnknownInput);
}

BOOST_AUTO_TEST_CASE(input_reused_across_txs) {
  auto rej = validate_block({cbf(0)},
                            {Tx{{coin}, {out(coin.amount - R11, 5)}}, Tx{{coin}, {out(coin.amount - R11, 6)}}},
                            st,
                            p,
                            fx);
  BOOST_CHECK(rej == BlockReject::InputReusedInBlock);
}

BOOST_AUTO_TEST_CASE(amount_over_a_max) {
  Reject sub;
  auto rej = validate_block({cbf(0)}, {Tx{{coin}, {out(A_MAX + 1, 9)}}}, st, p, fx, &sub);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::AmountOverflow);
}

BOOST_AUTO_TEST_CASE(input_amount_over_a_max) {
  Reject sub;
  auto rej = validate_block({cbf(0)}, {Tx{{out(A_MAX + 1, 9)}, {out(1, 10)}}}, st, p, fx, &sub);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::AmountOverflow);
}

BOOST_AUTO_TEST_CASE(non_derived_coinbase_salt) {
  auto rej = validate_block({out(e, 999)}, {Tx{{coin}, {out(coin.amount - R11, 10)}}}, st, p, fx);
  BOOST_CHECK(rej == BlockReject::CoinbaseBadSalt);
}

BOOST_AUTO_TEST_CASE(too_many_inputs) {
  Reject sub;
  std::vector<Output> too_many_in;
  for (size_t i = 0; i < MAX_INPUTS + 1; i++)
    too_many_in.push_back(out(1, 21 + (uint32_t)i));
  auto rej = validate_block({cbf(0)}, {Tx{too_many_in, {out(1, 200)}}}, st, p, fx, &sub);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::TooManyInputs);
}

BOOST_AUTO_TEST_CASE(too_many_outputs) {
  Reject sub;
  std::vector<Output> too_many_out;
  for (size_t i = 0; i < MAX_OUTPUTS + 1; i++)
    too_many_out.push_back(out(1, 21 + (uint32_t)i));
  auto rej = validate_block({cbf(0)}, {Tx{{coin}, too_many_out}}, st, p, fx, &sub);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::TooManyOutputs);
}

BOOST_AUTO_TEST_CASE(no_inputs) {
  Reject sub;
  auto rej = validate_block({cbf(0)}, {Tx{{}, {out(500, 30)}}}, st, p, fx, &sub);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::MalformedNoInputs);
}

BOOST_AUTO_TEST_CASE(no_outputs) {
  Reject sub;
  auto rej = validate_block({cbf(0)}, {Tx{{coin}, {}}}, st, p, fx, &sub);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::MalformedNoOutputs);
}

BOOST_AUTO_TEST_CASE(duplicate_input_in_tx) {
  std::set<uint32_t> none_set;
  BOOST_CHECK(validate(Tx{{coin, coin}, {out(coin.amount * 2 - 3, 31)}}, st, p, fx, none_set, none_set) ==
              Reject::MalformedDuplicateInput);
}

BOOST_AUTO_TEST_CASE(unknown_input) {
  Reject sub;
  auto rej = validate_block({cbf(0)}, {Tx{{out(500, 777)}, {out(498, 778)}}}, st, p, fx, &sub);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::UnknownInput);
}

BOOST_AUTO_TEST_CASE(duplicate_new_commitment_is_accepted) {
  Reject sub = Reject::None;
  const uint64_t half = (coin.amount - R12 - S1) / 2;
  BOOST_REQUIRE_EQUAL(2 * half + R12 + S1, coin.amount);
  BOOST_REQUIRE_GE(half, FLOOR);
  auto rej = validate_block({cbf(S1)}, {Tx{{coin}, {out(half, 40), out(half, 40)}}}, st, p, fx, &sub);
  BOOST_CHECK(rej == BlockReject::None);
  BOOST_CHECK(sub == Reject::None);
}

BOOST_AUTO_TEST_CASE(new_commitment_already_in_tree_accepted) {
  StateTree s{32};
  Output dup = out(FLOOR, 40);
  s.insert(coin.commit());
  s.insert(dup.commit());
  auto rej =
      validate_block({cbf(S1)}, {Tx{{coin}, {out(FLOOR, 40), out(coin.amount - FLOOR - R12 - S1, 43)}}}, s, p, fx);
  BOOST_CHECK(rej == BlockReject::None);
}

BOOST_AUTO_TEST_CASE(coinbase_duplicate_commitment_griefing_closed) {
  uint64_t h2 = 5000000;
  Output cb{emission(h2), w(999), {}};
  coinbase_salt_12(h2, 0, cb.salt.data());
  FeeCtx fx2{BASE_FEE_GENESIS, h2};
  StateTree es{32};
  es.insert(cb.commit());
  BOOST_CHECK(validate_block({cb}, {}, es, p, fx2) == BlockReject::None);
}

BOOST_AUTO_TEST_SUITE_END()

BOOST_FIXTURE_TEST_SUITE(economics, LedgerFixture)

BOOST_AUTO_TEST_CASE(burned_fee_coinbase_is_emission_only) {
  BOOST_CHECK(validate_block({cbf(S1)}, {Tx{{coin}, {out(coin.amount - R11 - S1, 7)}}}, st, p, fx) ==
              BlockReject::None);
}

BOOST_AUTO_TEST_CASE(old_model_coinbase_overclaims) {
  BOOST_CHECK(validate_block({cbf(R11 + S1)}, {Tx{{coin}, {out(coin.amount - R11 - S1, 7)}}}, st, p, fx) ==
              BlockReject::CoinbaseWrongEmission);
}

BOOST_AUTO_TEST_CASE(base_fee_below_floor) {
  Reject sub;
  FeeCtx low{1, height};
  auto rej = validate_block({cbf(0)}, {Tx{{coin}, {out(coin.amount - R11, 7)}}}, st, p, low, &sub);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::FeeBelowMinimum);
}

BOOST_AUTO_TEST_CASE(inflation_rejected) {
  Reject sub;
  auto rej = validate_block({cbf(0)}, {Tx{{coin}, {out(coin.amount, 7)}}}, st, p, fx, &sub);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::FeeBelowMinimum);
}

BOOST_AUTO_TEST_CASE(fee_ceiling_exceeded) {
  Reject sub;
  Tx t{{coin}, {out(coin.amount - R11, 7)}};
  t.fee_max = 0;
  auto rej = validate_block({cbf(0)}, {t}, st, p, fx, &sub);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::FeeCeilingExceeded);
}

BOOST_AUTO_TEST_CASE(surplus_mismatch_bad_conservation) {
  Reject sub;
  auto rej = validate_block({cbf(0)}, {Tx{{coin}, {out(coin.amount - R11 - 1, 7)}}}, st, p, fx, &sub);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::BadConservation);
}

BOOST_AUTO_TEST_CASE(huge_surplus_bad_conservation) {
  Reject sub;
  Output a = out(4000000000ull, 11), b = out(4000000000ull, 12);
  StateTree s2{32};
  s2.insert(a.commit());
  s2.insert(b.commit());
  auto rej = validate_block({cbf(0)}, {Tx{{a, b}, {out(100, 13)}}}, s2, p, fx, &sub);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::BadConservation);
}

BOOST_AUTO_TEST_CASE(two_out_below_floor) {
  Reject sub;
  auto rej = validate_block({cbf(0)},
                            {Tx{{coin}, {out(FLOOR - 1, 14), out(coin.amount - (FLOOR - 1) - R12, 15)}}},
                            st,
                            p,
                            fx,
                            &sub);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::BelowFloor);
}

BOOST_AUTO_TEST_CASE(consolidation_exemption_n_out_1) {
  // spec: rule:validtx
  Output dust = out(1000, 31);
  StateTree s2{32};
  s2.insert(dust.commit());
  BOOST_CHECK(validate_block({cbf(0)}, {Tx{{dust}, {out(dust.amount - R11, 32)}}}, s2, p, fx) == BlockReject::None);
}

BOOST_AUTO_TEST_CASE(sub_floor_coinbase_is_exempt) {
  uint64_t h2 = 5000000;
  StateTree es{32};
  Output cb{emission(h2), w(999), {}};
  coinbase_salt_12(h2, 0, cb.salt.data());
  FeeCtx fx2{BASE_FEE_GENESIS, h2};
  BOOST_CHECK(validate_block({cb}, {}, es, p, fx2) == BlockReject::None);
}

BOOST_AUTO_TEST_CASE(well_formed_two_out_payment) {
  BOOST_CHECK(
      validate_block({cbf(S1)}, {Tx{{coin}, {out(FLOOR, 41), out(coin.amount - FLOOR - R12 - S1, 42)}}}, st, p, fx) ==
      BlockReject::None);
}

BOOST_AUTO_TEST_CASE(security_fee_paid_at_active_epoch) {
  uint64_t h6 = 6 * HALVING_INTERVAL;
  FeeCtx fx6{BASE_FEE_GENESIS, h6};
  Output big = out(1000000, 51);
  StateTree s6{32};
  s6.insert(big.commit());
  uint64_t sec = sec_fee(h6, big.amount);
  BOOST_CHECK_EQUAL(sec, 400ull);
  Output cb{emission(h6) + sec, w(999), {}};
  coinbase_salt_12(h6, 0, cb.salt.data());
  Tx t{{big}, {out(big.amount - R11 - sec, 52)}};
  BOOST_CHECK(validate_block({cb}, {t}, s6, p, fx6) == BlockReject::None);
  Output cb0{emission(h6), w(999), {}};
  coinbase_salt_12(h6, 0, cb0.salt.data());
  BOOST_CHECK(validate_block({cb0}, {t}, s6, p, fx6) == BlockReject::CoinbaseWrongEmission);
}

BOOST_AUTO_TEST_SUITE_END()

// spec: def:bridgelock

BOOST_FIXTURE_TEST_SUITE(bridge_lock, LedgerFixture)

struct LockFixture : LedgerFixture {
  std::set<uint32_t> none_set;
  W12 cid = w(0x01);
  uint32_t mint_selector = 7;
  uint64_t a_lock = 25000;
  Output change{50000 - 25000 - 2 - sec_fee(1, 50000), w(0x70), w(0x80)};
  RegistryTree reg_lk;
  const RegistryTree reg_empty;
  LockFixture() { reg_lk.register_chain(cid, W12{}); }
};

BOOST_FIXTURE_TEST_CASE(v2_well_formed_with_change, LockFixture) {
  BOOST_CHECK(validate_bridge_lock({coin},
                                   {change},
                                   cid,
                                   a_lock,
                                   mint_selector,
                                   st,
                                   reg_lk,
                                   p,
                                   fx,
                                   A_MAX,
                                   none_set,
                                   none_set) == Reject::None);
}

BOOST_FIXTURE_TEST_CASE(v2_lock_into_unregistered_chain, LockFixture) {
  // spec: def:bridgelock
  BOOST_CHECK(validate_bridge_lock({coin},
                                   {change},
                                   cid,
                                   a_lock,
                                   mint_selector,
                                   st,
                                   reg_empty,
                                   p,
                                   fx,
                                   A_MAX,
                                   none_set,
                                   none_set) == Reject::BridgeLockUnregisteredChain);
}

BOOST_FIXTURE_TEST_CASE(v2_lock_all_no_outputs, LockFixture) {
  BOOST_CHECK(validate_bridge_lock({coin},
                                   {},
                                   cid,
                                   coin.amount - R2v0 - S1,
                                   mint_selector,
                                   st,
                                   reg_lk,
                                   p,
                                   fx,
                                   A_MAX,
                                   none_set,
                                   none_set) == Reject::BridgeLockInvalidOutputs);
}

BOOST_FIXTURE_TEST_CASE(v2_two_outputs, LockFixture) {
  BOOST_CHECK(validate_bridge_lock({coin},
                                   {Output{12000, w(0x70), w(0x80)}, Output{12000, w(0x71), w(0x81)}},
                                   cid,
                                   a_lock,
                                   mint_selector,
                                   st,
                                   reg_lk,
                                   p,
                                   fx,
                                   A_MAX,
                                   none_set,
                                   none_set) == Reject::BridgeLockInvalidOutputs);
}

BOOST_FIXTURE_TEST_CASE(v2_mint_selector_at_p_is_not_a_ledger_reject, LockFixture) {
  // A mint_selector >= p never reaches the ledger: wire decode and ABI ingest reject it.
  BOOST_CHECK(
      validate_bridge_lock({coin}, {change}, cid, a_lock, KB::P, st, reg_lk, p, fx, A_MAX, none_set, none_set) ==
      Reject::None);
}

BOOST_FIXTURE_TEST_CASE(v2_a_lock_below_minimum, LockFixture) {
  BOOST_CHECK(validate_bridge_lock({coin},
                                   {change},
                                   cid,
                                   MIN_LOCK_AMOUNT - 1,
                                   mint_selector,
                                   st,
                                   reg_lk,
                                   p,
                                   fx,
                                   A_MAX,
                                   none_set,
                                   none_set) == Reject::BridgeLockAmountOutOfRange);
  BOOST_CHECK(
      validate_bridge_lock({coin}, {change}, cid, FLOOR, mint_selector, st, reg_lk, p, fx, A_MAX, none_set, none_set) ==
      Reject::BridgeLockAmountOutOfRange);
}

BOOST_FIXTURE_TEST_CASE(v2_a_lock_at_minimum_is_accepted, LockFixture) {
  Output change_min{coin.amount - MIN_LOCK_AMOUNT - R2v1 - S1, w(0x70), w(0x80)};
  BOOST_CHECK(validate_bridge_lock({coin},
                                   {change_min},
                                   cid,
                                   MIN_LOCK_AMOUNT,
                                   mint_selector,
                                   st,
                                   reg_lk,
                                   p,
                                   fx,
                                   A_MAX,
                                   none_set,
                                   none_set) == Reject::None);
}

BOOST_FIXTURE_TEST_CASE(v2_bad_conservation, LockFixture) {
  Output bad{coin.amount - a_lock - 1, w(0x70), w(0x80)};
  BOOST_CHECK(
      validate_bridge_lock({coin}, {bad}, cid, a_lock, mint_selector, st, reg_lk, p, fx, A_MAX, none_set, none_set) ==
      Reject::BadConservation);
}

BOOST_FIXTURE_TEST_CASE(v1_third_party_last_output_is_ordinary, LockFixture) {
  BOOST_CHECK(validate(Tx{{coin}, {Output{coin.amount - R11 - S1, w(0x99), w(0x60)}}}, st, p, fx, none_set, none_set) ==
              Reject::None);
}

BOOST_FIXTURE_TEST_CASE(v2_block_fee_burned, LockFixture) {
  Tx v2tx{{coin}, {change}, (uint8_t)2, A_MAX, cid, a_lock, mint_selector};
  BOOST_CHECK(validate_block({cbf(S1)}, {v2tx}, st, p, fx, nullptr, &reg_lk) == BlockReject::None);
}

BOOST_FIXTURE_TEST_CASE(v2_block_unregistered_chain, LockFixture) {
  Reject sub;
  Tx v2tx{{coin}, {change}, (uint8_t)2, A_MAX, cid, a_lock, mint_selector};
  BOOST_CHECK(validate_block({cbf(0)}, {v2tx}, st, p, fx, &sub, &reg_empty) == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::BridgeLockUnregisteredChain);
  Reject sub2;
  BOOST_CHECK(validate_block({cbf(0)}, {v2tx}, st, p, fx, &sub2) == BlockReject::TxInvalid);
  BOOST_CHECK(sub2 == Reject::BridgeLockUnregisteredChain);
}

BOOST_FIXTURE_TEST_CASE(v2_block_two_outputs, LockFixture) {
  Reject sub;
  Tx v2bad{{coin},
           {Output{12000, w(0x70), w(0x80)}, Output{12000, w(0x71), w(0x81)}},
           (uint8_t)2,
           A_MAX,
           cid,
           a_lock,
           mint_selector};
  auto rej = validate_block({cbf(0)}, {v2bad}, st, p, fx, &sub, &reg_lk);
  BOOST_CHECK(rej == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::BridgeLockInvalidOutputs);
}

BOOST_FIXTURE_TEST_CASE(v3_register_validated_v4_fail_closed, LockFixture) {
  Output big = out(2000000, 0x60);
  st.insert(big.commit());
  uint64_t R3 = realized_fee(fx.base_fee, vsize(3, 1, 1));
  Reject sub;
  const uint64_t SR = sec_fee(1, 2000000);
  Tx v3ok{{big}, {out(2000000 - REGISTRATION_FEE - R3 - SR, 0x61)}, (uint8_t)3};
  BOOST_CHECK(validate_block({cbf(SR)}, {v3ok}, st, p, fx) == BlockReject::None);
  Tx v3two{{big}, {out(FLOOR, 0x62), out(FLOOR, 0x63)}, (uint8_t)3};
  BOOST_CHECK(validate_block({cbf(0)}, {v3two}, st, p, fx, &sub) == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::BridgeRegisterInvalidOutputs);
  Tx v3under{{big}, {out(2000000 - REGISTRATION_FEE - R3 + 1, 0x64)}, (uint8_t)3};
  BOOST_CHECK(validate_block({cbf(0)}, {v3under}, st, p, fx, &sub) == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::BadConservation);
  Tx v4{{big}, {out(2000000 - R3, 0x65)}, (uint8_t)4};
  BOOST_CHECK(validate_block({cbf(0)}, {v4}, st, p, fx, &sub) == BlockReject::TxInvalid);
  BOOST_CHECK(sub == Reject::UnsupportedTxVersion);
}

BOOST_AUTO_TEST_SUITE_END()
