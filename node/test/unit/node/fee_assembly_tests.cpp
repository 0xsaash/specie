// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the node-side block-assembly fee arithmetic (src/node/fee_assembly.hpp) directly at a
// paid-security-fee epoch. The mint code runs at the real block height, which on regtest is in
// epoch 0, so the security-fee term is inert in live tests. Both SumSecFee and
// RecomputeFloatingChange take `height` as a parameter, so calling them at 6*HALVING exercises
// the epoch-6 arithmetic:
//   coinbase value = emission(height) + SumSecFee(txs, height) + SumReleaseFees(releases, height)
//   change(tx)     = sum(in) - realized_fee(baseFee) - sec_fee(height, sum(in)) - sum(fixed outputs)
// Also covers the filters that drop uneconomical, expired or over-ceiling txs, the load and bridge-op
// ceilings, and coinbase payout splitting.

#include <node/fee_assembly.hpp>
#include <tx/transaction.hpp>
#include <consensus/consensus_constants.h>
#include <ledger/ledger_abi.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <vector>

using specie::tx::SpecieTransaction;
using specie::tx::TxInput;
using specie::tx::TxOutput;
using specie::tx::Word;
using specie::node::SumSecFee;
using specie::node::RecomputeFloatingChange;
using specie::node::TruncateToTemplateBytes;
using specie::node::EnforceLoadCeiling;
using specie::node::EnforceBridgeOpCeiling;

namespace {
constexpr uint64_t HALVING = 210000;
constexpr uint64_t H_LAUNCH = 3;
constexpr uint64_t H_EPOCH6 = 6 * HALVING;
constexpr uint64_t H_EPOCH7 = 7 * HALVING;
constexpr uint64_t BASE_FEE = 2;

Word Wd(uint8_t base) {
  Word w{};
  for (int i = 0; i < 8; ++i)
    w[i * 4] = base + i;
  return w;
}
constexpr uint64_t FEE_MAX_AMPLE = 1'000'000;

SpecieTransaction MakeTx(uint64_t in_amt, const std::vector<uint64_t>& out_amts, uint8_t out_owner = 0xC0) {
  SpecieTransaction t;
  t.expiry_height = 4'000'000'000;
  t.fee_max = FEE_MAX_AMPLE;
  t.inputs.push_back({in_amt, Wd(0xA0), Wd(0xA1), {}});
  for (uint64_t a : out_amts)
    t.outputs.push_back({a, Wd(out_owner), Wd(out_owner + 1)});
  return t;
}
SpecieTransaction MakeMultiInTx(uint32_t n_in) {
  SpecieTransaction t;
  t.expiry_height = 4'000'000'000;
  t.fee_max = FEE_MAX_AMPLE;
  for (uint32_t i = 0; i < n_in; ++i)
    t.inputs.push_back({1'000, Wd(0xA0), Wd(0xA1), {}});
  t.outputs.push_back({1, Wd(0xC0), Wd(0xC1)});
  return t;
}
SpecieTransaction MakeTwoInTx(uint64_t in0, uint64_t in1, uint8_t out_owner = 0xC0) {
  SpecieTransaction t;
  t.expiry_height = 4'000'000'000;
  t.fee_max = FEE_MAX_AMPLE;
  t.inputs.push_back({in0, Wd(0xA0), Wd(0xA1), {}});
  t.inputs.push_back({in1, Wd(0xA2), Wd(0xA3), {}});
  t.outputs.push_back({1, Wd(out_owner), Wd(out_owner + 1)});
  return t;
}
SpecieTransaction MakeLockTx(uint8_t tag) {
  SpecieTransaction t = MakeTx(1'000'000, {800'000});
  t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
  t.chain_id = Wd(tag);
  t.a_lock = 100'000;
  t.mint_selector = 5;
  t.dest = Wd(tag + 1);
  t.nonce = Wd(tag + 2);
  return t;
}
SpecieTransaction MakeRegisterTx() {
  SpecieTransaction t = MakeTx(2'000'000, {500'000});
  t.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
  return t;
}
uint64_t LoadOf(const std::vector<SpecieTransaction>& txs) {
  uint64_t sin = 0, sout = 0, nv2 = 0, nv3 = 0;
  for (const auto& t : txs) {
    sin += t.inputs.size();
    sout += t.outputs.size();
    if (t.version == 2)
      ++nv2;
    else if (t.version == 3)
      ++nv3;
  }
  return specie_block_load(1, sin, sout, nv2, nv3, 0);
}
}

BOOST_AUTO_TEST_SUITE(fee_assembly)

BOOST_AUTO_TEST_CASE(sum_sec_fee_launch_and_epoch6) {
  std::vector<SpecieTransaction> txs{MakeTx(1'000'000, {999'000}), MakeTx(500'000, {499'000})};

  const uint64_t at_launch = specie_sec_fee(H_LAUNCH, 1'000'000) + specie_sec_fee(H_LAUNCH, 500'000);
  BOOST_CHECK_EQUAL(at_launch, 600u);
  BOOST_CHECK_EQUAL(SumSecFee(txs, H_LAUNCH), 600u);

  BOOST_CHECK_EQUAL(SumSecFee(txs, H_EPOCH6), 600u);

  BOOST_CHECK_EQUAL(SumSecFee(txs, H_EPOCH7), 1800u);
  BOOST_CHECK_EQUAL(SumSecFee(txs, H_EPOCH7 - 1), 600u);

  BOOST_CHECK_EQUAL(SumSecFee({}, H_EPOCH6), 0u);
}

// The security fee is floored per tx, over that tx's own inputs: 2'499 units at 4 bps is 0.9996 -> 0, so
// two such txs pay 0, while flooring the block's summed inputs would give 1.
BOOST_AUTO_TEST_CASE(sum_sec_fee_floors_each_tx_and_sums_every_input) {
  std::vector<SpecieTransaction> two_small{MakeTx(2'499, {1}), MakeTx(2'499, {1})};
  BOOST_CHECK_EQUAL(SumSecFee(two_small, H_LAUNCH), 0u);
  std::vector<SpecieTransaction> at_one{MakeTx(2'500, {1})};
  BOOST_CHECK_EQUAL(SumSecFee(at_one, H_LAUNCH), 1u);
  std::vector<SpecieTransaction> two_in{MakeTwoInTx(1'234'567, 765'433)};
  BOOST_CHECK_EQUAL(SumSecFee(two_in, H_LAUNCH), 800u);
  BOOST_CHECK_EQUAL(SumSecFee(two_in, H_EPOCH7), 2400u);
}

// Release fees count only above AGG_LAG, and each release pays max(F_FEE, floor(gross * 2 * sec_bps / 1e4)).
BOOST_AUTO_TEST_CASE(sum_release_fees_floor_per_release_and_start_above_agg_lag) {
  using specie::node::SumReleaseFees;
  const uint64_t lag = static_cast<uint64_t>(specie::consensus::AGG_LAG);
  std::vector<specie::tx::BlockRelease> rels(3);
  rels[0].gross = 30'000;
  rels[1].gross = 1'000;
  rels[2].gross = 12'345;
  BOOST_CHECK_EQUAL(SumReleaseFees(rels, lag), 0u);
  BOOST_CHECK_EQUAL(SumReleaseFees(rels, lag + 1), 24u + 2u + 9u);
  BOOST_CHECK_EQUAL(SumReleaseFees({}, lag + 1), 0u);
  BOOST_CHECK_EQUAL(SumReleaseFees(rels, H_EPOCH7), 72u + 2u + 29u);

  std::vector<SpecieTransaction> txs{MakeTx(1'000'000, {1})};
  BOOST_CHECK_EQUAL(specie::node::CoinbaseReward(txs, rels, lag + 1) - specie::tx::Emission(lag + 1), 400u + 35u);
  BOOST_CHECK_EQUAL(specie::node::CoinbaseReward(txs, rels, lag) - specie::tx::Emission(lag), 400u);
}

// Change at base fee 1000: realized = floor(1000 * 7423 / 7527) = 986 for a 1-in/1-out tx, and the
// security fee floors 1'234'567 * bps / 1e4 (493 at 4 bps, 1481 at 12 bps).
BOOST_AUTO_TEST_CASE(recompute_pins_change_with_truncated_realized_and_sec_fees) {
  BOOST_REQUIRE_EQUAL(specie_realized_fee(1000, 1, 1, 1), 986u);
  {
    std::vector<SpecieTransaction> txs{MakeTx(1'234'567, {5})};
    RecomputeFloatingChange(txs, 1000, H_EPOCH6);
    BOOST_REQUIRE_EQUAL(txs.size(), 1u);
    BOOST_CHECK_EQUAL(txs[0].outputs.back().amount, 1'233'088u);
  }
  {
    std::vector<SpecieTransaction> txs{MakeTx(1'234'567, {5})};
    RecomputeFloatingChange(txs, 1000, H_EPOCH7);
    BOOST_REQUIRE_EQUAL(txs.size(), 1u);
    BOOST_CHECK_EQUAL(txs[0].outputs.back().amount, 1'232'100u);
  }
  {
    std::vector<SpecieTransaction> txs{MakeTwoInTx(600'000, 634'567)};
    RecomputeFloatingChange(txs, 1000, H_EPOCH7);
    BOOST_REQUIRE_EQUAL(txs.size(), 1u);
    BOOST_CHECK_EQUAL(txs[0].outputs.back().amount, 1'234'567u - 1956u - 1481u);
  }
  {
    std::vector<SpecieTransaction> txs{MakeTx(1'234'567, {100'000, 5})};
    RecomputeFloatingChange(txs, 1000, H_EPOCH7);
    BOOST_REQUIRE_EQUAL(txs.size(), 1u);
    BOOST_CHECK_EQUAL(txs[0].outputs[0].amount, 100'000u);
    BOOST_CHECK_EQUAL(txs[0].outputs.back().amount, 1'234'567u - 1000u - 1481u - 100'000u);
  }
}

BOOST_AUTO_TEST_CASE(recompute_subtracts_sec_at_epoch6) {
  const uint64_t in_amt = 1'000'000;
  const uint64_t realized = specie_realized_fee(BASE_FEE, 1, 1, 1);
  const uint64_t sec6 = specie_sec_fee(H_EPOCH6, in_amt);
  BOOST_REQUIRE(realized == 1 && sec6 == 400);

  {
    std::vector<SpecieTransaction> txs{MakeTx(in_amt, {123})};
    RecomputeFloatingChange(txs, BASE_FEE, H_LAUNCH);
    BOOST_CHECK_EQUAL(txs[0].outputs.back().amount, in_amt - realized - sec6);
  }
  {
    std::vector<SpecieTransaction> txs{MakeTx(in_amt, {123})};
    RecomputeFloatingChange(txs, BASE_FEE, H_EPOCH6);
    BOOST_CHECK_EQUAL(txs[0].outputs.back().amount, in_amt - realized - sec6);
  }
  {
    const uint64_t recip = 40'000;
    const uint64_t realized2 = specie_realized_fee(BASE_FEE, 1, 1, 2);
    BOOST_REQUIRE_EQUAL(realized2, 2u);
    std::vector<SpecieTransaction> txs{MakeTx(in_amt, {recip, 777})};
    RecomputeFloatingChange(txs, BASE_FEE, H_EPOCH6);
    BOOST_CHECK_EQUAL(txs[0].outputs[0].amount, recip);
    BOOST_CHECK_EQUAL(txs[0].outputs.back().amount, in_amt - realized2 - sec6 - recip);
  }
}

// spec: def:bridgelock
BOOST_AUTO_TEST_CASE(recompute_floats_v2_change_minus_a_lock) {
  SpecieTransaction t;
  t.version = 2;
  t.expiry_height = 4'000'000'000;
  t.fee_max = FEE_MAX_AMPLE;
  t.a_lock = 700'000;
  t.chain_id = Wd(0x33);
  t.mint_selector = 5;
  t.dest = Wd(0x55);
  t.nonce = Wd(0x56);
  t.inputs.push_back({1'000'000, Wd(0xA0), Wd(0xA1), {}});
  t.outputs.push_back({111, Wd(0xC0), Wd(0xC1)});
  std::vector<SpecieTransaction> txs{t};
  RecomputeFloatingChange(txs, BASE_FEE, H_LAUNCH);
  BOOST_REQUIRE(txs.size() == 1);
  BOOST_CHECK_EQUAL(txs[0].outputs.back().amount, 1'000'000u - 2 - 700'000 - 400);
}

BOOST_AUTO_TEST_CASE(drops_uneconomical_and_poison_txs) {
  auto valid = MakeTx(1'000'000, {40'000, 111});
  auto poison = MakeTx(42'000, {21'000, 21'000});
  auto uneco = MakeTx(100, {40'000, 777});
  std::vector<SpecieTransaction> txs{valid, poison, uneco};
  RecomputeFloatingChange(txs, BASE_FEE, H_LAUNCH);
  BOOST_REQUIRE_MESSAGE(txs.size() == 1, "only the includable tx survives (poison + uneconomical dropped)");
  BOOST_CHECK_EQUAL(txs[0].inputs[0].amount, 1'000'000u);
  BOOST_CHECK_EQUAL(txs[0].outputs.back().amount, 1'000'000u - 2 - 40'000 - 400);

  std::vector<SpecieTransaction> cons{MakeTx(21'000, {100})};
  RecomputeFloatingChange(cons, BASE_FEE, H_LAUNCH);
  BOOST_REQUIRE_MESSAGE(cons.size() == 1, "sub-FLOOR n_out==1 consolidation survives (exempt)");
  BOOST_CHECK_EQUAL(cons[0].outputs.back().amount, 21'000u - 1 - 8);
}

BOOST_AUTO_TEST_CASE(drops_tx_whose_recomputed_change_exceeds_a_max) {
  const uint64_t AMAX = static_cast<uint64_t>(specie::tx::A_MAX);
  auto poison = MakeTwoInTx(AMAX, AMAX, 0xD0);
  auto ordinary = MakeTx(1'000'000, {40'000, 111});
  std::vector<SpecieTransaction> txs{poison, ordinary};
  RecomputeFloatingChange(txs, BASE_FEE, H_LAUNCH);

  BOOST_REQUIRE_MESSAGE(txs.size() == 1, "over-A_MAX change tx dropped; ordinary tx still templated");
  BOOST_CHECK_EQUAL(txs[0].inputs.size(), 1u);
  BOOST_CHECK_EQUAL(txs[0].outputs.back().amount, 1'000'000u - 2 - 40'000 - 400);
  for (const auto& t : txs)
    for (const auto& o : t.outputs)
      BOOST_CHECK_MESSAGE(o.amount <= AMAX, "no surviving output exceeds A_MAX");
}

BOOST_AUTO_TEST_CASE(drops_tx_whose_realized_fee_exceeds_signed_ceiling) {
  const uint64_t realized_2in = specie_realized_fee(BASE_FEE, 1, 2, 2);
  BOOST_REQUIRE_EQUAL(realized_2in, 3u);
  BOOST_REQUIRE_MESSAGE(
      realized_2in > 2,
      "fixture premise: a 2-in/2-out realized fee must exceed the minimum legal ceiling at the baseFee floor");

  SpecieTransaction poison;
  poison.expiry_height = 4'000'000'000;
  poison.fee_max = 2;
  poison.inputs.push_back({1'000'000, Wd(0xA0), Wd(0xA1), {}});
  poison.inputs.push_back({1'000'000, Wd(0xA2), Wd(0xA3), {}});
  poison.outputs.push_back({40'000, Wd(0xC0), Wd(0xC1)});
  poison.outputs.push_back({111, Wd(0xC0), Wd(0xC1)});

  std::vector<SpecieTransaction> txs{poison};
  RecomputeFloatingChange(txs, BASE_FEE, H_LAUNCH);
  BOOST_CHECK_MESSAGE(txs.empty(),
                      "a tx with realized > fee_max must be DROPPED — assembling it produces a block the node's own "
                      "connect gate rejects (FeeCeilingExceeded), wedging the miner on a set it can never mine");

  poison.fee_max = FEE_MAX_AMPLE;
  std::vector<SpecieTransaction> ok{poison};
  RecomputeFloatingChange(ok, BASE_FEE, H_LAUNCH);
  BOOST_REQUIRE_MESSAGE(
      ok.size() == 1,
      "same tx with an adequate ceiling is includable — so the drop above is attributable to the ceiling alone");
  BOOST_CHECK_EQUAL(ok[0].outputs.back().amount, 2'000'000u - realized_2in - 40'000 - 800);
}

BOOST_AUTO_TEST_CASE(drops_tx_whose_input_is_not_live) {
  const auto t = MakeTx(1'000'000, {40'000, 111});

  std::vector<SpecieTransaction> live{t};
  RecomputeFloatingChange(live, BASE_FEE, H_LAUNCH, [](const Word&) { return true; });
  BOOST_CHECK_MESSAGE(live.size() == 1, "live input -> kept");

  std::vector<SpecieTransaction> dead{t};
  RecomputeFloatingChange(dead, BASE_FEE, H_LAUNCH, [](const Word&) { return false; });
  BOOST_CHECK_MESSAGE(dead.empty(),
                      "input absent from R -> DROPPED (mirrors the ledger's UnknownInput; never template it)");

  std::vector<SpecieTransaction> no_oracle{t};
  RecomputeFloatingChange(no_oracle, BASE_FEE, H_LAUNCH);
  BOOST_CHECK_MESSAGE(no_oracle.size() == 1, "no oracle -> membership not enforced");
}

BOOST_AUTO_TEST_CASE(drops_v2_with_alock_below_floor) {
  const uint64_t FL = static_cast<uint64_t>(specie::consensus::FLOOR_UNITS);
  auto mk = [&](uint64_t a_lock) {
    SpecieTransaction t;
    t.version = 2;
    t.expiry_height = 4'000'000'000;
    t.fee_max = FEE_MAX_AMPLE;
    t.chain_id = Wd(0x33);
    t.mint_selector = 5;
    t.dest = Wd(0x55);
    t.nonce = Wd(0x56);
    t.a_lock = a_lock;
    t.inputs.push_back({FL * 10, Wd(0xA0), Wd(0xA1), {}});
    t.outputs.push_back({111, Wd(0xC0), Wd(0xC1)});
    return t;
  };

  std::vector<SpecieTransaction> bad{mk(1)};
  RecomputeFloatingChange(bad, BASE_FEE, H_LAUNCH);
  BOOST_CHECK_MESSAGE(
      bad.empty(),
      "a_lock below FLOOR is BridgeLockAmountOutOfRange at connect — templating it makes the block fail "
      "its own value gate, which is the fee-assembly wedge with the FLOOR and conservation nets both inert");

  const uint64_t min_lock = static_cast<uint64_t>(specie::consensus::MIN_LOCK_AMOUNT_UNITS);
  std::vector<SpecieTransaction> too_low{mk(min_lock - 1)};
  RecomputeFloatingChange(too_low, BASE_FEE, H_LAUNCH);
  BOOST_CHECK_MESSAGE(too_low.empty(), "a_lock == MIN_LOCK - 1 (21083) is dropped");
  std::vector<SpecieTransaction> ok{mk(min_lock)};
  RecomputeFloatingChange(ok, BASE_FEE, H_LAUNCH);
  BOOST_CHECK_MESSAGE(ok.size() == 1, "a_lock == MIN_LOCK_AMOUNT_UNITS (21084) is includable (the minimum)");
}

BOOST_AUTO_TEST_CASE(load_ceiling_truncates_over_cap) {
  const uint64_t TOP = static_cast<uint64_t>(specie::consensus::TOP_SIG_CLASS);

  std::vector<SpecieTransaction> txs;
  for (int i = 0; i < 40; ++i)
    txs.push_back(MakeMultiInTx(32));
  BOOST_REQUIRE_GT(LoadOf(txs), TOP);

  EnforceLoadCeiling(txs, 1, 0, 0);

  BOOST_CHECK_LE(LoadOf(txs), TOP);
  uint64_t sin = 0, sout = 0;
  for (auto& t : txs) {
    sin += t.inputs.size();
    sout += t.outputs.size();
  }
  BOOST_CHECK_MESSAGE(specie_block_capacity_class(1, sin, sout, 0, 0, 0, 0) != 0,
                      "the capped block has a valid (non-zero) capacity class");
  BOOST_CHECK_EQUAL(txs.size(), TOP / 32);
}

BOOST_AUTO_TEST_CASE(load_ceiling_keeps_under_cap) {
  std::vector<SpecieTransaction> txs{MakeTx(1'000'000, {40'000, 111}), MakeMultiInTx(4), MakeTx(500'000, {499'000})};
  const size_t n = txs.size();
  BOOST_REQUIRE_LE(LoadOf(txs), static_cast<uint64_t>(specie::consensus::TOP_SIG_CLASS));
  EnforceLoadCeiling(txs, 1, 0, 0);
  BOOST_CHECK_EQUAL(txs.size(), n);
}

BOOST_AUTO_TEST_CASE(load_ceiling_exact_boundary) {
  const uint64_t top = static_cast<uint64_t>(specie::consensus::TOP_SIG_CLASS);
  std::vector<SpecieTransaction> at_cap;
  for (uint64_t i = 0; i < top; ++i)
    at_cap.push_back(MakeTx(1'000, {1}));
  BOOST_CHECK_EQUAL(LoadOf(at_cap), top);
  EnforceLoadCeiling(at_cap, 1, 0, 0);
  BOOST_CHECK_EQUAL(at_cap.size(), top);

  std::vector<SpecieTransaction> over_cap;
  for (uint64_t i = 0; i < top + 1; ++i)
    over_cap.push_back(MakeTx(1'000, {1}));
  BOOST_CHECK_EQUAL(LoadOf(over_cap), top + 1);
  EnforceLoadCeiling(over_cap, 1, 0, 0);
  BOOST_CHECK_EQUAL(over_cap.size(), top);
  BOOST_CHECK_LE(LoadOf(over_cap), top);
}

namespace {
// One input and n_out outputs: 1 + n_out segments, plus one more segment for a lock.
SpecieTransaction SegTx(uint32_t n_out, uint8_t version = 1) {
  SpecieTransaction t;
  t.version = version;
  t.expiry_height = 4'000'000'000;
  t.fee_max = FEE_MAX_AMPLE;
  t.inputs.push_back({1'000, Wd(0xA0), Wd(0xA1), {}});
  for (uint32_t i = 0; i < n_out; ++i)
    t.outputs.push_back({1, Wd(0xC0), Wd(0xC1)});
  return t;
}
size_t KeptAfterCeiling(std::vector<SpecieTransaction> txs, uint64_t cb, uint64_t matured, uint64_t releases) {
  EnforceLoadCeiling(txs, cb, matured, releases);
  return txs.size();
}
}

// The top class holds 4095 segments. 130 txs of 32 segments each, with 31 other segments, fill it at
// exactly 127 txs (31 + 127 * 32 = 4095); one more segment from any argument leaves room for 126.
BOOST_AUTO_TEST_CASE(load_ceiling_counts_coinbase_matured_and_releases_at_the_segment_cap) {
  std::vector<SpecieTransaction> txs;
  for (int i = 0; i < 130; ++i)
    txs.push_back(SegTx(31));

  BOOST_CHECK_EQUAL(KeptAfterCeiling(txs, 31, 0, 0), 127u);
  BOOST_CHECK_EQUAL(KeptAfterCeiling(txs, 32, 0, 0), 126u);
  BOOST_CHECK_EQUAL(KeptAfterCeiling(txs, 1, 30, 0), 127u);
  BOOST_CHECK_EQUAL(KeptAfterCeiling(txs, 1, 31, 0), 126u);
  BOOST_CHECK_EQUAL(KeptAfterCeiling(txs, 1, 0, 30), 127u);
  BOOST_CHECK_EQUAL(KeptAfterCeiling(txs, 1, 0, 31), 126u);
  BOOST_CHECK_EQUAL(KeptAfterCeiling(txs, 1, 15, 15), 127u);
  BOOST_CHECK_EQUAL(KeptAfterCeiling(txs, 1, 15, 16), 126u);
  BOOST_CHECK_EQUAL(KeptAfterCeiling(txs, 1, 4095, 0), 0u);
  BOOST_CHECK_EQUAL(KeptAfterCeiling(txs, 1, 0, 4095), 0u);

  std::vector<SpecieTransaction> locks;
  for (int i = 0; i < 130; ++i)
    locks.push_back(SegTx(30, specie::consensus::TX_VERSION_BRIDGE_LOCK));
  BOOST_CHECK_EQUAL(KeptAfterCeiling(locks, 1, 30, 0), 127u);
  BOOST_CHECK_EQUAL(KeptAfterCeiling(locks, 1, 31, 0), 126u);
}

// Truncation keeps a prefix of the ranked order: once a tx does not fit, it and every tx after it go,
// even a smaller one that would still fit.
BOOST_AUTO_TEST_CASE(load_ceiling_keeps_a_ranked_prefix_and_stops_at_the_first_misfit) {
  std::vector<SpecieTransaction> txs;
  for (int i = 0; i < 127; ++i)
    txs.push_back(SegTx(31));
  txs.push_back(SegTx(31));
  txs.push_back(SegTx(1));
  BOOST_REQUIRE_EQUAL(txs.size(), 129u);
  BOOST_REQUIRE_EQUAL(KeptAfterCeiling(std::vector<SpecieTransaction>(txs.begin(), txs.begin() + 127), 29, 0, 0), 127u);
  std::vector<SpecieTransaction> without_misfit(txs.begin(), txs.begin() + 127);
  without_misfit.push_back(txs.back());
  BOOST_REQUIRE_MESSAGE(KeptAfterCeiling(without_misfit, 29, 0, 0) == 128u,
                        "control: the small tx fits after the first 127 (29 + 127 * 32 + 2 = 4095)");
  EnforceLoadCeiling(txs, 29, 0, 0);
  BOOST_REQUIRE_EQUAL(txs.size(), 127u);
  for (const auto& t : txs)
    BOOST_CHECK_EQUAL(t.outputs.size(), 31u);
}

BOOST_AUTO_TEST_CASE(bridge_op_ceiling_drops_the_excess_lock_and_keeps_the_ordinary_txs_behind_it) {
  const uint64_t K = specie::consensus::BridgeOpCeiling();
  BOOST_REQUIRE_EQUAL(K, 32u);

  std::vector<SpecieTransaction> txs;
  txs.push_back(MakeTx(1'000'000, {900'000}));
  for (uint64_t i = 0; i <= K; ++i)
    txs.push_back(MakeLockTx(static_cast<uint8_t>(0x10 + i)));
  txs.push_back(MakeTx(500'000, {400'000}, 0xD0));
  EnforceBridgeOpCeiling(txs);

  BOOST_CHECK_MESSAGE(txs.size() == K + 2, "only the OVER-K lock is dropped — not the tail of the block");
  uint64_t locks = 0;
  for (const auto& t : txs)
    locks += specie::consensus::BridgeOpsInTx(t);
  BOOST_CHECK_EQUAL(locks, K);
  BOOST_CHECK(txs[1].version == specie::consensus::TX_VERSION_BRIDGE_LOCK);
  BOOST_CHECK(txs[1].chain_id == Wd(0x10));
  BOOST_CHECK_MESSAGE(txs.back().version == 1 && txs.back().outputs[0].owner == Wd(0xD0),
                      "the ordinary tx ranked behind the excess lock is still includable");
}

BOOST_AUTO_TEST_CASE(bridge_op_ceiling_keeps_a_set_at_the_ceiling_untouched) {
  std::vector<SpecieTransaction> txs{MakeTx(1'000'000, {900'000}), MakeLockTx(0x10)};
  EnforceBridgeOpCeiling(txs);
  BOOST_CHECK_EQUAL(txs.size(), 2u);
  BOOST_CHECK(txs[1].version == specie::consensus::TX_VERSION_BRIDGE_LOCK);

  std::vector<SpecieTransaction> ord{MakeTx(1'000, {1}), MakeTx(1'000, {1}), MakeTx(1'000, {1})};
  EnforceBridgeOpCeiling(ord);
  BOOST_CHECK_EQUAL(ord.size(), 3u);
}

BOOST_AUTO_TEST_CASE(bridge_op_ceiling_counts_lock_and_register_against_the_same_budget) {
  const uint64_t K = specie::consensus::BridgeOpCeiling();
  std::vector<SpecieTransaction> txs;
  for (uint64_t i = 0; i < K; ++i)
    txs.push_back(MakeLockTx(static_cast<uint8_t>(0x10 + i)));
  txs.push_back(MakeRegisterTx());
  EnforceBridgeOpCeiling(txs);
  BOOST_CHECK_MESSAGE(txs.size() == K, "locks and registrations share one K-op budget");
  BOOST_CHECK(txs.back().version == specie::consensus::TX_VERSION_BRIDGE_LOCK);
}

BOOST_AUTO_TEST_CASE(bridge_op_ceiling_leaves_room_only_for_what_the_releases_did_not_use) {
  // The template caller passes the block's release count, which shares the K-op budget with locks
  // and registrations. With r releases committed, exactly K - r bridge txs survive, ordinary txs
  // are never dropped, and r >= K leaves no bridge tx at all.
  const uint64_t K = specie::consensus::BridgeOpCeiling();
  BOOST_REQUIRE_EQUAL(K, 32u);
  for (uint64_t r : {uint64_t{0}, uint64_t{1}, uint64_t{8}, K - 1, K, K + 5}) {
    std::vector<SpecieTransaction> txs;
    txs.push_back(MakeTx(1'000'000, {900'000}, 0xA0));
    txs.push_back(MakeRegisterTx());
    for (uint64_t i = 0; i < K; ++i)
      txs.push_back(MakeLockTx(static_cast<uint8_t>(0x10 + i)));
    txs.push_back(MakeTx(500'000, {400'000}, 0xD0));
    EnforceBridgeOpCeiling(txs, r);
    uint64_t ops = 0, ordinary = 0;
    for (const auto& t : txs) {
      const uint64_t n = specie::consensus::BridgeOpsInTx(t);
      ops += n;
      ordinary += n == 0 ? 1 : 0;
    }
    const uint64_t room = r >= K ? 0 : K - r;
    BOOST_CHECK_MESSAGE(ops == room, r << " releases committed: " << ops << " bridge ops kept, want " << room);
    BOOST_CHECK_MESSAGE(ordinary == 2u, r << " releases committed: ordinary txs are never dropped");
    if (room > 0)
      BOOST_CHECK_MESSAGE(txs[1].version == specie::consensus::TX_VERSION_BRIDGE_REGISTER,
                          "the earliest-ranked bridge tx keeps its place");
  }
}

BOOST_AUTO_TEST_CASE(move_bridge_tx_last_puts_the_bridge_tx_at_the_tail_stably) {
  using specie::node::MoveBridgeTxLast;

  {
    std::vector<SpecieTransaction> txs{MakeTx(1'000'000, {900'000}, 0xA0),
                                       MakeLockTx(0x10),
                                       MakeTx(900'000, {800'000}, 0xB0)};
    MoveBridgeTxLast(txs);
    BOOST_CHECK_EQUAL(txs.size(), 3u);
    BOOST_CHECK_MESSAGE(txs.back().version == specie::consensus::TX_VERSION_BRIDGE_LOCK, "the lock is now the LAST tx");
    BOOST_CHECK_MESSAGE(txs[0].outputs[0].owner == Wd(0xA0) && txs[1].outputs[0].owner == Wd(0xB0),
                        "the ordinary txs keep their relative order, now both before the lock");
    specie::tx::BlockBody check;
    check.txs = txs;
    BOOST_CHECK_MESSAGE(specie::consensus::NoTxAfterBridgeOp(check),
                        "assembly output satisfies the receipt-side position rule");
  }
  {
    std::vector<SpecieTransaction> txs{MakeRegisterTx(), MakeTx(1'000'000, {900'000}, 0xA0)};
    MoveBridgeTxLast(txs);
    BOOST_CHECK_MESSAGE(txs.back().version == specie::consensus::TX_VERSION_BRIDGE_REGISTER,
                        "a register moves to the tail too");
  }
  {
    std::vector<SpecieTransaction> ord{MakeTx(1'000, {1}, 0xA0), MakeTx(1'000, {1}, 0xB0)};
    MoveBridgeTxLast(ord);
    BOOST_CHECK(ord[0].outputs[0].owner == Wd(0xA0) && ord[1].outputs[0].owner == Wd(0xB0));
    std::vector<SpecieTransaction> already{MakeTx(1'000, {1}, 0xA0), MakeLockTx(0x10)};
    MoveBridgeTxLast(already);
    BOOST_CHECK(already[0].version == 1 && already[1].version == specie::consensus::TX_VERSION_BRIDGE_LOCK);
  }
}

// spec: def:txexpiry
BOOST_AUTO_TEST_CASE(drops_expired_txs) {
  auto live = MakeTx(1'000'000, {999'000});
  live.expiry_height = 100;
  auto boundary = MakeTx(1'000'000, {999'000});
  boundary.expiry_height = 50;
  auto expired = MakeTx(1'000'000, {999'000});
  expired.expiry_height = 40;
  auto sentinel = MakeTx(1'000'000, {999'000});
  sentinel.expiry_height = 0;
  std::vector<SpecieTransaction> txs{live, boundary, expired, sentinel};
  RecomputeFloatingChange(txs, BASE_FEE, 50);
  BOOST_REQUIRE_MESSAGE(txs.size() == 2, "only the unexpired txs (live + boundary) survive");
  BOOST_CHECK_EQUAL(txs[0].expiry_height, 100u);
  BOOST_CHECK_EQUAL(txs[1].expiry_height, 50u);
}

BOOST_AUTO_TEST_CASE(coinbase_payout_splits_above_a_max) {
  const uint64_t A_MAX = static_cast<uint64_t>(specie::tx::A_MAX);
  const Word owner = Wd(0xC0);

  auto total = [](const std::vector<specie::tx::CoinbaseOutput>& cb) {
    unsigned __int128 t = 0;
    for (const auto& o : cb)
      t += o.amount;
    return t;
  };

  {
    std::vector<specie::tx::CoinbaseOutput> cb;
    specie::node::AppendCoinbaseOutputs(cb, A_MAX, owner);
    BOOST_CHECK_EQUAL(cb.size(), 1u);
    BOOST_CHECK_EQUAL(cb[0].amount, A_MAX);
    BOOST_CHECK_EQUAL(specie::node::CoinbaseOutputCount(A_MAX), 1u);
  }
  {
    std::vector<specie::tx::CoinbaseOutput> cb;
    specie::node::AppendCoinbaseOutputs(cb, A_MAX + 1, owner);
    BOOST_CHECK_EQUAL(cb.size(), 2u);
    for (const auto& o : cb)
      BOOST_CHECK_MESSAGE(o.amount <= A_MAX, "every coinbase output must clear A_MAX");
    BOOST_CHECK(total(cb) == (unsigned __int128)(A_MAX) + 1);
  }
  {
    const uint64_t big = A_MAX * 2 + 7;
    std::vector<specie::tx::CoinbaseOutput> cb;
    specie::node::AppendCoinbaseOutputs(cb, big, owner);
    BOOST_CHECK_EQUAL(cb.size(), specie::node::CoinbaseOutputCount(big));
    for (const auto& o : cb)
      BOOST_CHECK(o.amount <= A_MAX);
    BOOST_CHECK(total(cb) == (unsigned __int128)big);
    BOOST_CHECK_EQUAL(specie::node::CoinbaseOutputCount(big), cb.size());
  }
}

BOOST_AUTO_TEST_CASE(full_consumption_bridge_tx_is_rejected) {
  const uint64_t realized_v2 = specie_realized_fee(BASE_FEE, 2, 1, 0);
  const uint64_t realized_v3 = specie_realized_fee(BASE_FEE, 3, 1, 0);
  const uint64_t REG = static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS);

  SpecieTransaction v2 = MakeLockTx(0x40);
  v2.outputs.clear();
  v2.a_lock = 100'000;
  v2.inputs[0].amount = 100'000 + realized_v2;

  SpecieTransaction v3 = MakeRegisterTx();
  v3.outputs.clear();
  v3.inputs[0].amount = REG + realized_v3;

  SpecieTransaction v1 = MakeTx(1'000'000, {});

  std::vector<SpecieTransaction> txs{v2, v3, v1};
  RecomputeFloatingChange(txs, BASE_FEE, H_LAUNCH);

  bool has_v2 = false, has_v3 = false, has_v1 = false;
  for (const auto& t : txs) {
    if (t.version == 2)
      has_v2 = true;
    if (t.version == 3)
      has_v3 = true;
    if (t.version == 1)
      has_v1 = true;
  }
  BOOST_CHECK_MESSAGE(!has_v2, "v2 n_out==0 (full-consumption lock) is now invalid -> dropped");
  BOOST_CHECK_MESSAGE(!has_v3, "v3-shape: v3 n_out==0 (full-consumption register) is now invalid -> dropped");
  BOOST_CHECK_MESSAGE(!has_v1, "v1 n_out==0 (MalformedNoOutputs) dropped by assembly");
}

BOOST_AUTO_TEST_CASE(byte_budget_after_filter_backfills_includables) {
  const uint64_t realized_fat = specie_realized_fee(BASE_FEE, 1, 1, 2);
  BOOST_REQUIRE(realized_fat >= 1);

  auto fat = MakeTx(1'000'000, {500'000, 400'000});
  fat.inputs[0].sig.assign(4000, 0x07);
  fat.fee_max = 0;

  std::vector<SpecieTransaction> smalls;
  for (int i = 0; i < 5; ++i) {
    auto s = MakeTx(10'000, {1});
    s.fee_max = FEE_MAX_AMPLE;
    smalls.push_back(s);
  }
  const size_t BUDGET = specie::tx::Serialize(fat).size();
  auto ranked = [&] {
    std::vector<SpecieTransaction> v{fat};
    for (auto& s : smalls)
      v.push_back(s);
    return v;
  };

  {
    auto txs = ranked();
    RecomputeFloatingChange(txs, BASE_FEE, H_LAUNCH);
    TruncateToTemplateBytes(txs, BUDGET);
    BOOST_CHECK_MESSAGE(!txs.empty(),
                        "includable txs backfill the template when the top of rank order is un-includable");
    for (const auto& t : txs)
      BOOST_CHECK_MESSAGE(t.inputs[0].sig.size() < 4000, "the survivors are the small includables, not the fat one");
  }
  {
    auto txs = ranked();
    TruncateToTemplateBytes(txs, BUDGET);
    RecomputeFloatingChange(txs, BASE_FEE, H_LAUNCH);
    BOOST_CHECK_MESSAGE(txs.empty(), "control: byte-budget-before-filter starves the template — the pre-fix ordering");
  }
}

BOOST_AUTO_TEST_SUITE_END()
