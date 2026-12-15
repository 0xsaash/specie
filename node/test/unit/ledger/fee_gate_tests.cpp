// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Negative tests for the fee rules at the block value gate, driven over the ledger C ABI.
// Crafted blocks must be rejected with the exact reject code:
// FeeBelowMinimum (13): fee is zero or negative, or base_fee is below the minimum fee floor.
// BadConservation (9): inputs minus outputs differs from realized fee plus security fee; the only
// guard against a crafted or relayed block, since local block generation recomputes change.
// FeeCeilingExceeded (14): realized fee exceeds the signed fee_max ceiling.
// Also covers the security-fee coinbase and a lookup error from the live-coin oracle.

#include <ledger/ledger_abi.h>
#include <tx/transaction.hpp>
#include <chainstate/block_commit.hpp>
#include <consensus/consensus_constants.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <set>
#include <vector>

namespace tx = specie::tx;
using specie::tx::Word;
using specie::tx::Commitment;
using specie::tx::CoinbaseSalt;
using specie::tx::Emission;

namespace {
Word Pat(uint8_t base) {
  Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = base + i;
  return w;
}

struct Out {
  uint64_t amount;
  Word owner;
  Word salt;
};

tx::BlockBody BuildV1Body(uint64_t,
                          uint64_t cb_amount,
                          const Word& cb_owner,
                          uint64_t fee_max,
                          const std::vector<Out>& ins,
                          const std::vector<Out>& outs) {
  tx::BlockBody bb;
  bb.coinbase.push_back(tx::CoinbaseOutput{cb_amount, cb_owner});
  tx::SpecieTransaction t;
  t.version = 1;
  t.fee_max = fee_max;
  t.expiry_height = 4294967295ull;
  for (const auto& i : ins) {
    tx::TxInput in;
    in.amount = i.amount;
    in.owner = i.owner;
    in.salt = i.salt;
    in.index = 0;
    t.inputs.push_back(in);
  }
  for (const auto& o : outs) {
    tx::TxOutput out;
    out.amount = o.amount;
    out.owner = o.owner;
    out.salt = o.salt;
    out.index = 0;
    t.outputs.push_back(out);
  }
  bb.txs.push_back(std::move(t));
  return bb;
}

std::set<Word> g_live;
int32_t LiveFn(const uint8_t* c, void*) {
  Word w{};
  for (int i = 0; i < 48; ++i)
    w[i] = c[i];
  return g_live.count(w) ? 1 : 0;
}

int32_t g_forced_live = 0;
int32_t ForcedLiveFn(const uint8_t*, void*) {
  return g_forced_live;
}

int32_t Gate(const tx::BlockBody& bb,
             uint64_t height,
             uint64_t base_fee,
             int32_t& sub,
             specie_is_live_fn is_live = &LiveFn) {
  sub = 0;
  specie::chainstate::LedgerBlockView lv;
  specie::chainstate::BuildLedgerBlockView(bb, height, lv);
  const SpecieBlockView v = lv.view();
  return specie_ledger_check_block_view(&v, height, base_fee, is_live, nullptr, &sub, nullptr, 0);
}
}

BOOST_AUTO_TEST_SUITE(fee_gate)

BOOST_AUTO_TEST_CASE(v0_17_fee_rejects) {
  const uint64_t H = 5, BASE_FEE = 2;
  const Word owner = Pat(0xA0);
  const Out in{100000, owner, Pat(0x11)};
  Word in_c{};
  BOOST_REQUIRE_MESSAGE(Commitment(in.amount, in.owner, in.salt, in_c), "input commitment");
  g_live.clear();
  g_live.insert(in_c);

  const uint64_t REALIZED = specie_realized_fee(BASE_FEE, 1, 1, 2);
  BOOST_REQUIRE_MESSAGE(REALIZED == 2, "realized_fee(2,1in2out) == 2 (baseline for the crafted surplus)");
  const uint64_t SEC = specie_sec_fee(H, 100000);
  BOOST_REQUIRE_MESSAGE(SEC == 40, "sec_fee(100000) == 40 (floor(4*100000/1e4))");

  {
    std::vector<Out> outs{{40000, Pat(0xC0), Pat(0xC1)}, {100000 - 40000 - REALIZED - SEC, owner, Pat(0xC2)}};
    int32_t sub = 0;
    BOOST_CHECK_MESSAGE(
        Gate(BuildV1Body(H, Emission(H) + SEC, owner, 1000, {in}, outs), H, BASE_FEE, sub) == 0,
        "well-formed v1 fee-bearing block CONNECTS (surplus == realized+sec, cb == emission+sec, weld 7) — sub="
            << sub);
  }

  {
    std::vector<Out> outs{{40000, Pat(0xC0), Pat(0xC1)}, {100000 - 40000 - REALIZED, owner, Pat(0xC2)}};
    int32_t sub = 0;
    const int32_t r = Gate(BuildV1Body(H, Emission(H), owner, 1, {in}, outs), H, BASE_FEE, sub);
    BOOST_CHECK_MESSAGE(
        r == 5 && sub == 14,
        "realized_fee > fee_max -> TxInvalid (5) / FeeCeilingExceeded (ord 14) — got r=" << r << " sub=" << sub);
  }

  // The ceiling covers realized + sec (2 + 40 = 42): fee_max 42 connects, fee_max 41 is refused.
  {
    std::vector<Out> outs{{40000, Pat(0xC0), Pat(0xC1)}, {100000 - 40000 - REALIZED - SEC, owner, Pat(0xC2)}};
    int32_t sub = 0;
    const int32_t r = Gate(BuildV1Body(H, Emission(H) + SEC, owner, 42, {in}, outs), H, BASE_FEE, sub);
    BOOST_CHECK_MESSAGE(r == 0, "fee_max == realized+sec (42) connects — got r=" << r << " sub=" << sub);
  }
  {
    std::vector<Out> outs{{40000, Pat(0xC0), Pat(0xC1)}, {100000 - 40000 - REALIZED - SEC, owner, Pat(0xC2)}};
    int32_t sub = 0;
    const int32_t r = Gate(BuildV1Body(H, Emission(H) + SEC, owner, 41, {in}, outs), H, BASE_FEE, sub);
    BOOST_CHECK_MESSAGE(r == 5 && sub == 14,
                        "fee_max == realized+sec-1 (41) -> FeeCeilingExceeded (ord 14) — got r=" << r
                                                                                                 << " sub=" << sub);
  }

  {
    std::vector<Out> outs{{40000, Pat(0xC0), Pat(0xC1)}, {50000, owner, Pat(0xC2)}};
    int32_t sub = 0;
    const int32_t r = Gate(BuildV1Body(H, Emission(H), owner, 1000, {in}, outs), H, BASE_FEE, sub);
    BOOST_CHECK_MESSAGE(r == 5 && sub == 9,
                        "surplus != realized+sec -> BadConservation (ord 9) — got r=" << r << " sub=" << sub);
  }

  // Conservation is exact: a surplus one unit above or below realized+sec (42) is refused.
  for (const int64_t delta : {int64_t{-1}, int64_t{+1}}) {
    const uint64_t change = static_cast<uint64_t>(int64_t(100000 - 40000 - REALIZED - SEC) + delta);
    std::vector<Out> outs{{40000, Pat(0xC0), Pat(0xC1)}, {change, owner, Pat(0xC2)}};
    int32_t sub = 0;
    const int32_t r = Gate(BuildV1Body(H, Emission(H) + SEC, owner, 1000, {in}, outs), H, BASE_FEE, sub);
    BOOST_CHECK_MESSAGE(r == 5 && sub == 9,
                        "change off by " << delta << " -> BadConservation (ord 9) — got r=" << r << " sub=" << sub);
  }

  {
    std::vector<Out> outs{{60000, Pat(0xC0), Pat(0xC1)}, {60000, owner, Pat(0xC2)}};
    int32_t sub = 0;
    const int32_t r = Gate(BuildV1Body(H, Emission(H), owner, 1000, {in}, outs), H, BASE_FEE, sub);
    BOOST_CHECK_MESSAGE(r == 5 && sub == 13, "Σout > Σin -> FeeBelowMinimum (ord 13) — got r=" << r << " sub=" << sub);
  }

  // Σout == Σin (zero fee) is FeeBelowMinimum, not BadConservation.
  {
    std::vector<Out> outs{{40000, Pat(0xC0), Pat(0xC1)}, {60000, owner, Pat(0xC2)}};
    int32_t sub = 0;
    const int32_t r = Gate(BuildV1Body(H, Emission(H), owner, 1000, {in}, outs), H, BASE_FEE, sub);
    BOOST_CHECK_MESSAGE(r == 5 && sub == 13, "Σout == Σin -> FeeBelowMinimum (ord 13) — got r=" << r << " sub=" << sub);
  }

  // base_fee 1 with a body that balances at base_fee 1, so the floor is the only defect.
  {
    const uint64_t realized1 = specie_realized_fee(1, 1, 1, 2);
    BOOST_REQUIRE_EQUAL(realized1, 1u);
    std::vector<Out> outs{{40000, Pat(0xC0), Pat(0xC1)}, {100000 - 40000 - realized1 - SEC, owner, Pat(0xC2)}};
    int32_t sub = 0;
    const int32_t r = Gate(BuildV1Body(H, Emission(H) + SEC, owner, 1000, {in}, outs), H, 1, sub);
    BOOST_CHECK_MESSAGE(r == 5 && sub == 13,
                        "base_fee < F_FEE -> FeeBelowMinimum (ord 13) — got r=" << r << " sub=" << sub);
  }

  {
    std::vector<Out> outs{{100, Pat(0xC0), Pat(0xC1)}, {100000 - 100 - REALIZED, owner, Pat(0xC2)}};
    int32_t sub = 0;
    const int32_t r = Gate(BuildV1Body(H, Emission(H), owner, 1000, {in}, outs), H, BASE_FEE, sub);
    BOOST_CHECK_MESSAGE(r == 5 && sub == 4, "sub-FLOOR output -> BelowFloor (ord 4) — got r=" << r << " sub=" << sub);
  }

  // FLOOR is 21000: an output of exactly 21000 connects, 20999 is BelowFloor.
  {
    std::vector<Out> outs{{21000, Pat(0xC0), Pat(0xC1)}, {100000 - 21000 - REALIZED - SEC, owner, Pat(0xC2)}};
    int32_t sub = 0;
    const int32_t r = Gate(BuildV1Body(H, Emission(H) + SEC, owner, 1000, {in}, outs), H, BASE_FEE, sub);
    BOOST_CHECK_MESSAGE(r == 0, "output == FLOOR (21000) connects — got r=" << r << " sub=" << sub);
  }
  {
    std::vector<Out> outs{{20999, Pat(0xC0), Pat(0xC1)}, {100000 - 20999 - REALIZED - SEC, owner, Pat(0xC2)}};
    int32_t sub = 0;
    const int32_t r = Gate(BuildV1Body(H, Emission(H) + SEC, owner, 1000, {in}, outs), H, BASE_FEE, sub);
    BOOST_CHECK_MESSAGE(r == 5 && sub == 4,
                        "output == FLOOR-1 (20999) -> BelowFloor (ord 4) — got r=" << r << " sub=" << sub);
  }
}

// spec: rule:secfee
BOOST_AUTO_TEST_CASE(sec_fee_epoch6_coinbase_and_conservation) {
  const uint64_t H6 = 6 * 210000, BASE_FEE = 2;
  const Word owner = Pat(0xB0);
  const Out in{1'000'000, owner, Pat(0x21)};
  Word in_c{};
  BOOST_REQUIRE_MESSAGE(Commitment(in.amount, in.owner, in.salt, in_c), "input commitment");
  g_live.clear();
  g_live.insert(in_c);

  const uint64_t REALIZED = specie_realized_fee(BASE_FEE, 1, 1, 2);
  const uint64_t SEC = specie_sec_fee(H6, in.amount);
  BOOST_REQUIRE_MESSAGE(SEC == 400, "epoch-6 sec_fee(1e6) == 400 (else the KAT drifted)");
  const uint64_t recip = 40000;
  const uint64_t change = in.amount - REALIZED - SEC - recip;
  const uint64_t cb_paid = Emission(H6) + SEC;

  {
    std::vector<Out> outs{{recip, Pat(0xC0), Pat(0xC1)}, {change, owner, Pat(0xC2)}};
    int32_t sub = 0;
    BOOST_CHECK_MESSAGE(Gate(BuildV1Body(H6, cb_paid, owner, 1000, {in}, outs), H6, BASE_FEE, sub) == 0,
                        "epoch-6 block CONNECTS (surplus == realized+sec; cb == emission+Σsec) — sub=" << sub);
  }

  {
    std::vector<Out> outs{{recip, Pat(0xC0), Pat(0xC1)}, {change, owner, Pat(0xC2)}};
    int32_t sub = 0;
    const int32_t r = Gate(BuildV1Body(H6, Emission(H6), owner, 1000, {in}, outs), H6, BASE_FEE, sub);
    BOOST_CHECK_MESSAGE(r == 1, "coinbase omits Σsec_fee -> CoinbaseWrongEmission (BlockReject 1) — got r=" << r);
  }

  {
    const uint64_t change_no_sec = in.amount - REALIZED - recip;
    std::vector<Out> outs{{recip, Pat(0xC0), Pat(0xC1)}, {change_no_sec, owner, Pat(0xC2)}};
    int32_t sub = 0;
    const int32_t r = Gate(BuildV1Body(H6, cb_paid, owner, 1000, {in}, outs), H6, BASE_FEE, sub);
    BOOST_CHECK_MESSAGE(r == 5 && sub == 9,
                        "surplus == realized (no sec) -> BadConservation (ord 9) — r=" << r << " sub=" << sub);
  }
}

// spec: rule:releaseheight

BOOST_AUTO_TEST_CASE(oracle_lookup_error_propagates_as_a_distinct_code) {
  const uint64_t H = 5, BASE_FEE = 2;
  const Word owner = Pat(0xA0);
  const Out in{100000, owner, Pat(0x11)};
  const tx::BlockBody bb = BuildV1Body(H, 100000, owner, 2, {in}, {{99998, owner, Pat(0x22)}});
  int32_t sub = 0;

  g_forced_live = -1;
  const int32_t r = Gate(bb, H, BASE_FEE, sub, &ForcedLiveFn);
  BOOST_CHECK_MESSAGE(r == -2, "an is_live error must return the distinct oracle-error code (-2), got " << r);

  g_forced_live = 0;
  const int32_t r_ok = Gate(bb, H, BASE_FEE, sub, &ForcedLiveFn);
  BOOST_CHECK_MESSAGE(r_ok == 5 && sub == 5,
                      "a not-live (0) oracle answer is UnknownInput (TxInvalid 5 / ord 5), not the -2 error; got r="
                          << r_ok << " sub=" << sub);
}

BOOST_AUTO_TEST_SUITE_END()
