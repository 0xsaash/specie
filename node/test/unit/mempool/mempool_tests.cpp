// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the mempool accept pipeline and pool mechanics.
// The pipeline test checks the cheap-before-expensive reject ordering (structure, conservation,
// fee, floor, membership, signatures last), then acceptance, conflicts, duplicates, block removal
// and fee-ordered templates, using a committed signature fixture so no keys are generated at runtime.
// Further cases cover eviction, expiry, the prefix index, bridge-lock rejection, peer-penalty
// categories, network-bound signatures, the verified-signature cache, and equal-commitment
// twin spends (def:placement P2): admission by live instance count, distinct placement, and connect.
// The membership oracle is an in-memory coin state; mempool operations hold cs_main.

#include <mempool/mempool.hpp>
#include "util/mempool_fixture.hpp"

#include <chainstate/block_transition.hpp>
#include <ledger/coin_state.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/signing_domain.hpp>
#include <ledger/ledger_abi.h>
#include <sync.h>
#include <kernel/cs_main.h>
#include <util/time.h>

#include <boost/test/unit_test.hpp>

#include <chrono>
#include <cstdint>
#include <fstream>
#include <vector>

using namespace specie::tx;
using namespace specie::testfix;
using specie::mempool::Mempool;
using specie::mempool::AcceptResult;
using specie::ledger::CoinState;

namespace {
void InsertCoin(CoinState& eng, const Word& c) {
  std::vector<uint64_t> slot;
  BOOST_REQUIRE(eng.PeekCreates(1, slot));
  BOOST_REQUIRE_EQUAL(slot.size(), 1u);
  specie::ledger::PlacedBlock b;
  b.txs.push_back({{}, {{c, slot[0]}}});
  specie::ledger::Word r{};
  std::vector<uint8_t> rec;
  BOOST_REQUIRE(eng.ApplyPlaced(b, r, rec) == specie::ledger::CoinStateStatus::OK);
  BOOST_REQUIRE(eng.Checkpoint() == specie::ledger::CoinStateStatus::OK);
}
void InsertOpening(CoinState& eng, uint64_t amt, const Word& owner, const Word& salt) {
  Word c{};
  if (Commitment(amt, owner, salt, c))
    InsertCoin(eng, c);
}

auto Oracle(CoinState& eng) {
  return [&eng](const uint8_t* c) {
    std::vector<uint64_t> slots;
    if (!eng.LiveSlots(c, slots))
      return 0;
    return static_cast<int>(slots.size());
  };
}

bool AlwaysVerify(const SpecieTransaction&) {
  return true;
}

SpecieTransaction UnsignedTx(uint64_t in_amt,
                             const Word& owner,
                             const Word& salt,
                             uint64_t out_amt,
                             uint64_t fee_max = 0) {
  SpecieTransaction t;
  t.fee_max = fee_max;
  t.inputs.push_back({in_amt, owner, salt, std::vector<uint8_t>(6404, 0x07)});
  t.outputs.push_back({out_amt, Wd(0xC0), Wd(0xC1)});
  return t;
}

bool LoadFixture(const char* path, Word& owner, std::vector<std::vector<uint8_t>>& sigs) {
  std::ifstream f(path, std::ios::binary);
  if (!f)
    return false;
  f.read(reinterpret_cast<char*>(owner.data()), 48);
  if (f.gcount() != 48)
    return false;
  for (int i = 0; i < FIXTURE_NSIGS; ++i) {
    uint8_t lb[4];
    f.read(reinterpret_cast<char*>(lb), 4);
    if (f.gcount() != 4)
      return false;
    uint32_t len = lb[0] | (lb[1] << 8) | (lb[2] << 16) | (uint32_t(lb[3]) << 24);
    std::vector<uint8_t> s(len);
    f.read(reinterpret_cast<char*>(s.data()), len);
    if ((uint32_t)f.gcount() != len)
      return false;
    sigs.push_back(std::move(s));
  }
  return true;
}
}

BOOST_AUTO_TEST_SUITE(mempool)

BOOST_AUTO_TEST_CASE(accept_pipeline_and_mechanics) {
  CoinState eng;
  LOCK(::cs_main);
  const int64_t FLOOR = specie::consensus::FLOOR_UNITS;

  {
    Mempool mp(1 << 20, Oracle(eng));
    SpecieTransaction t0;
    t0.outputs.push_back({500, Wd(1), Wd(2)});
    BOOST_CHECK_MESSAGE(mp.Accept(t0) == AcceptResult::REJECT_STRUCTURE, "no inputs -> REJECT_STRUCTURE");
    BOOST_CHECK_MESSAGE(mp.Accept(UnsignedTx(100, Wd(0x10), Wd(0x11), 200)) == AcceptResult::REJECT_CONSERVATION,
                        "Σin < Σout -> REJECT_CONSERVATION");
    BOOST_CHECK_MESSAGE(mp.Accept(UnsignedTx(1000, Wd(0x12), Wd(0x13), 1000)) == AcceptResult::REJECT_FEE,
                        "fee_max < F_FEE -> REJECT_FEE");
    {
      SpecieTransaction ft;
      ft.fee_max = FEE;
      ft.inputs.push_back({FLOOR * 3, Wd(0x14), Wd(0x15), std::vector<uint8_t>(6404, 0x07)});
      ft.outputs.push_back({FLOOR, Wd(0xC0), Wd(0xC1)});
      ft.outputs.push_back({FLOOR - 1, Wd(0xC2), Wd(0xC3)});
      BOOST_CHECK_MESSAGE(mp.Accept(ft) == AcceptResult::REJECT_FLOOR, "n_out>=2 output < FLOOR -> REJECT_FLOOR");
    }
    BOOST_CHECK_MESSAGE(mp.Accept(UnsignedTx(FLOOR, Wd(0x14), Wd(0x15), FLOOR - 1, FEE)) ==
                            AcceptResult::REJECT_MEMBERSHIP,
                        "n_out==1 sub-FLOOR is FLOOR-exempt -> reaches membership");
    auto tm = UnsignedTx(50000, Wd(0x16), Wd(0x17), 49000, FEE);
    BOOST_CHECK_MESSAGE(mp.Accept(tm) == AcceptResult::REJECT_MEMBERSHIP, "input not in R -> REJECT_MEMBERSHIP");
    InsertOpening(eng, 50000, Wd(0x16), Wd(0x17));
    BOOST_CHECK_MESSAGE(mp.Accept(tm) == AcceptResult::REJECT_SIGNATURE, "live coin + garbage sig -> REJECT_SIGNATURE");
  }

  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs),
                        "load node/test/fixtures/mempool_keys.bin (run gen_mempool_fixture)");
  BOOST_REQUIRE_MESSAGE((int)sigs.size() == FIXTURE_NSIGS, "fixture has FIXTURE_NSIGS signatures");

  InsertOpening(eng, COIN1_AMOUNT, owner, Coin1Salt());
  InsertOpening(eng, COIN2_AMOUNT, owner, Coin2Salt());
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  m.t1b.inputs[0].sig = sigs[1];
  m.t1c.inputs[0].sig = sigs[2];
  m.tA.inputs[0].sig = sigs[3];

  Mempool mp(1 << 20, Oracle(eng), Mempool::DEFAULT_EXPIRY);
  Word id1{};
  Txid(m.t1, 3u, 0, id1);
  BOOST_CHECK_MESSAGE(mp.Accept(m.t1) == AcceptResult::ACCEPTED, "real signed tx -> ACCEPTED");
  BOOST_CHECK_MESSAGE(mp.Exists(id1) && mp.Size() == 1, "pooled");
  BOOST_CHECK_MESSAGE(mp.Accept(m.t1) == AcceptResult::REJECT_DUPLICATE, "same tx -> REJECT_DUPLICATE");

  BOOST_CHECK_MESSAGE(mp.Accept(m.t1b) == AcceptResult::REJECT_CONFLICT, "higher-fee_max same-input -> NO replace");
  BOOST_CHECK_MESSAGE(mp.Size() == 1 && mp.Exists(id1), "first-seen incumbent t1 kept");
  BOOST_CHECK_MESSAGE(mp.Accept(m.t1c) == AcceptResult::REJECT_CONFLICT,
                      "another same-input conflict -> REJECT_CONFLICT");

  BOOST_CHECK_MESSAGE(mp.Accept(m.tA) == AcceptResult::ACCEPTED, "tA (coin2) accepted");
  BOOST_CHECK_MESSAGE(mp.Size() == 2, "pool has t1 + tA");
  Word idA{};
  Txid(m.tA, 3u, 0, idA);
  {
    const auto tmpl = mp.CollectForTemplate(1 << 20);
    BOOST_REQUIRE_MESSAGE(tmpl.size() == 2, "template holds both");
    BOOST_CHECK_MESSAGE(tmpl[0].txid == id1, "equal-rank template is FIFO: first-seen t1 ranks first");
    bool desc = true;
    for (size_t i = 1; i < tmpl.size(); ++i)
      if (Mempool::FeerateLess(tmpl[i - 1].sec_fee, tmpl[i - 1].tx_load, tmpl[i].sec_fee, tmpl[i].tx_load))
        desc = false;
    BOOST_CHECK_MESSAGE(desc, "template is fee-density-DESC (sec_fee / tx_load non-increasing)");
  }

  mp.RemoveForBlock({m.tA});
  BOOST_CHECK_MESSAGE(!mp.Exists(idA) && mp.Size() == 1, "removeForBlock dropped the mined tx");

  uint64_t fee = 0;
  bool repl = true;
  BOOST_CHECK_MESSAGE(mp.EntryInfo(id1, fee, repl) && fee == FEE && !repl,
                      "EntryInfo reports declared fee_max + bip125-replaceable=false");
}

BOOST_AUTO_TEST_CASE(dust_spend_below_minimum_fee_is_rejected) {
  // Single-output v1 txs are FLOOR-exempt, so 0-unit coins exist in R. Spending one can never
  // satisfy block-time conservation: the paid fee is sin - sout - extra_out <= sin, which is below
  // realized(F_FEE) + sec, and realized only grows with the base fee. Admission must reject the
  // dust spend rather than pool a permanently unminable tx (the ceiling check alone admits it,
  // because fee_max can be declared above what the inputs can actually pay).
  CoinState eng;
  LOCK(::cs_main);
  Mempool mp(1 << 20, Oracle(eng));
  const uint64_t fee = static_cast<uint64_t>(specie::consensus::F_FEE_UNITS);

  InsertOpening(eng, 0, Wd(0x20), Wd(0x21));
  BOOST_CHECK_MESSAGE(mp.Accept(UnsignedTx(0, Wd(0x20), Wd(0x21), 0, fee)) == AcceptResult::REJECT_FEE,
                      "spending a 0-unit coin is rejected: its inputs can never cover the minimum fee");

  InsertOpening(eng, 50000, Wd(0x22), Wd(0x23));
  BOOST_CHECK_MESSAGE(mp.Accept(UnsignedTx(50000, Wd(0x22), Wd(0x23), 49000, 1000)) == AcceptResult::REJECT_SIGNATURE,
                      "a spend whose inputs cover the minimum fee passes the gate (garbage sig -> REJECT_SIGNATURE)");
}

BOOST_AUTO_TEST_CASE(feerate_ordering) {
  BOOST_CHECK_MESSAGE(Mempool::FeerateLess(100, 1000, 20, 100),
                      "A(fee100/1000B = .10) ranks BELOW B(fee20/100B = .20) despite higher absolute fee");
  BOOST_CHECK_MESSAGE(!Mempool::FeerateLess(20, 100, 100, 1000), "B(.20) ranks above A(.10)");
  BOOST_CHECK_MESSAGE(!Mempool::FeerateLess(10, 100, 20, 200) && !Mempool::FeerateLess(20, 200, 10, 100),
                      "equal feerate -> neither strictly less");
  BOOST_CHECK_MESSAGE(Mempool::FeerateLess(5, 100, 9, 100) && !Mempool::FeerateLess(9, 100, 5, 100),
                      "same size -> feerate order == absolute-fee order");
}

BOOST_AUTO_TEST_CASE(bridge_lock_structural_dispatch_rejects) {
  CoinState eng;
  LOCK(::cs_main);
  Mempool mp(1 << 20, Oracle(eng));

  // spec: def:bridgelock
  {
    SpecieTransaction t =
        UnsignedTx(static_cast<uint64_t>(specie::consensus::FLOOR_UNITS) * 3, Wd(0x10), Wd(0x11), 0, FEE);
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.a_lock = static_cast<uint64_t>(specie::consensus::MIN_LOCK_AMOUNT_UNITS);
    t.mint_selector = 5;
    t.dest = Wd(0x55);
    t.nonce = Wd(0x56);
    BOOST_CHECK_MESSAGE(mp.Accept(t) == AcceptResult::REJECT_MEMBERSHIP,
                        "v2 with zero chain_id is connect-valid -> must NOT be rejected on structure");
  }
}

BOOST_AUTO_TEST_CASE(bridge_lock_below_lock_minimum_is_rejected) {
  CoinState eng;
  LOCK(::cs_main);
  Mempool mp(1 << 20, Oracle(eng));

  const uint64_t FLOOR = static_cast<uint64_t>(specie::consensus::FLOOR_UNITS);
  const uint64_t MIN_LOCK = static_cast<uint64_t>(specie::consensus::MIN_LOCK_AMOUNT_UNITS);

  auto lock_tx = [&](uint64_t a_lock) {
    SpecieTransaction t = UnsignedTx(FLOOR * 3, Wd(0x10), Wd(0x11), 0, FEE);
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.a_lock = a_lock;
    t.mint_selector = 5;
    t.dest = Wd(0x55);
    t.nonce = Wd(0x56);
    return t;
  };

  BOOST_CHECK_MESSAGE(mp.Accept(lock_tx(FLOOR)) == AcceptResult::REJECT_FLOOR,
                      "a_lock == FLOOR (21000) is below MIN_LOCK_AMOUNT (21084) -> REJECT_FLOOR");
  BOOST_CHECK_MESSAGE(mp.Accept(lock_tx(MIN_LOCK - 1)) == AcceptResult::REJECT_FLOOR,
                      "a_lock == MIN_LOCK-1 (21083) is below MIN_LOCK_AMOUNT -> REJECT_FLOOR");
  BOOST_CHECK_MESSAGE(mp.Accept(lock_tx(MIN_LOCK)) == AcceptResult::REJECT_MEMBERSHIP,
                      "a_lock == MIN_LOCK (21084) clears the lock floor -> reaches membership, not REJECT_FLOOR");
}

BOOST_AUTO_TEST_CASE(n_out_zero_is_version_specific_not_a_structural_punish) {
  CoinState eng;
  LOCK(::cs_main);
  Mempool mp(1 << 20, Oracle(eng));

  {
    SpecieTransaction t = UnsignedTx(1000, Wd(0x10), Wd(0x11), 0, FEE);
    t.outputs.clear();
    BOOST_CHECK_MESSAGE(mp.Accept(t) == AcceptResult::REJECT_STRUCTURE,
                        "v1 n_out==0 is MalformedNoOutputs -> REJECT_STRUCTURE (control)");
  }
  {
    SpecieTransaction t =
        UnsignedTx(static_cast<uint64_t>(specie::consensus::FLOOR_UNITS) * 3, Wd(0x10), Wd(0x11), 0, FEE);
    t.outputs.clear();
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.expiry_height = 1'000'000;
    t.chain_id = Wd(0x33);
    t.mint_selector = 5;
    t.dest = Wd(0x55);
    t.nonce = Wd(0x56);
    t.a_lock = static_cast<uint64_t>(specie::consensus::FLOOR_UNITS);
    BOOST_CHECK_MESSAGE(mp.Accept(t) != AcceptResult::REJECT_STRUCTURE,
                        "v2 n_out==0 (full-consumption lock) must NOT be a cat-1 structural reject");
  }
}

// spec: rule:bridgeregister
BOOST_AUTO_TEST_CASE(malformed_envelope_v3_rejected_before_verify) {
  CoinState eng;
  LOCK(::cs_main);
  Mempool mp(1 << 20, Oracle(eng));

  SpecieTransaction t = UnsignedTx(1000, Wd(0x10), Wd(0x11), 500, FEE);
  t.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
  t.expiry_height = 1'000'000;
  BOOST_CHECK_MESSAGE(mp.Accept(t) == AcceptResult::REJECT_STRUCTURE,
                      "malformed-envelope v3 rejected at admission (envelope mirror), before the XMSS verify");
}

BOOST_AUTO_TEST_CASE(parity_with_block_value_gate) {
  CoinState eng;
  LOCK(::cs_main);
  Mempool mp(1 << 20, Oracle(eng));
  const std::vector<uint8_t> SIG(6404, 0x07);
  const uint64_t FL = static_cast<uint64_t>(specie::consensus::FLOOR_UNITS);

  {
    SpecieTransaction t;
    t.fee_max = 1'000;
    t.inputs.push_back({1'000'000, Wd(0x30), Wd(0x31), SIG});
    t.inputs.push_back({1'000'000, Wd(0x30), Wd(0x31), SIG});
    t.outputs.push_back({FL, Wd(0xC0), Wd(0xC1)});
    BOOST_CHECK_MESSAGE(mp.Accept(t) == AcceptResult::REJECT_MEMBERSHIP,
                        "two equal inputs with no live instances -> REJECT_MEMBERSHIP");
  }
  {
    SpecieTransaction t;
    t.fee_max = static_cast<uint64_t>(specie::consensus::F_FEE_UNITS);
    t.inputs.push_back({1'000'000, Wd(0x40), Wd(0x41), SIG});
    t.inputs.push_back({1'000'000, Wd(0x42), Wd(0x43), SIG});
    t.outputs.push_back({FL, Wd(0xE0), Wd(0xE1)});
    BOOST_REQUIRE_MESSAGE(
        specie_realized_fee(specie::consensus::F_FEE_UNITS, t.version, 2, 1) + specie_sec_fee(0, 2'000'000) >
            static_cast<uint64_t>(specie::consensus::F_FEE_UNITS),
        "fixture premise: realized+sec for a 2-in tx exceeds F_FEE even at the cheapest legal baseFee");
    BOOST_CHECK_MESSAGE(mp.Accept(t) == AcceptResult::REJECT_FEE, "realized > fee_max at the floor -> REJECT_FEE");

    t.fee_max = 1'000;
    BOOST_CHECK_MESSAGE(mp.Accept(t) == AcceptResult::REJECT_MEMBERSHIP, "adequate ceiling -> past the fee gate");
  }
  {
    SpecieTransaction t;
    t.fee_max = specie::tx::A_MAX + 1;
    t.inputs.push_back({specie::tx::A_MAX, Wd(0x32), Wd(0x33), SIG});
    t.outputs.push_back({FL, Wd(0xC0), Wd(0xC1)});
    BOOST_CHECK_MESSAGE(mp.Accept(t) == AcceptResult::REJECT_CONSERVATION, "fee_max > A_MAX -> reject");
  }
  {
    SpecieTransaction t;
    t.fee_max = FEE;
    t.inputs.push_back({1'000'000, Wd(0x36), Wd(0x37), SIG});
    t.outputs.push_back({FL, Wd(0xD0), Wd(0xD1)});
    t.outputs.push_back({FL, Wd(0xD0), Wd(0xD1)});
    BOOST_CHECK_MESSAGE(mp.Accept(t) != AcceptResult::REJECT_STRUCTURE,
                        "duplicate output commitment is connect-valid (multimap) -> must NOT be rejected on structure");
  }
}

BOOST_AUTO_TEST_CASE(capacity_eviction_and_full) {
  CoinState eng;
  LOCK(::cs_main);

  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs) &&
                            (int)sigs.size() == FIXTURE_NSIGS,
                        "fixture");
  InsertOpening(eng, COIN1_AMOUNT, owner, Coin1Salt());
  InsertOpening(eng, COIN2_AMOUNT, owner, Coin2Salt());
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.t1b.inputs[0].sig = sigs[1];
  m.tA.inputs[0].sig = sigs[3];

  size_t cap = Serialize(m.tA).size();
  {
    const size_t b = Serialize(m.t1b).size();
    if (b > cap)
      cap = b;
  }

  Word idA{}, id1b{};
  Txid(m.tA, 3u, 0, idA);
  Txid(m.t1b, 3u, 0, id1b);

  {
    Mempool mp(cap, Oracle(eng));
    BOOST_REQUIRE_MESSAGE(mp.Accept(m.tA) == AcceptResult::ACCEPTED, "tA (fee_max=FEE) in first");
    BOOST_CHECK_MESSAGE(mp.Accept(m.t1b) == AcceptResult::REJECT_FULL,
                        "higher-fee_max t1b into a full pool self-evicts -> REJECT_FULL (first-seen wins)");
    BOOST_CHECK_MESSAGE(mp.Size() == 1 && mp.Exists(idA) && !mp.Exists(id1b), "first-seen tA survives");
  }

  {
    Mempool mp(cap, Oracle(eng));
    BOOST_REQUIRE_MESSAGE(mp.Accept(m.t1b) == AcceptResult::ACCEPTED, "t1b (fee_max=FEE+10) in first");
    BOOST_CHECK_MESSAGE(mp.Accept(m.tA) == AcceptResult::REJECT_FULL, "tA into full pool -> REJECT_FULL");
    BOOST_CHECK_MESSAGE(mp.Size() == 1 && mp.Exists(id1b) && !mp.Exists(idA), "first-seen t1b survives");
  }
}

BOOST_AUTO_TEST_CASE(capacity_rank_eviction) {
  CoinState eng;
  LOCK(::cs_main);
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs) &&
                            (int)sigs.size() == FIXTURE_NSIGS,
                        "fixture");
  InsertOpening(eng, COIN2_AMOUNT, owner, Coin2Salt());
  InsertOpening(eng, COIN3_AMOUNT, owner, Coin3Salt());
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.tA.inputs[0].sig = sigs[3];
  m.tHi.inputs[0].sig = sigs[4];
  BOOST_REQUIRE_MESSAGE(Serialize(m.tA).size() == Serialize(m.tHi).size(), "tA and tHi are the same size");
  const size_t cap = Serialize(m.tHi).size();
  Word idA{}, idHi{};
  Txid(m.tA, 3u, 0, idA);
  Txid(m.tHi, 3u, 0, idHi);

  {
    Mempool mp(cap, Oracle(eng));
    BOOST_REQUIRE_MESSAGE(mp.Accept(m.tA) == AcceptResult::ACCEPTED, "lower-rank tA (50M) in first");
    BOOST_CHECK_MESSAGE(mp.Accept(m.tHi) == AcceptResult::ACCEPTED,
                        "higher-rank tHi (90M) ADMITTED — evicts the incumbent");
    BOOST_CHECK_MESSAGE(mp.Size() == 1 && mp.Exists(idHi) && !mp.Exists(idA),
                        "tHi kept, lower-rank tA evicted — RANK, not order");
  }

  {
    Mempool mp(cap, Oracle(eng));
    BOOST_REQUIRE_MESSAGE(mp.Accept(m.tHi) == AcceptResult::ACCEPTED, "higher-rank tHi (90M) in first");
    BOOST_CHECK_MESSAGE(mp.Accept(m.tA) == AcceptResult::REJECT_FULL, "lower-rank tA (50M) -> REJECT_FULL for RANK");
    BOOST_CHECK_MESSAGE(mp.Size() == 1 && mp.Exists(idHi) && !mp.Exists(idA), "higher-rank tHi survives");
  }
}

BOOST_AUTO_TEST_CASE(template_order_is_rank_then_fifo) {
  CoinState eng;
  LOCK(::cs_main);
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs) &&
                            (int)sigs.size() == FIXTURE_NSIGS,
                        "fixture");
  InsertOpening(eng, COIN2_AMOUNT, owner, Coin2Salt());
  InsertOpening(eng, COIN3_AMOUNT, owner, Coin3Salt());
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.tA.inputs[0].sig = sigs[3];
  m.tHi.inputs[0].sig = sigs[4];
  Word idA{}, idHi{};
  Txid(m.tA, 3u, 0, idA);
  Txid(m.tHi, 3u, 0, idHi);

  Mempool mp(1 << 20, Oracle(eng));
  BOOST_REQUIRE_MESSAGE(mp.Accept(m.tA) == AcceptResult::ACCEPTED, "tA admitted FIRST (older seq, LOWER rank)");
  BOOST_REQUIRE_MESSAGE(mp.Accept(m.tHi) == AcceptResult::ACCEPTED, "tHi admitted SECOND (newer seq, HIGHER rank)");
  const auto tmpl = mp.CollectForTemplate(1 << 20);
  BOOST_REQUIRE_EQUAL(tmpl.size(), 2u);
  BOOST_CHECK_MESSAGE(tmpl[0].txid == idHi, "higher-rank tHi ranks FIRST despite the older tA — rank beats FIFO");
  BOOST_CHECK_MESSAGE(tmpl[1].txid == idA, "lower-rank tA second");
}

BOOST_AUTO_TEST_CASE(template_knapsack_skips_too_large_high_rank) {
  CoinState eng;
  LOCK(::cs_main);
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs) &&
                            (int)sigs.size() == FIXTURE_NSIGS,
                        "fixture");
  InsertOpening(eng, COIN2_AMOUNT, owner, Coin2Salt());
  InsertOpening(eng, COIN3_AMOUNT, owner, Coin3Salt());
  InsertOpening(eng, COIN4_AMOUNT, owner, Coin4Salt());
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.tA.inputs[0].sig = sigs[3];
  m.tHi2.inputs[0].sig = sigs[5];
  m.tHi2.inputs[1].sig = sigs[5];
  const size_t bA = Serialize(m.tA).size(), bHi2 = Serialize(m.tHi2).size();
  BOOST_REQUIRE_MESSAGE(bHi2 > bA, "tHi2 is the strictly larger tx (2 inputs)");
  BOOST_REQUIRE_MESSAGE(Mempool::FeerateLess(COIN2_AMOUNT, bA, COIN3_AMOUNT + COIN4_AMOUNT, bHi2),
                        "tHi2 (180M) is strictly HIGHER Σin/byte rank than tA (50M)");
  Word idA{}, idHi2{};
  Txid(m.tA, 3u, 0, idA);
  Txid(m.tHi2, 3u, 0, idHi2);

  Mempool mp(1 << 20, Oracle(eng));
  BOOST_REQUIRE_MESSAGE(mp.Accept(m.tA) == AcceptResult::ACCEPTED, "tA (50M, 1-in) pooled");
  BOOST_REQUIRE_MESSAGE(mp.Accept(m.tHi2) == AcceptResult::ACCEPTED, "tHi2 (180M, 2-in) pooled");

  const auto tmpl = mp.CollectForTemplate(bHi2 - 1);
  BOOST_REQUIRE_EQUAL(tmpl.size(), 1u);
  BOOST_CHECK_MESSAGE(tmpl[0].txid == idA,
                      "smaller lower-rank tA picked; too-large higher-rank tHi2 SKIPPED (byte-greedy)");
}

BOOST_AUTO_TEST_CASE(time_based_expiry) {
  CoinState eng;
  LOCK(::cs_main);

  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs) &&
                            (int)sigs.size() == FIXTURE_NSIGS,
                        "fixture");
  InsertOpening(eng, COIN1_AMOUNT, owner, Coin1Salt());
  InsertOpening(eng, COIN2_AMOUNT, owner, Coin2Salt());
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.t1b.inputs[0].sig = sigs[1];
  m.tA.inputs[0].sig = sigs[3];
  Word idA{}, id1b{};
  Txid(m.tA, 3u, 0, idA);
  Txid(m.t1b, 3u, 0, id1b);

  const std::chrono::seconds kExpiry{10};

  {
    Mempool mp(1 << 20, Oracle(eng), kExpiry);
    SetMockTime(std::chrono::seconds{1000});
    BOOST_REQUIRE_MESSAGE(mp.Accept(m.tA) == AcceptResult::ACCEPTED, "tA accepted at t=1000");
    SetMockTime(std::chrono::seconds{1011});
    BOOST_CHECK_MESSAGE(mp.Accept(m.t1b) == AcceptResult::ACCEPTED, "t1b accepted at t=1011");
    BOOST_CHECK_MESSAGE(mp.Size() == 1 && mp.Exists(id1b) && !mp.Exists(idA),
                        "expired tA dropped on the accept; fresh t1b kept");
  }

  {
    Mempool mp(1 << 20, Oracle(eng), kExpiry);
    SetMockTime(std::chrono::seconds{2000});
    BOOST_REQUIRE_MESSAGE(mp.Accept(m.tA) == AcceptResult::ACCEPTED, "tA accepted at t=2000");
    SetMockTime(std::chrono::seconds{2005});
    BOOST_CHECK_MESSAGE(mp.Accept(m.t1b) == AcceptResult::ACCEPTED, "t1b accepted at t=2005");
    BOOST_CHECK_MESSAGE(mp.Size() == 2 && mp.Exists(idA) && mp.Exists(id1b), "both within TTL — nothing expired");
  }

  {
    Mempool mp(1 << 20, Oracle(eng), kExpiry);
    SetMockTime(std::chrono::seconds{3000});
    BOOST_REQUIRE_MESSAGE(mp.Accept(m.tA) == AcceptResult::ACCEPTED, "tA accepted at t=3000");
    SetMockTime(std::chrono::seconds{3011});
    BOOST_CHECK_MESSAGE(mp.Accept(m.t1b, true) == AcceptResult::ACCEPTED, "t1b test_accept ok");
    BOOST_CHECK_MESSAGE(mp.Size() == 1 && mp.Exists(idA),
                        "test_accept must NOT expire the incumbent — testmempoolaccept is read-only");
    BOOST_CHECK_MESSAGE(mp.Accept(m.t1b) == AcceptResult::ACCEPTED, "the real (mutating) accept proceeds");
    BOOST_CHECK_MESSAGE(!mp.Exists(idA),
                        "and the mutating accept DOES expire tA — proving the test_only skip above is real");
  }

  SetMockTime(std::chrono::seconds{0});
}

BOOST_AUTO_TEST_CASE(expired_incumbent_unblocks_resubmit_and_conflict) {
  CoinState eng;
  LOCK(::cs_main);
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs) &&
                            (int)sigs.size() == FIXTURE_NSIGS,
                        "fixture");
  InsertOpening(eng, COIN1_AMOUNT, owner, Coin1Salt());
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  m.t1b.inputs[0].sig = sigs[1];
  Word id1{}, id1b{};
  Txid(m.t1, 3u, 0, id1);
  Txid(m.t1b, 3u, 0, id1b);
  const std::chrono::seconds kExpiry{10};

  {
    Mempool mp(1 << 20, Oracle(eng), kExpiry);
    SetMockTime(std::chrono::seconds{1000});
    BOOST_REQUIRE_MESSAGE(mp.Accept(m.t1) == AcceptResult::ACCEPTED, "t1 accepted at t=1000");
    SetMockTime(std::chrono::seconds{1011});
    BOOST_CHECK_MESSAGE(mp.Accept(m.t1, true) == AcceptResult::REJECT_DUPLICATE,
                        "test_accept read-only: reports the unexpired incumbent as duplicate");
    BOOST_CHECK_MESSAGE(mp.Size() == 1 && mp.Exists(id1), "test_accept left the pool unchanged");
    BOOST_CHECK_MESSAGE(mp.Accept(m.t1) == AcceptResult::ACCEPTED,
                        "resubmit of the expired incumbent is re-admitted (expiry precedes the dup check)");
    BOOST_CHECK_MESSAGE(mp.Size() == 1 && mp.Exists(id1), "re-admitted (fresh timestamp), still one entry");
  }

  {
    Mempool mp(1 << 20, Oracle(eng), kExpiry);
    SetMockTime(std::chrono::seconds{2000});
    BOOST_REQUIRE_MESSAGE(mp.Accept(m.t1) == AcceptResult::ACCEPTED, "t1 accepted at t=2000");
    SetMockTime(std::chrono::seconds{2011});
    BOOST_CHECK_MESSAGE(mp.Accept(m.t1b, true) == AcceptResult::REJECT_CONFLICT,
                        "test_accept read-only: reports the conflict against the unexpired incumbent");
    BOOST_CHECK_MESSAGE(mp.Accept(m.t1b) == AcceptResult::ACCEPTED,
                        "conflicting tx proceeds once the incumbent expired (expiry precedes the conflict check)");
    BOOST_CHECK_MESSAGE(mp.Exists(id1b) && !mp.Exists(id1), "t1b took the coin; the expired t1 is gone");
  }

  SetMockTime(std::chrono::seconds{0});
}

BOOST_AUTO_TEST_CASE(a_conflict_reject_does_not_scan_the_whole_pool) {
  CoinState eng;
  LOCK(::cs_main);
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs) &&
                            (int)sigs.size() == FIXTURE_NSIGS,
                        "fixture");
  InsertOpening(eng, COIN1_AMOUNT, owner, Coin1Salt());
  InsertOpening(eng, COIN2_AMOUNT, owner, Coin2Salt());
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  m.t1b.inputs[0].sig = sigs[1];
  m.tA.inputs[0].sig = sigs[3];
  Word idA{}, id1{}, id1b{};
  Txid(m.tA, 3u, 0, idA);
  Txid(m.t1, 3u, 0, id1);
  Txid(m.t1b, 3u, 0, id1b);
  const std::chrono::seconds kExpiry{10};

  Mempool mp(1 << 20, Oracle(eng), kExpiry);
  SetMockTime(std::chrono::seconds{1000});
  BOOST_REQUIRE_MESSAGE(mp.Accept(m.tA) == AcceptResult::ACCEPTED, "unrelated tA admitted at t=1000");
  SetMockTime(std::chrono::seconds{1005});
  BOOST_REQUIRE_MESSAGE(mp.Accept(m.t1) == AcceptResult::ACCEPTED, "live incumbent t1 admitted at t=1005");
  SetMockTime(std::chrono::seconds{1012});
  BOOST_REQUIRE_MESSAGE(mp.Size() == 2 && mp.Exists(idA) && mp.Exists(id1), "pool holds both before the conflict");

  BOOST_CHECK_MESSAGE(mp.Accept(m.t1b) == AcceptResult::REJECT_CONFLICT,
                      "conflict on a LIVE incumbent -> REJECT_CONFLICT");
  BOOST_CHECK_MESSAGE(
      mp.Exists(idA),
      "the stale UNRELATED entry survived the conflict reject — no full-pool scan ran on the cheap path");
  BOOST_CHECK_MESSAGE(mp.Exists(id1) && !mp.Exists(id1b) && mp.Size() == 2,
                      "t1 kept, t1b not admitted, pool unchanged apart from that");

  SetMockTime(std::chrono::seconds{0});
}

BOOST_AUTO_TEST_CASE(first_seen_wins_no_rbf) {
  CoinState eng;
  LOCK(::cs_main);
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs) &&
                            (int)sigs.size() == FIXTURE_NSIGS,
                        "fixture");
  InsertOpening(eng, COIN1_AMOUNT, owner, Coin1Salt());
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  m.t1b.inputs[0].sig = sigs[1];

  Mempool mp(1 << 20, Oracle(eng));
  Word id1{};
  Txid(m.t1, 3u, 0, id1);
  BOOST_CHECK_MESSAGE(mp.Accept(m.t1) == AcceptResult::ACCEPTED, "first-seen t1 accepted");
  BOOST_CHECK_MESSAGE(mp.Accept(m.t1b) == AcceptResult::REJECT_CONFLICT,
                      "higher-fee conflict rejected with RBF off (first-seen wins)");
  BOOST_CHECK_MESSAGE(mp.Size() == 1 && mp.Exists(id1), "incumbent t1 kept");
  uint64_t fee = 0;
  bool repl = true;
  BOOST_CHECK_MESSAGE(mp.EntryInfo(id1, fee, repl) && !repl, "pooled entry reports bip125-replaceable=false");
}

// spec: def:txexpiry
BOOST_AUTO_TEST_CASE(admission_rejects_and_evicts_expired) {
  CoinState eng;
  LOCK(::cs_main);
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs) && (int)sigs.size() == FIXTURE_NSIGS);
  InsertOpening(eng, COIN1_AMOUNT, owner, Coin1Salt());
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];

  int64_t tip = 0;
  Mempool mp(1 << 20, Oracle(eng), Mempool::DEFAULT_EXPIRY, [&tip]() { return tip; });

  BOOST_CHECK_MESSAGE(mp.Accept(m.t1) == AcceptResult::ACCEPTED, "unexpired spend pooled");
  BOOST_CHECK_EQUAL(mp.Size(), 1u);

  tip = 2'000'000;
  BOOST_CHECK_EQUAL(mp.EvictExpired(), 1);
  BOOST_CHECK_EQUAL(mp.Size(), 0u);

  BOOST_CHECK_MESSAGE(mp.Accept(m.t1) == AcceptResult::REJECT_EXPIRED, "expiry ≤ tip -> REJECT_EXPIRED");
}

BOOST_AUTO_TEST_CASE(prefix_index_resolves_wire_handles) {
  CoinState eng;
  LOCK(::cs_main);
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs),
                        "load node/test/fixtures/mempool_keys.bin (run gen_mempool_fixture)");
  InsertOpening(eng, COIN1_AMOUNT, owner, Coin1Salt());
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];

  Mempool mp(1 << 20, Oracle(eng));
  BOOST_REQUIRE_MESSAGE(mp.Accept(m.t1) == AcceptResult::ACCEPTED, "t1 pooled");
  Word id1{};
  Txid(m.t1, 3u, 0, id1);

  Word got{};
  BOOST_CHECK_MESSAGE(mp.FindByPrefix32(id1.data(), got), "pooled wire handle resolves");
  BOOST_CHECK_MESSAGE(got == id1, "resolves to the full 48-B txid, not a truncation");

  Word bogus = id1;
  bogus[0] ^= 0xFF;
  BOOST_CHECK_MESSAGE(!mp.FindByPrefix32(bogus.data(), got), "unknown wire handle -> miss");

  mp.RemoveForBlock({m.t1});
  BOOST_REQUIRE_MESSAGE(!mp.Exists(id1), "t1 removed from the pool");
  BOOST_CHECK_MESSAGE(!mp.FindByPrefix32(id1.data(), got), "index entry dropped with the tx (no stale hit)");
}

BOOST_AUTO_TEST_CASE(never_includable_change_rejected_at_admission) {
  CoinState eng;
  LOCK(::cs_main);
  const uint64_t FL = static_cast<uint64_t>(specie::consensus::FLOOR_UNITS);
  const std::vector<uint8_t> SIG(6404, 0x07);
  Mempool mp(1 << 20, Oracle(eng));

  {
    SpecieTransaction t;
    t.fee_max = 1'000;
    t.expiry_height = 4'000'000'000;
    t.inputs.push_back({FL * 2, Wd(0x50), Wd(0x51), SIG});
    t.outputs.push_back({FL, Wd(0xF0), Wd(0xF1)});
    t.outputs.push_back({FL, Wd(0xF2), Wd(0xF3)});
    BOOST_CHECK_MESSAGE(
        mp.Accept(t) == AcceptResult::REJECT_CHANGE_FLOOR,
        "change can never clear FLOOR at any legal baseFee -> rejected at admission (as REJECT_CHANGE_FLOOR, "
        "the VIEW-DEPENDENT sibling of REJECT_FLOOR: its verdict moves with sec_fee(height), so it must not "
        "punish the relaying peer), not left to squat at the top of every template until its TTL expires");
  }

  {
    SpecieTransaction t;
    t.fee_max = 1'000;
    t.expiry_height = 4'000'000'000;
    t.inputs.push_back({FL * 10, Wd(0x52), Wd(0x53), SIG});
    t.outputs.push_back({FL, Wd(0xF4), Wd(0xF5)});
    t.outputs.push_back({FL, Wd(0xF6), Wd(0xF7)});
    BOOST_CHECK_MESSAGE(mp.Accept(t) == AcceptResult::REJECT_MEMBERSHIP,
                        "adequate coin -> change clears FLOOR -> past the floor gate");
  }
}

BOOST_AUTO_TEST_CASE(v2_alock_below_floor_rejected_at_admission) {
  CoinState eng;
  LOCK(::cs_main);
  const uint64_t FL = static_cast<uint64_t>(specie::consensus::FLOOR_UNITS);
  const std::vector<uint8_t> SIG(6404, 0x07);
  Mempool mp(1 << 20, Oracle(eng));

  auto v2 = [&](uint64_t a_lock) {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.fee_max = 1'000;
    t.expiry_height = 4'000'000'000;
    t.chain_id = Wd(0x33);
    t.mint_selector = 5;
    t.dest = Wd(0x55);
    t.nonce = Wd(0x56);
    t.a_lock = a_lock;
    t.inputs.push_back({FL * 10, Wd(0x60), Wd(0x61), SIG});
    t.outputs.push_back({FL, Wd(0x62), Wd(0x63)});
    return t;
  };

  BOOST_CHECK_MESSAGE(
      mp.Accept(v2(1)) == AcceptResult::REJECT_FLOOR,
      "a_lock=1 is below FLOOR and can never connect (BridgeLockAmountOutOfRange) — it must not be pooled, "
      "or it poisons every template that ranks it in");
  BOOST_CHECK_MESSAGE(mp.Accept(v2(FL - 1)) == AcceptResult::REJECT_FLOOR, "a_lock just under FLOOR -> reject");

  const uint64_t MIN_LOCK = static_cast<uint64_t>(specie::consensus::MIN_LOCK_AMOUNT_UNITS);
  BOOST_CHECK_MESSAGE(mp.Accept(v2(MIN_LOCK - 1)) == AcceptResult::REJECT_FLOOR,
                      "a_lock just under MIN_LOCK_AMOUNT_UNITS -> reject");
  BOOST_CHECK_MESSAGE(mp.Accept(v2(MIN_LOCK)) == AcceptResult::REJECT_MEMBERSHIP,
                      "a_lock == MIN_LOCK_AMOUNT_UNITS is the minimum legal lock -> past the a_lock gate");
}

BOOST_AUTO_TEST_CASE(reject_penalty_category_never_punishes_a_view_dependent_verdict) {
  using specie::mempool::RejectPeerPenaltyCategory;
  using A = AcceptResult;

  BOOST_CHECK_MESSAGE(
      RejectPeerPenaltyCategory(A::REJECT_CHANGE_FLOOR) == 2,
      "REJECT_CHANGE_FLOOR must be category 2 (no penalty): its verdict moves with sec_fee(tip height), so "
      "a boundary-straddling spray would otherwise sever honest links at every halving epoch");
  BOOST_CHECK_MESSAGE(RejectPeerPenaltyCategory(A::REJECT_EXPIRED) == 2,
                      "REJECT_EXPIRED is view-dependent (expiry_height vs tip) — category 2, the precedent");

  BOOST_CHECK_MESSAGE(RejectPeerPenaltyCategory(A::REJECT_FLOOR) == 1,
                      "REJECT_FLOOR (a static field below a constant) is identical everywhere -> stays category 1");
  BOOST_CHECK_MESSAGE(RejectPeerPenaltyCategory(A::REJECT_STRUCTURE) == 1, "structure fault -> punish");
  BOOST_CHECK_MESSAGE(RejectPeerPenaltyCategory(A::REJECT_CONSERVATION) == 1, "conservation fault -> punish");
  BOOST_CHECK_MESSAGE(RejectPeerPenaltyCategory(A::REJECT_SIGNATURE) == 1, "bad signature -> punish");

  for (A r : {A::REJECT_FEE,
              A::REJECT_MEMBERSHIP,
              A::REJECT_CONFLICT,
              A::REJECT_DUPLICATE,
              A::REJECT_FULL,
              A::COINSTATE_UNAVAILABLE})
    BOOST_CHECK_MESSAGE(RejectPeerPenaltyCategory(r) == 2, "policy / our-view reject -> no penalty");

  BOOST_CHECK_MESSAGE(RejectPeerPenaltyCategory(A::ACCEPTED) == 0, "accepted -> relay, category 0");
}

BOOST_AUTO_TEST_CASE(cn10_never_includable_bridge_change_is_pre_rejected) {
  CoinState eng;
  LOCK(::cs_main);
  Mempool mp(1 << 20, Oracle(eng));
  const uint64_t FL = static_cast<uint64_t>(specie::consensus::FLOOR_UNITS);

  const uint64_t MIN_LOCK = static_cast<uint64_t>(specie::consensus::MIN_LOCK_AMOUNT_UNITS);
  auto v2 = [&](int n_out, uint64_t sin) {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.fee_max = 1'000'000;
    t.expiry_height = 4'000'000'000;
    t.chain_id = Wd(0x33);
    t.mint_selector = 5;
    t.dest = Wd(0x55);
    t.nonce = Wd(0x56);
    t.a_lock = MIN_LOCK;
    t.inputs.push_back({sin, Wd(0x60), Wd(0x61), std::vector<uint8_t>(6404, 0x07)});
    for (int i = 0; i < n_out; ++i)
      t.outputs.push_back({0, Wd(0x62), Wd(0x63)});
    return t;
  };

  BOOST_CHECK_MESSAGE(mp.Accept(v2(1, MIN_LOCK)) == AcceptResult::REJECT_CHANGE_FLOOR,
                      "v2 n_out==1 with Σin==a_lock (negative change) -> REJECT_CHANGE_FLOOR ");
  BOOST_CHECK_MESSAGE(mp.Accept(v2(0, MIN_LOCK)) == AcceptResult::REJECT_STRUCTURE,
                      "v2 n_out==0 is invalid under lock change-output (exactly one output) -> REJECT_STRUCTURE");

  const uint64_t realized_v2 = specie_realized_fee(static_cast<uint64_t>(specie::consensus::F_FEE_UNITS),
                                                   specie::consensus::TX_VERSION_BRIDGE_LOCK,
                                                   1,
                                                   1);
  const uint64_t sec_sub = specie_sec_fee(0, MIN_LOCK + realized_v2 + 1000);
  BOOST_CHECK_MESSAGE(mp.Accept(v2(1, MIN_LOCK + realized_v2 + sec_sub + 1000)) == AcceptResult::REJECT_CHANGE_FLOOR,
                      "v2 n_out==1 with a POSITIVE sub-FLOOR change is rejected REJECT_CHANGE_FLOOR");
  const uint64_t sin_ok = MIN_LOCK + FL + realized_v2 + 500;
  BOOST_CHECK_MESSAGE(mp.Accept(v2(1, sin_ok)) == AcceptResult::REJECT_MEMBERSHIP,
                      "v2 n_out==1 with change >= FLOOR clears the mirror and reaches membership");
}

BOOST_AUTO_TEST_CASE(reject_peer_penalty_category_pins_the_punish_polarity) {
  using AR = specie::mempool::AcceptResult;
  using specie::mempool::RejectPeerPenaltyCategory;

  BOOST_CHECK_EQUAL(RejectPeerPenaltyCategory(AR::ACCEPTED), 0);

  for (AR r : {AR::REJECT_STRUCTURE, AR::REJECT_CONSERVATION, AR::REJECT_FLOOR, AR::REJECT_SIGNATURE})
    BOOST_CHECK_MESSAGE(RejectPeerPenaltyCategory(r) == 1, "consensus-fault must punish (category 1)");

  for (AR r : {AR::REJECT_FEE,
               AR::REJECT_MEMBERSHIP,
               AR::REJECT_CONFLICT,
               AR::REJECT_DUPLICATE,
               AR::REJECT_FULL,
               AR::COINSTATE_UNAVAILABLE,
               AR::REJECT_CHANGE_FLOOR,
               AR::REJECT_EXPIRED})
    BOOST_CHECK_MESSAGE(RejectPeerPenaltyCategory(r) == 2, "view-dependent/policy must NOT punish (category 2)");

  BOOST_CHECK_EQUAL(RejectPeerPenaltyCategory(AR::REJECT_CHANGE_FLOOR), 2);
  BOOST_CHECK_EQUAL(RejectPeerPenaltyCategory(AR::REJECT_EXPIRED), 2);
  BOOST_CHECK_EQUAL(RejectPeerPenaltyCategory(AR::REJECT_FLOOR), 1);
}

BOOST_AUTO_TEST_CASE(mempool_signature_binds_to_its_network_id) {
  CoinState eng;
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs) &&
                            (int)sigs.size() == FIXTURE_NSIGS,
                        "load node/test/fixtures/mempool_keys.bin");
  InsertOpening(eng, COIN1_AMOUNT, owner, Coin1Salt());
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];

  LOCK(::cs_main);
  {
    Mempool mp3(1 << 20, Oracle(eng), Mempool::DEFAULT_EXPIRY, nullptr, nullptr, 3u);
    BOOST_CHECK_MESSAGE(mp3.Accept(m.t1) == AcceptResult::ACCEPTED,
                        "a network-3-signed tx is accepted by a network-3 mempool (baseline)");
  }
  {
    Mempool mp1(1 << 20, Oracle(eng), Mempool::DEFAULT_EXPIRY, nullptr, nullptr, 1u);
    BOOST_CHECK_MESSAGE(
        mp1.Accept(m.t1) == AcceptResult::REJECT_SIGNATURE,
        "a mainnet (network-1) mempool REJECTS the network-3 signature (the pool binds its own network)");
  }
}

BOOST_AUTO_TEST_CASE(verified_signature_cache_skips_a_repeat_but_never_a_swapped_signature) {
  CoinState eng;
  LOCK(::cs_main);

  int verify_calls = 0;
  std::vector<uint8_t> good_sig;
  auto selective = [&verify_calls, &good_sig](const SpecieTransaction& x) {
    ++verify_calls;
    return !x.inputs.empty() && x.inputs[0].sig == good_sig;
  };
  Mempool mp(1 << 20, Oracle(eng), Mempool::DEFAULT_EXPIRY, nullptr, selective);

  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs),
                        "load node/test/fixtures/mempool_keys.bin (run gen_mempool_fixture)");
  InsertOpening(eng, COIN1_AMOUNT, owner, Coin1Salt());
  InsertOpening(eng, COIN2_AMOUNT, owner, Coin2Salt());
  MechanicsTxs m = BuildMechanicsTxs(owner);
  SpecieTransaction t = m.t1;
  t.inputs[0].sig = sigs[0];
  good_sig = sigs[0];

  BOOST_REQUIRE_MESSAGE(mp.Accept(t) == AcceptResult::ACCEPTED, "fixture: the tx must be acceptable");
  BOOST_CHECK_MESSAGE(verify_calls == 1, "the first accept must run the verifier");

  mp.RemoveForBlock({t});
  BOOST_REQUIRE_MESSAGE(mp.Size() == 0, "fixture: the pool must be empty after RemoveForBlock");

  BOOST_CHECK_MESSAGE(mp.Accept(t) == AcceptResult::ACCEPTED, "the re-add must still be accepted");
  BOOST_CHECK_MESSAGE(verify_calls == 1,
                      "re-adding identical bytes must HIT the cache -- the verifier cannot return a new answer for the "
                      "same txid and the same signatures");

  mp.RemoveForBlock({t});

  const int before = verify_calls;
  SpecieTransaction swapped = t;
  swapped.inputs[0].sig = sigs[1];
  BOOST_CHECK_MESSAGE(mp.Accept(swapped) == AcceptResult::REJECT_SIGNATURE,
                      "a swapped signature must be REJECTED. Its txid is identical to the cached one, so a txid-keyed "
                      "cache would hit and admit it unverified -- that is the consensus hole this key exists to close");
  BOOST_CHECK_MESSAGE(verify_calls == before + 1,
                      "the swapped signature must MISS the cache and reach the verifier; a hit here means the key does "
                      "not cover the signature bytes");
}

BOOST_AUTO_TEST_CASE(metadata_enumeration_agrees_with_the_template_selection) {
  CoinState eng;
  LOCK(::cs_main);

  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs),
                        "load node/test/fixtures/mempool_keys.bin (run gen_mempool_fixture)");
  InsertOpening(eng, COIN1_AMOUNT, owner, Coin1Salt());
  InsertOpening(eng, COIN2_AMOUNT, owner, Coin2Salt());

  Mempool mp(1 << 20, Oracle(eng));
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  m.tA.inputs[0].sig = sigs[3];
  BOOST_REQUIRE(mp.Accept(m.t1) == AcceptResult::ACCEPTED);
  BOOST_REQUIRE(mp.Accept(m.tA) == AcceptResult::ACCEPTED);
  BOOST_REQUIRE_MESSAGE(mp.Size() >= 2, "need at least two entries, or ORDER is not observable");

  const auto full = mp.CollectForTemplate(SIZE_MAX);
  BOOST_REQUIRE_MESSAGE(full.size() == mp.Size(), "SIZE_MAX must select the whole pool");
  size_t smallest = SIZE_MAX;
  for (const auto& e : full)
    smallest = std::min(smallest, e.bytes);
  const size_t budgets[] = {SIZE_MAX, full[0].bytes, smallest, 0};

  for (size_t b : budgets) {
    const auto entries = mp.CollectForTemplate(b);
    const auto meta = mp.CollectMetaRanked(b);
    BOOST_CHECK_MESSAGE(meta.size() == entries.size(),
                        "budget " << b << ": the two selections must admit the same COUNT");
    const size_t n = std::min(meta.size(), entries.size());
    for (size_t i = 0; i < n; ++i) {
      BOOST_CHECK_MESSAGE(meta[i].txid == entries[i].txid,
                          "budget " << b << ", position " << i
                                    << ": the ranked ORDER must match, because the "
                                       "verbose JSON object preserves insertion order and clients can see it");
      BOOST_CHECK_EQUAL(meta[i].fee, entries[i].fee);
      BOOST_CHECK_EQUAL(meta[i].bytes, entries[i].bytes);
    }
  }

  BOOST_CHECK_MESSAGE(mp.CollectMetaRanked(smallest).size() < full.size(),
                      "the tight budget must exclude at least one entry, or the knapsack path was never exercised");
  BOOST_CHECK_MESSAGE(mp.CollectMetaRanked(0).empty(), "a zero budget must select nothing");
}

BOOST_AUTO_TEST_CASE(equal_commitment_twins_admit_place_and_connect) {
  CoinState eng;
  LOCK(::cs_main);
  const uint64_t amt = 50'000'000;
  const Word owner = Wd(0xA0);
  const Word salt = Wd(0xA1);
  Word cin{};
  BOOST_REQUIRE(Commitment(amt, owner, salt, cin));
  InsertCoin(eng, cin);
  InsertCoin(eng, cin);
  std::vector<uint64_t> live;
  BOOST_REQUIRE(eng.LiveSlots(cin.data(), live));
  BOOST_REQUIRE_EQUAL(live.size(), 2u);
  BOOST_CHECK_NE(live[0], live[1]);

  Mempool mp(1 << 20, Oracle(eng), Mempool::DEFAULT_EXPIRY, nullptr, AlwaysVerify);

  const std::vector<uint8_t> SIG(6404, 0x07);
  SpecieTransaction over;
  over.fee_max = 10'000'000;
  over.expiry_height = 1'000'000;
  over.inputs.push_back({amt, owner, salt, SIG});
  over.inputs.push_back({amt, owner, salt, SIG});
  over.inputs.push_back({amt, owner, salt, SIG});
  over.outputs.push_back({amt * 3 - 1'000, Wd(0xC2), Wd(0xC3)});
  BOOST_CHECK_MESSAGE(mp.Accept(over) == AcceptResult::REJECT_MEMBERSHIP,
                      "three equal inputs against two live instances are rejected");

  SpecieTransaction t;
  t.fee_max = 10'000'000;
  t.expiry_height = 1'000'000;
  t.inputs.push_back({amt, owner, salt, SIG});
  t.inputs.push_back({amt, owner, salt, SIG});
  t.outputs.push_back({amt * 2 - 1'000, Wd(0xC0), Wd(0xC1)});
  BOOST_CHECK_MESSAGE(mp.Accept(t) == AcceptResult::ACCEPTED, "two live twins spent together are admitted");

  specie::tx::BlockBody bb;
  bb.txs.push_back(t);
  BOOST_REQUIRE(specie::chainstate::AssignPlacement(bb, eng, 0, 1));
  BOOST_REQUIRE_EQUAL(bb.txs[0].inputs.size(), 2u);
  BOOST_CHECK_NE(bb.txs[0].inputs[0].index, bb.txs[0].inputs[1].index);
  BOOST_CHECK((bb.txs[0].inputs[0].index == live[0] && bb.txs[0].inputs[1].index == live[1]) ||
              (bb.txs[0].inputs[0].index == live[1] && bb.txs[0].inputs[1].index == live[0]));

  specie::ledger::PlacedBlock pb;
  pb.txs.push_back({});
  pb.txs[0].inputs.push_back({cin, bb.txs[0].inputs[0].index});
  pb.txs[0].inputs.push_back({cin, bb.txs[0].inputs[1].index});
  Word cout{};
  BOOST_REQUIRE(Commitment(bb.txs[0].outputs[0].amount, bb.txs[0].outputs[0].owner, bb.txs[0].outputs[0].salt, cout));
  pb.txs[0].outputs.push_back({cout, bb.txs[0].outputs[0].index});
  specie::ledger::Word root{};
  std::vector<uint8_t> rec;
  BOOST_CHECK_MESSAGE(eng.ApplyPlaced(pb, root, rec) == specie::ledger::CoinStateStatus::OK,
                      "the placed twin spend connects");
  std::vector<uint64_t> left;
  BOOST_CHECK(!eng.LiveSlots(cin.data(), left));
  BOOST_CHECK_EQUAL(mp.EvictNonLive(), 1);
}

BOOST_AUTO_TEST_CASE(mempool_revalidates_and_filters_templates_across_fork_activation_and_reorg) {
  CoinState eng;
  LOCK(::cs_main);

  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs),
                        "load node/test/fixtures/mempool_keys.bin");
  InsertOpening(eng, COIN1_AMOUNT, owner, Coin1Salt());
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];  // Signed under (NET_REGTEST, fork_id = 0).

  // 1. Forward activation: 0 -> 7 at height 1000 (FORK_SCHEDULE_TEST_ACTIVATION).
  int64_t tip = 998;  // next_h = 999 -> fork_id = 0
  auto test_fork = [](uint64_t h) {
    const size_t n = sizeof(specie_core::FORK_SCHEDULE_TEST_ACTIVATION) / sizeof(specie_core::ForkEntry);
    return specie_core::fork_id_at_in(specie_core::FORK_SCHEDULE_TEST_ACTIVATION, n, h);
  };
  Mempool mp(1 << 20, Oracle(eng), Mempool::DEFAULT_EXPIRY, [&tip]() { return tip; }, nullptr, 3u, test_fork);

  BOOST_REQUIRE(mp.Accept(m.t1) == AcceptResult::ACCEPTED);
  BOOST_REQUIRE_EQUAL(mp.Size(), 1u);
  BOOST_REQUIRE_EQUAL(mp.CollectForTemplate(SIZE_MAX).size(), 1u);

  // Tip advances to 999 -> next block is height 1000 -> fork_id = 7.
  tip = 999;
  BOOST_CHECK_MESSAGE(mp.CollectForTemplate(SIZE_MAX).empty(),
                      "CollectForTemplate must never offer a tx admitted under a superseded fork_id");
  mp.RemoveForBlock({});
  BOOST_CHECK_MESSAGE(mp.Size() == 0u, "RemoveForBlock must evict entries whose signatures fail under the new fork_id");

  // 2. Reorg across activation: admit under fork_id = 0 at height 1000 (inverted test schedule),
  // then reorg back to height 999 where fork_id = 7 applies.
  int64_t tip2 = 999;  // next_h = 1000 -> fork_id = 0 under inverted schedule
  auto inv_fork = [](uint64_t h) -> uint32_t { return h >= 1000 ? 0u : 7u; };
  Mempool mp2(1 << 20, Oracle(eng), Mempool::DEFAULT_EXPIRY, [&tip2]() { return tip2; }, nullptr, 3u, inv_fork);
  BOOST_REQUIRE(mp2.Accept(m.t1) == AcceptResult::ACCEPTED);
  BOOST_REQUIRE_EQUAL(mp2.Size(), 1u);

  tip2 = 998;  // next_h = 999 -> fork_id = 7
  BOOST_CHECK_MESSAGE(mp2.CollectForTemplate(SIZE_MAX).empty(),
                      "template must drop entries after a reorg crosses back to an earlier fork_id");
  BOOST_CHECK_EQUAL(mp2.RevalidateForForkChange(), 1);
  BOOST_CHECK_EQUAL(mp2.Size(), 0u);
}

BOOST_AUTO_TEST_SUITE_END()
