// Differential check of the C++ ledger rules against the Rust reference state machine.
// Pins the reject reason of each negative case and the fee-model economics: the realized per-vbyte
// fee is burned, the security fee and release_fee(height, gross) go to the coinbase, fee_max caps a
// transaction, and FLOOR-sized consolidations are exempt. It also covers base-fee updates, emission,
// slot placement, the contiguous bridge-tx suffix, and a same-block register that a later lock may
// target. Numeric constants are read from the conformance export instead of being duplicated, and
// the block-reject ordinals are pinned by an exhaustive switch that fails to compile when an
// enumerator is added without being listed. Exits 0 when every check passes.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include "ledger.hpp"
#include "exec_root.hpp"

// GCC 12+ reports the brace-initialised vectors passed to validate_block as dangling at -O2. They
// are bound to const references and live until the end of each call, so the warning is spurious.
#if defined(__GNUC__) && !defined(__clang__) && __GNUC__ >= 12
#pragma GCC diagnostic ignored "-Wdangling-pointer"
#endif
using namespace specie_core;
static std::string slurp(const char* path) {
  std::ifstream f(path);
  if (!f) {
    std::fprintf(stderr, "FAIL: cannot open %s\n", path);
    std::exit(1);
  }
  std::stringstream ss;
  ss << f.rdbuf();
  return ss.str();
}
static uint64_t conf_u64(const std::string& js, const std::string& key) {
  size_t pos = js.find("\"" + key + "\"");
  if (pos == std::string::npos) {
    std::fprintf(stderr, "FAIL: %s missing from consensus_constants.json\n", key.c_str());
    std::exit(1);
  }
  return std::strtoull(js.c_str() + js.find(':', pos) + 1, nullptr, 10);
}
static W12 w(uint32_t t) {
  W12 x;
  for (int i = 0; i < 12; i++)
    x[i] = (uint32_t)(((uint64_t)t * 2654435761u + i) % KB::P);
  return x;
}
static Output out(uint64_t a, uint32_t t) {
  return Output{a, w(t), w(t + 1000), t};
}
#define SPECIE_BLOCK_REJECTS(X)                                                                                        \
  X(None)                                                                                                              \
  X(CoinbaseWrongEmission)                                                                                             \
  X(CoinbaseBelowFloor)                                                                                                \
  X(CoinbaseDuplicateCommitment)                                                                                       \
  X(InputReusedInBlock)                                                                                                \
  X(TxInvalid)                                                                                                         \
  X(CoinbaseBadSalt)                                                                                                   \
  X(BaseFeeWrong)                                                                                                      \
  X(ReleaseBeforeAggLag)                                                                                               \
  X(ReleaseAtRampHeight)                                                                                               \
  X(MaturedCountMismatch)                                                                                              \
  X(ExecRootMismatch)                                                                                                  \
  X(BodyMalformed)                                                                                                     \
  X(BridgeTxNotLast)

static const char* block_reject_name(specie_core::BlockReject r) {
  switch (r) {
#define SPECIE_BR_CASE(n)                                                                                              \
  case specie_core::BlockReject::n:                                                                                    \
    return #n;
    SPECIE_BLOCK_REJECTS(SPECIE_BR_CASE)
#undef SPECIE_BR_CASE
  }
  return "<BlockReject out of range>";
}

int main() {
  Params p{F_FEE, FLOOR};
  FeeCtx fx{BASE_FEE_GENESIS, 1};
  uint64_t height = fx.height;
  uint64_t e = emission(height);
  const uint64_t R11 = realized_fee(fx.base_fee, vsize(1, 1, 1));
  const uint64_t R12 = realized_fee(fx.base_fee, vsize(1, 1, 2));
  const uint64_t S1 = sec_fee(height, 50000);
  const uint64_t S2 = sec_fee(height, 2 * 50000);
  auto cbf = [&](uint64_t sec) {
    Output o{e + sec, w(999), {}};
    coinbase_salt_12(height, 0, o.salt.data());
    return o;
  };
  auto cbfor = [&](const std::vector<Tx>& txs) {
    uint64_t sec = 0;
    for (auto& t : txs) {
      uint64_t sin = 0;
      for (auto& i : t.inputs)
        sin += i.amount;
      sec += sec_fee(height, sin);
    }
    return cbf(sec);
  };
  Output coin = out(50000, 1);
  StateTree st(32);
  st.insert(coin.commit());
  int pass = 0, fail = 0;
  auto chk = [&](const char* n, bool ok) {
    if (ok) {
      pass++;
      printf("  OK   %s\n", n);
    } else {
      fail++;
      printf("  FAIL %s\n", n);
    }
  };
  Reject sub;

  chk("VSIZE_REF = 7527 (width-24 reference tx, 7192-B XMSS wire sig)", VSIZE_REF == 7527ull);
  chk("VSIZE_REF is DERIVED from WIRE_SIG_LEN (not an independent constant)",
      VSIZE_REF == WIRE_FIXED + (8 + 48 + 48 + 4 + WIRE_SIG_LEN) + 2 * WIRE_PER_OUTPUT);
  chk("R11 = 1", R11 == 1ull);
  chk("R12 = 2", R12 == 2ull);
  chk("base_fee_next at target unchanged", base_fee_next(1000, TARGET_PAYLOAD, 0) == 1000ull);
  chk("base_fee_next full = +1/8", base_fee_next(8000000, MAX_PAYLOAD, 0) == 9000000ull);
  chk("base_fee_next empty = -1/8", base_fee_next(8000000, 0, 0) == 7000000ull);
  chk("base_fee_next floors at F_FEE", base_fee_next(F_FEE, 0, 0) == F_FEE);
  chk("base_fee_next caps at BASE_FEE_MAX (full at cap holds)",
      base_fee_next(BASE_FEE_MAX, MAX_PAYLOAD, 0) == BASE_FEE_MAX);
  chk("base_fee_next crossing the cap saturates", base_fee_next(BASE_FEE_MAX - 10, 0, TOP_SIG_CLASS) == BASE_FEE_MAX);
  chk("base_fee_next out-of-domain parent clamps down", base_fee_next(UINT64_MAX, MAX_PAYLOAD, 0) == BASE_FEE_MAX);
  chk("base_fee_next decrease from the cap recovers",
      base_fee_next(BASE_FEE_MAX, 0, 0) == BASE_FEE_MAX - BASE_FEE_MAX / 8);
  chk("base_fee_next load-full raises despite tiny bytes", base_fee_next(8000000, 1000, TOP_SIG_CLASS) == 9000000ull);
  chk("base_fee_next load half-full unchanged", base_fee_next(8000000, 1000, TARGET_LOAD) == 8000000ull);
  chk("sec_fee epoch 0 = 4 bps (live from genesis)", sec_fee(0, 1000000) == 400ull);
  chk("sec_fee epoch 0 rounds 2499 gross to nothing", sec_fee(0, 2499) == 0ull);
  chk("sec_fee epoch 0 pays its first unit at 2500 gross", sec_fee(0, 2500) == 1ull);
  chk("sec_fee epoch 6 last height is still 4 bps", sec_fee(7 * HALVING_INTERVAL - 1, 1000000) == 400ull);
  chk("sec_fee epoch 6 = 4 bps", sec_fee(6 * HALVING_INTERVAL, 1000000) == 400ull);
  chk("sec_fee terminal 20 bps", sec_fee(12 * HALVING_INTERVAL, 1000000) == 2000ull);

  chk("emission(0)=5e7", emission(0) == 50000000ull);
  chk("emission(209999)=5e7", emission(209999) == 50000000ull);
  chk("emission(210000)=2.5e7", emission(210000) == 25000000ull);
  chk("emission(420000)=1.25e7", emission(420000) == 12500000ull);
  chk("emission(5250000)=1", emission(5250000) == 1ull);
  chk("emission(5460000)=0", emission(5460000) == 0ull);
  {
    unsigned __int128 total = 0;
    for (uint64_t h2 = 0; emission(h2) > 0; h2 += HALVING_INTERVAL)
      total += (unsigned __int128)emission(h2) * HALVING_INTERVAL;
    total -= emission(0);
    chk("total emission (h>=1) = 20999947480000 units", total == (unsigned __int128)20999947480000ull);
  }

  Output mid = out(coin.amount - R11 - S1, 2);
  chk("chained spend -> ChainedSpendNotAllowed",
      validate_block({cbf(0)}, {Tx{{coin}, {mid}}, Tx{{mid}, {out(mid.amount - R11, 3)}}}, st, p, fx, &sub) ==
              BlockReject::TxInvalid &&
          sub == Reject::ChainedSpendNotAllowed);
  Output cbo = cbf(0);
  chk("coinbase spent -> UnknownInput (ring-bound, at no S slot)",
      validate_block({cbo}, {Tx{{cbo}, {out(cbo.amount - R11, 4)}}}, st, p, fx, &sub) == BlockReject::TxInvalid &&
          sub == Reject::UnknownInput);
  chk("two txs spend coin -> InputReusedInBlock",
      validate_block({cbf(0)},
                     {Tx{{coin}, {out(coin.amount - R11, 5)}}, Tx{{coin}, {out(coin.amount - R11, 6)}}},
                     st,
                     p,
                     fx) == BlockReject::InputReusedInBlock);
  {
    Output twin = coin;
    twin.index = 77;
    const uint64_t R21 = realized_fee(fx.base_fee, vsize(1, 2, 1));
    chk("equal-valued coins at two slots, one tx -> None (leaf identity)",
        validate_block({cbf(S2)}, {Tx{{coin, twin}, {out(2 * coin.amount - R21 - S2, 78)}}}, st, p, fx, &sub) ==
            BlockReject::None);
    chk("equal-valued coins at two slots, two txs -> None (leaf identity)",
        validate_block({cbf(2 * S1)},
                       {Tx{{coin}, {out(coin.amount - R11 - S1, 79)}}, Tx{{twin}, {out(coin.amount - R11 - S1, 80)}}},
                       st,
                       p,
                       fx,
                       &sub) == BlockReject::None);
    Output same = coin;
    std::set<uint32_t> cs0, cr0;
    chk("same slot twice in one tx -> InputReusedInBlock (block gate) / MalformedDuplicateInput (validate)",
        validate_block({cbf(0)}, {Tx{{coin, same}, {out(2 * coin.amount - R21, 81)}}}, st, p, fx, &sub) ==
                BlockReject::InputReusedInBlock &&
            validate(Tx{{coin, same}, {out(2 * coin.amount - R21, 81)}}, st, p, fx, cs0, cr0) ==
                Reject::MalformedDuplicateInput);
  }
  {
    LedgerState prev;
    prev.tree.insert_at(1, coin.commit());
    prev.map[coin.commit()].insert(1);
    Output o5 = out(coin.amount - R11, 5);
    Tx ok{{coin}, {o5}};
    chk("placement: input@1 holds coin, output@5 empty -> None",
        validate_placement(prev, {}, 0, {ok}, {}, &sub) == BlockReject::None);
    Tx wrong_in = ok;
    wrong_in.inputs[0].index = 2;
    chk("placement: input slot 2 does not hold the coin -> InputSlotMismatch",
        validate_placement(prev, {}, 0, {wrong_in}, {}, &sub) == BlockReject::TxInvalid &&
            sub == Reject::InputSlotMismatch);
    Tx oor = ok;
    oor.inputs[0].index = (uint32_t)LEDGER_CAPACITY;
    chk("placement: slot >= CAPACITY -> IndexOutOfRange",
        validate_placement(prev, {}, 0, {oor}, {}, &sub) == BlockReject::TxInvalid && sub == Reject::IndexOutOfRange);
    Tx reuse = ok;
    reuse.outputs[0].index = 1;
    chk("placement: output into the slot freed this block -> OutputSlotOccupied (deferred free)",
        validate_placement(prev, {}, 0, {reuse}, {}, &sub) == BlockReject::TxInvalid &&
            sub == Reject::OutputSlotOccupied);
    chk("placement: same input slot in two txs -> InputSlotConsumed",
        validate_placement(prev, {}, 0, {ok, Tx{{coin}, {out(coin.amount - R11, 6)}}}, {}, &sub) ==
                BlockReject::TxInvalid &&
            sub == Reject::InputSlotConsumed);
    Output o5b = out(coin.amount - R11, 9);
    o5b.index = 5;
    chk("placement: two writes to one slot -> OutputSlotOccupied",
        validate_placement(prev, {}, 0, {Tx{{coin}, {o5, o5b}}}, {}, &sub) == BlockReject::TxInvalid &&
            sub == Reject::OutputSlotOccupied);
    Tx chained{{Output{o5.amount, o5.owner, o5.salt, 5}}, {out(o5.amount - R11, 10)}};
    chk("placement: spending a slot written this block -> InputSlotMismatch (chained)",
        validate_placement(prev, {}, 0, {ok, chained}, {}, &sub) == BlockReject::TxInvalid &&
            sub == Reject::InputSlotMismatch);
    chk("placement: matured count != ring pop -> MaturedCountMismatch",
        validate_placement(prev, {}, 1, {ok}, {}, &sub) == BlockReject::MaturedCountMismatch);
    chk("placement: matured@7 then output@5 -> None",
        validate_placement(prev, {{w(500), 7}}, 1, {ok}, {}, &sub) == BlockReject::None);
    chk("placement: matured into the input's slot -> OutputSlotOccupied",
        validate_placement(prev, {{w(500), 1}}, 1, {ok}, {}, &sub) == BlockReject::TxInvalid &&
            sub == Reject::OutputSlotOccupied);
    chk("placement: release@8 -> None; release@5 (taken by the output) -> OutputSlotOccupied",
        validate_placement(prev, {}, 0, {ok}, {{w(600), 8}}, &sub) == BlockReject::None &&
            validate_placement(prev, {}, 0, {ok}, {{w(600), 5}}, &sub) == BlockReject::TxInvalid &&
            sub == Reject::OutputSlotOccupied);
  }
  chk("old-model coinbase (e + surplus) -> CoinbaseWrongEmission",
      validate_block({cbf(R11 + S1)}, {Tx{{coin}, {out(coin.amount - R11 - S1, 7)}}}, st, p, fx) ==
          BlockReject::CoinbaseWrongEmission);
  chk("amount > A_MAX -> AmountOverflow",
      validate_block({cbf(0)}, {Tx{{coin}, {out(A_MAX + 1, 9)}}}, st, p, fx, &sub) == BlockReject::TxInvalid &&
          sub == Reject::AmountOverflow);
  chk("non-derived coinbase salt -> CoinbaseBadSalt",
      validate_block({out(e, 999)}, {Tx{{coin}, {out(coin.amount - R11, 10)}}}, st, p, fx) ==
          BlockReject::CoinbaseBadSalt);
  chk("direct validate: input amount > A_MAX -> AmountOverflow",
      validate(Tx{{out(A_MAX + 1, 199)}, {out(1, 200)}}, st, p, fx, {}, {}) == Reject::AmountOverflow);
  auto many = [](size_t n) {
    std::vector<Output> v;
    for (size_t i = 0; i < n; i++)
      v.push_back(out(1, 21 + (uint32_t)i));
    return v;
  };
  chk("> MAX_INPUTS -> TooManyInputs",
      validate_block({cbf(0)}, {Tx{many(MAX_INPUTS + 1), {out(1, 200)}}}, st, p, fx, &sub) == BlockReject::TxInvalid &&
          sub == Reject::TooManyInputs);
  chk("> MAX_OUTPUTS -> TooManyOutputs",
      validate_block({cbf(0)}, {Tx{{coin}, many(MAX_OUTPUTS + 1)}}, st, p, fx, &sub) == BlockReject::TxInvalid &&
          sub == Reject::TooManyOutputs);

  chk("burned fee stays burned, cb = emission + sec -> None",
      validate_block({cbf(S1)}, {Tx{{coin}, {out(coin.amount - R11 - S1, 7)}}}, st, p, fx) == BlockReject::None);
  chk("1-in/2-out payment -> None",
      validate_block({cbf(S1)}, {Tx{{coin}, {out(FLOOR, 41), out(coin.amount - FLOOR - R12 - S1, 42)}}}, st, p, fx) ==
          BlockReject::None);
  {
    uint64_t h2 = 5000000;
    StateTree es(32);
    Output cb{emission(h2), w(999), {}};
    coinbase_salt_12(h2, 0, cb.salt.data());
    FeeCtx fx2{BASE_FEE_GENESIS, h2};
    chk("sub-FLOOR coinbase -> None (FLOOR-exempt)", validate_block({cb}, {}, es, p, fx2) == BlockReject::None);
  }
  {
    Output dust = out(1000, 31);
    StateTree s2(32);
    s2.insert(dust.commit());
    chk("n_out=1 sub-FLOOR -> None (consolidation exemption)",
        validate_block({cbf(0)}, {Tx{{dust}, {out(dust.amount - R11, 32)}}}, s2, p, fx) == BlockReject::None);
  }
  chk("coinbase over-claim by one unit -> CoinbaseWrongEmission",
      validate_block({cbf(S1 + 1)}, {Tx{{coin}, {out(coin.amount - R11 - S1, 7)}}}, st, p, fx) ==
          BlockReject::CoinbaseWrongEmission);
  chk("coinbase omits the owed security fee -> CoinbaseWrongEmission",
      validate_block({cbf(0)}, {Tx{{coin}, {out(coin.amount - R11 - S1, 7)}}}, st, p, fx) ==
          BlockReject::CoinbaseWrongEmission);
  chk("coinbase pays the security fee twice -> CoinbaseWrongEmission",
      validate_block({cbf(2 * S1)}, {Tx{{coin}, {out(coin.amount - R11 - S1, 7)}}}, st, p, fx) ==
          BlockReject::CoinbaseWrongEmission);
  chk("coinbase also claims the burned realized fee -> CoinbaseWrongEmission",
      validate_block({cbf(S1 + R11)}, {Tx{{coin}, {out(coin.amount - R11 - S1, 7)}}}, st, p, fx) ==
          BlockReject::CoinbaseWrongEmission);
  {
    const uint64_t rfee1 = release_fee(height, 100000);
    chk("release_fee(epoch0, 100000) == 80", rfee1 == 80);
    chk("release_fee floor applies on tiny gross -> F_FEE", release_fee(height, 100) == F_FEE);
    chk("release_fee terminal 40 bps on 21084 == 84 (net == FLOOR)",
        release_fee(11 * HALVING_INTERVAL, MIN_LOCK_AMOUNT) == 84 &&
            release_net(11 * HALVING_INTERVAL, MIN_LOCK_AMOUNT) &&
            !release_net(11 * HALVING_INTERVAL, MIN_LOCK_AMOUNT - 1));
    chk("one release, coinbase = emission + sec + rfee1 -> None",
        validate_block({cbf(S1 + rfee1)},
                       {Tx{{coin}, {out(coin.amount - R11 - S1, 7)}}},
                       st,
                       p,
                       fx,
                       nullptr,
                       nullptr,
                       rfee1) == BlockReject::None);
    chk("OMITTED release fee -> CoinbaseWrongEmission",
        validate_block({cbf(S1)}, {Tx{{coin}, {out(coin.amount - R11 - S1, 7)}}}, st, p, fx, nullptr, nullptr, rfee1) ==
            BlockReject::CoinbaseWrongEmission);
    chk("release fee paid TWICE -> CoinbaseWrongEmission",
        validate_block({cbf(S1 + 2 * rfee1)},
                       {Tx{{coin}, {out(coin.amount - R11 - S1, 7)}}},
                       st,
                       p,
                       fx,
                       nullptr,
                       nullptr,
                       rfee1) == BlockReject::CoinbaseWrongEmission);
    chk("fee claimed with NO release -> CoinbaseWrongEmission",
        validate_block({cbf(S1 + rfee1)},
                       {Tx{{coin}, {out(coin.amount - R11 - S1, 7)}}},
                       st,
                       p,
                       fx,
                       nullptr,
                       nullptr,
                       0) == BlockReject::CoinbaseWrongEmission);
    chk("three releases + a spend, both components -> None",
        validate_block({cbf(S1 + 3 * rfee1)},
                       {Tx{{coin}, {out(coin.amount - R11 - S1, 7)}}},
                       st,
                       p,
                       fx,
                       nullptr,
                       nullptr,
                       3 * rfee1) == BlockReject::None);
    chk("three releases paid as two -> CoinbaseWrongEmission",
        validate_block({cbf(S1 + 2 * rfee1)},
                       {Tx{{coin}, {out(coin.amount - R11 - S1, 7)}}},
                       st,
                       p,
                       fx,
                       nullptr,
                       nullptr,
                       3 * rfee1) == BlockReject::CoinbaseWrongEmission);
    chk("release-only block -> None",
        validate_block({cbf(rfee1)}, {}, st, p, fx, nullptr, nullptr, rfee1) == BlockReject::None);
    const uint64_t huge_rfee = A_MAX - emission(height) + 1;
    Output cb0{A_MAX, w(99), {}};
    coinbase_salt_12(height, 0, cb0.salt.data());
    Output cb1{1, w(99), {}};
    coinbase_salt_12(height, 1, cb1.salt.data());
    chk("coinbase total A_MAX+1 split across 2 outputs -> None",
        validate_block({cb0, cb1}, {}, st, p, fx, nullptr, nullptr, huge_rfee) == BlockReject::None);
  }

  {
    FeeCtx low{1, height};
    chk("b < F_FEE -> FeeBelowMinimum",
        validate_block({cbf(0)}, {Tx{{coin}, {out(coin.amount - R11, 7)}}}, st, p, low, &sub) ==
                BlockReject::TxInvalid &&
            sub == Reject::FeeBelowMinimum);
  }
  chk("inflation -> FeeBelowMinimum",
      validate_block({cbf(0)}, {Tx{{coin}, {out(coin.amount, 7)}}}, st, p, fx, &sub) == BlockReject::TxInvalid &&
          sub == Reject::FeeBelowMinimum);
  {
    Tx t{{coin}, {out(coin.amount - R11 - S1, 7)}};
    t.fee_max = 0;
    chk("realized > fee_max -> FeeCeilingExceeded",
        validate_block({cbf(S1)}, {t}, st, p, fx, &sub) == BlockReject::TxInvalid && sub == Reject::FeeCeilingExceeded);
  }
  {
    Tx t{{coin}, {out(coin.amount - R11 - S1, 7)}};
    t.fee_max = R11 + S1;
    chk("EXACT cap: realized + sec == fee_max -> None",
        validate_block({cbf(S1)}, {t}, st, p, fx, &sub) == BlockReject::None);
  }
  {
    Tx t{{coin}, {out(coin.amount - R11 - S1, 7)}};
    t.fee_max = R11 + S1 - 1;
    chk("ONE UNIT OVER: realized + sec == fee_max + 1 -> FeeCeilingExceeded",
        validate_block({cbf(S1)}, {t}, st, p, fx, &sub) == BlockReject::TxInvalid && sub == Reject::FeeCeilingExceeded);
  }
  {
    Tx t{{coin}, {out(coin.amount - R11 - S1, 7)}};
    t.fee_max = S1;
    chk("sec alone breaches a ceiling realized clears -> FeeCeilingExceeded",
        validate_block({cbf(S1)}, {t}, st, p, fx, &sub) == BlockReject::TxInvalid && sub == Reject::FeeCeilingExceeded);
  }
  {
    std::set<uint32_t> cs, cr;
    Tx t{{coin}, {out(coin.amount - R11 - S1, 7)}};
    t.expiry_height = 5;
    chk("height 10 > expiry 5 -> ExpiredTx",
        validate(t, st, p, FeeCtx{BASE_FEE_GENESIS, 10}, cs, cr) == Reject::ExpiredTx);
    t.expiry_height = 0;
    chk("expiry 0 (sentinel) -> ExpiredTx", validate(t, st, p, fx, cs, cr) == Reject::ExpiredTx);
    t.expiry_height = 1;
    chk("expiry == height -> valid", validate(t, st, p, fx, cs, cr) == Reject::None);
  }
  chk("surplus mismatch -> BadConservation",
      validate_block({cbf(0)}, {Tx{{coin}, {out(coin.amount - R11 - 1, 7)}}}, st, p, fx, &sub) ==
              BlockReject::TxInvalid &&
          sub == Reject::BadConservation);
  {
    std::set<uint32_t> pre{coin.index}, cr2;
    Tx dtx{{coin}, {out(coin.amount - R11, 7)}};
    dtx.expiry_height = 100;
    chk("input already consumed this block -> DoubleSpendInBatch",
        validate(dtx, st, p, fx, pre, cr2) == Reject::DoubleSpendInBatch);
  }
  {
    Tx t{{coin}, {out(coin.amount - R11, 7)}};
    t.fee_max = A_MAX + 1;
    chk("fee_max > A_MAX -> AmountOverflow",
        validate_block({cbf(0)}, {t}, st, p, fx, &sub) == BlockReject::TxInvalid && sub == Reject::AmountOverflow);
  }
  {
    Tx t{{coin}, {out(coin.amount - R11, 7)}};
    t.expiry_height = A_MAX + 1;
    chk("v1 expiry_height > A_MAX -> AmountOverflow (accept-set parity with tx_wire)",
        validate_block({cbf(0)}, {t}, st, p, fx, &sub) == BlockReject::TxInvalid && sub == Reject::AmountOverflow);
  }
  {
    std::set<uint32_t> cs, cr;
    Tx t{{coin}, {out(A_MAX + 1, 7)}};
    t.expiry_height = 100;
    chk("direct validate(): output > A_MAX -> AmountOverflow (validate_inner step 3, no block pre-scan)",
        validate(t, st, p, fx, cs, cr) == Reject::AmountOverflow);
  }
  {
    Output a = out(4000000000ull, 11), b = out(4000000000ull, 12);
    StateTree s2(32);
    s2.insert(a.commit());
    s2.insert(b.commit());
    chk("huge surplus -> BadConservation",
        validate_block({cbf(0)}, {Tx{{a, b}, {out(100, 13)}}}, s2, p, fx, &sub) == BlockReject::TxInvalid &&
            sub == Reject::BadConservation);
  }
  chk("2-out below FLOOR -> BelowFloor",
      validate_block({cbf(0)},
                     {Tx{{coin}, {out(FLOOR - 1, 14), out(coin.amount - (FLOOR - 1) - R12, 15)}}},
                     st,
                     p,
                     fx,
                     &sub) == BlockReject::TxInvalid &&
          sub == Reject::BelowFloor);

  // spec: def:bridgelock
  std::set<uint32_t> none_set;
  W12 cid = w(0x01);
  chk("vsize(1,2,2) == 14827 (worked_example_2in2out)", vsize(1, 2, 2) == 14827ull);
  chk("vsize(1,1,1) == 7423 (simple_1in1out)", vsize(1, 1, 1) == 7423ull);
  chk("vsize(2,1,1) == 7579 (v2 lock 1-in/1-out, A′ 156-B blob)", vsize(2, 1, 1) == 7579ull);
  chk("vsize(3,1,1) == 7623 (v3 register 1-in/1-out, RegParams priced, 200-B blob)", vsize(3, 1, 1) == 7623ull);
  chk("vsize(3,1,1) == vsize(1,1,1)+200 (exactly the RegParams blob)", vsize(3, 1, 1) == vsize(1, 1, 1) + 200ull);
  const uint64_t R2v1 = realized_fee(fx.base_fee, vsize(2, 1, 1));
  const uint64_t R2v0 = realized_fee(fx.base_fee, vsize(2, 1, 0));
  chk("R2v1 = 2", R2v1 == 2ull);
  chk("R2v0 = 1", R2v0 == 1ull);
  Output change{coin.amount - 25000 - R2v1 - S1, w(0x70), w(0x80)};
  // spec: def:bridgelock
  RegistryTree reg_lk;
  reg_lk.register_chain(cid, W12{});
  const RegistryTree reg_empty;
  chk("v2 well-formed lock (a_lock 25000 + change) -> None",
      validate_bridge_lock({coin}, {change}, cid, 25000, 7, st, reg_lk, p, fx, A_MAX, none_set, none_set) ==
          Reject::None);
  chk("v2 lock-all (n_out=0) -> BridgeLockInvalidOutputs",
      validate_bridge_lock({coin}, {}, cid, coin.amount - R2v0 - S1, 7, st, reg_lk, p, fx, A_MAX, none_set, none_set) ==
          Reject::BridgeLockInvalidOutputs);
  chk("v2 two outputs -> BridgeLockInvalidOutputs",
      validate_bridge_lock({coin},
                           {Output{12000, w(0x70), w(0x80)}, Output{12000, w(0x71), w(0x81)}},
                           cid,
                           25000,
                           7,
                           st,
                           reg_lk,
                           p,
                           fx,
                           A_MAX,
                           none_set,
                           none_set) == Reject::BridgeLockInvalidOutputs);
  // A mint_selector >= p never reaches the ledger: wire decode and ABI ingest reject it, so the
  // ledger does not inspect it and reserved ordinal 22 is never raised.
  chk("v2 mint_selector (>= p) is not a ledger reject (decode owns it) -> None",
      validate_bridge_lock({coin}, {change}, cid, 25000, KB::P, st, reg_lk, p, fx, A_MAX, none_set, none_set) ==
          Reject::None);
  chk("a_lock = MIN_LOCK_AMOUNT-1 (21083) -> BridgeLockAmountOutOfRange",
      validate_bridge_lock({coin},
                           {change},
                           cid,
                           MIN_LOCK_AMOUNT - 1,
                           7,
                           st,
                           reg_lk,
                           p,
                           fx,
                           A_MAX,
                           none_set,
                           none_set) == Reject::BridgeLockAmountOutOfRange);
  chk("a_lock = F_FEE+FLOOR (old 21002) -> BridgeLockAmountOutOfRange",
      validate_bridge_lock({coin}, {change}, cid, F_FEE + FLOOR, 7, st, reg_lk, p, fx, A_MAX, none_set, none_set) ==
          Reject::BridgeLockAmountOutOfRange);
  {
    Output change_min{coin.amount - MIN_LOCK_AMOUNT - R2v1 - S1, w(0x70), w(0x80)};
    chk("a_lock = MIN_LOCK_AMOUNT (21084) exactly -> None",
        validate_bridge_lock({coin},
                             {change_min},
                             cid,
                             MIN_LOCK_AMOUNT,
                             7,
                             st,
                             reg_lk,
                             p,
                             fx,
                             A_MAX,
                             none_set,
                             none_set) == Reject::None);
    Output dust_change{FLOOR - 1, w(0x70), w(0x80)};
    Output tight_in = out(MIN_LOCK_AMOUNT + FLOOR + R2v1 + sec_fee(height, MIN_LOCK_AMOUNT + FLOOR + R2v1 + 100), 0x72);
    StateTree st_q1(32);
    st_q1.insert(tight_in.commit());
    uint64_t sq1 = sec_fee(height, tight_in.amount);
    uint64_t alock_dust = tight_in.amount - (FLOOR - 1) - R2v1 - sq1;
    chk("v2 lock change < FLOOR -> BelowFloor",
        validate_bridge_lock({tight_in},
                             {dust_change},
                             cid,
                             alock_dust,
                             7,
                             st_q1,
                             reg_lk,
                             p,
                             fx,
                             A_MAX,
                             none_set,
                             none_set) == Reject::BelowFloor);
    Output exact_floor_change{FLOOR, w(0x70), w(0x80)};
    uint64_t alock_ok = tight_in.amount - FLOOR - R2v1 - sq1;
    chk("v2 lock change == FLOOR -> None",
        validate_bridge_lock({tight_in},
                             {exact_floor_change},
                             cid,
                             alock_ok,
                             7,
                             st_q1,
                             reg_lk,
                             p,
                             fx,
                             A_MAX,
                             none_set,
                             none_set) == Reject::None);
  }
  chk("v2 lock into UNREGISTERED chain -> BridgeLockUnregisteredChain",
      validate_bridge_lock({coin}, {change}, cid, 25000, 7, st, reg_empty, p, fx, A_MAX, none_set, none_set) ==
          Reject::BridgeLockUnregisteredChain);
  chk("v1 single output to an arbitrary owner (floating sweep) -> None",
      validate(Tx{{coin}, {Output{coin.amount - R11 - S1, w(0x99), w(0x60)}}}, st, p, fx, none_set, none_set) ==
          Reject::None);

  Tx v2tx{{coin}, {change}, (uint8_t)2, A_MAX, cid, 25000, 7};
  chk("v2 lock BLOCK -> None (fee burned, sec paid)",
      validate_block({cbfor({v2tx})}, {v2tx}, st, p, fx, nullptr, &reg_lk) == BlockReject::None);
  {
    Tx t{{coin}, {change}, (uint8_t)2, R2v1 + S1, cid, 25000, 7};
    chk("lock principal is OUTSIDE the ceiling -> None",
        validate_block({cbf(S1)}, {t}, st, p, fx, nullptr, &reg_lk) == BlockReject::None);
  }
  chk("v2 lock BLOCK into UNREGISTERED chain -> TxInvalid(BridgeLockUnregisteredChain)",
      validate_block({cbf(0)}, {v2tx}, st, p, fx, &sub, &reg_empty) == BlockReject::TxInvalid &&
          sub == Reject::BridgeLockUnregisteredChain);
  chk("v2 lock BLOCK with NULL registry -> TxInvalid(BridgeLockUnregisteredChain) (fail-closed)",
      validate_block({cbf(0)}, {v2tx}, st, p, fx, &sub) == BlockReject::TxInvalid &&
          sub == Reject::BridgeLockUnregisteredChain);
  Tx v2bad{{coin},
           {Output{12000, w(0x70), w(0x80)}, Output{12000, w(0x71), w(0x81)}},
           (uint8_t)2,
           A_MAX,
           cid,
           25000,
           7};
  chk("v2 BLOCK two outputs -> TxInvalid(BridgeLockInvalidOutputs)",
      validate_block({cbf(0)}, {v2bad}, st, p, fx, &sub, &reg_lk) == BlockReject::TxInvalid &&
          sub == Reject::BridgeLockInvalidOutputs);

  Output rbig = out(2000000, 0x33);
  st.insert(rbig.commit());
  uint64_t R3 = realized_fee(fx.base_fee, vsize(3, 1, 1));
  const uint64_t SR = sec_fee(height, 2000000);
  Tx v3ok{{rbig}, {out(2000000 - REGISTRATION_FEE - R3 - SR, 0x34)}, (uint8_t)3};
  chk("v3 register (EXACT REGISTRATION_FEE burn + sec + floating change) -> None",
      validate_block({cbf(SR)}, {v3ok}, st, p, fx) == BlockReject::None);
  uint64_t R3z = realized_fee(fx.base_fee, vsize(3, 1, 0));
  Output rz = out(REGISTRATION_FEE + R3z, 0x35);
  st.insert(rz.commit());
  Tx v3zero{{rz}, {}, (uint8_t)3};
  chk("v3 register n_out=0 -> TxInvalid(BridgeRegisterInvalidOutputs) ",
      validate_block({cbf(0)}, {v3zero}, st, p, fx, &sub) == BlockReject::TxInvalid &&
          sub == Reject::BridgeRegisterInvalidOutputs);
  Tx v3two{{rbig}, {out(FLOOR, 0x36), out(FLOOR, 0x37)}, (uint8_t)3};
  chk("v3 two outputs -> TxInvalid(BridgeRegisterInvalidOutputs)",
      validate_block({cbf(0)}, {v3two}, st, p, fx, &sub) == BlockReject::TxInvalid &&
          sub == Reject::BridgeRegisterInvalidOutputs);
  Tx v3noburn{{rbig}, {out(2000000 - REGISTRATION_FEE - R3 - SR + 1, 0x38)}, (uint8_t)3};
  chk("v3 wrong conservation (did not burn exactly REGISTRATION_FEE + fee) -> BadConservation",
      validate_block({cbf(0)}, {v3noburn}, st, p, fx, &sub) == BlockReject::TxInvalid &&
          sub == Reject::BadConservation);
  Tx v4{{rbig}, {out(2000000 - R3, 0x39)}, (uint8_t)4};
  chk("v4 -> TxInvalid(UnsupportedTxVersion) (the gate still fail-closes any version > 3)",
      validate_block({cbf(0)}, {v4}, st, p, fx, &sub) == BlockReject::TxInvalid && sub == Reject::UnsupportedTxVersion);
  Tx v3exp = v3ok;
  v3exp.expiry_height = 0;
  chk("v3 expired (expiry_height=0) -> TxInvalid(ExpiredTx) [native parity, was accept-then-unprovable]",
      validate_block({cbf(0)}, {v3exp}, st, p, fx, &sub) == BlockReject::TxInvalid && sub == Reject::ExpiredTx);

  // spec: rule:bridgeposition
  {
    Output pa = out(500000, 0x41);
    st.insert(pa.commit());
    Output pb = out(500000, 0x42);
    st.insert(pb.commit());
    const uint64_t SP = sec_fee(height, 500000);
    Tx spa{{pa}, {out(500000 - R11 - SP, 0x43)}};
    Tx spb{{pb}, {out(500000 - R11 - SP, 0x44)}};
    chk("v1 spend alone -> None", validate_block({cbfor({spa})}, {spa}, st, p, fx, &sub) == BlockReject::None);
    chk("two v1 spends, distinct coins -> None",
        validate_block({cbfor({spa, spb})}, {spa, spb}, st, p, fx, &sub) == BlockReject::None);
    chk("v2 bridge-only -> None",
        validate_block({cbfor({v2tx})}, {v2tx}, st, p, fx, &sub, &reg_lk) == BlockReject::None);
    chk("v2 spend->bridge (bridge LAST) -> None",
        validate_block({cbfor({spa, v2tx})}, {spa, v2tx}, st, p, fx, &sub, &reg_lk) == BlockReject::None);
    chk("v2 bridge->spend -> BridgeTxNotLast",
        validate_block({cbf(0)}, {v2tx, spa}, st, p, fx, &sub, &reg_lk) == BlockReject::BridgeTxNotLast);
    chk("v2 spend->bridge->spend -> BridgeTxNotLast",
        validate_block({cbf(0)}, {spa, v2tx, spb}, st, p, fx, &sub, &reg_lk) == BlockReject::BridgeTxNotLast);
    chk("v3 bridge-only -> None", validate_block({cbfor({v3ok})}, {v3ok}, st, p, fx, &sub) == BlockReject::None);
    chk("v3 spend->bridge (bridge LAST) -> None",
        validate_block({cbfor({spa, v3ok})}, {spa, v3ok}, st, p, fx, &sub) == BlockReject::None);
    chk("v3 bridge->spend -> BridgeTxNotLast",
        validate_block({cbf(0)}, {v3ok, spa}, st, p, fx, &sub) == BlockReject::BridgeTxNotLast);
    chk("v3 spend->bridge->spend -> BridgeTxNotLast",
        validate_block({cbf(0)}, {spa, v3ok, spb}, st, p, fx, &sub) == BlockReject::BridgeTxNotLast);
    chk("precedence: non-last AND invalid -> BridgeTxNotLast, not TxInvalid",
        validate_block({cbf(0)}, {v2bad, spa}, st, p, fx, &sub, &reg_lk) == BlockReject::BridgeTxNotLast);
    chk("two consecutive bridge txs at suffix ([v2, v3]) -> None",
        validate_block({cbfor({v2tx, v3ok})}, {v2tx, v3ok}, st, p, fx, &sub, &reg_lk) == BlockReject::None);
    chk("[v1, v3, v2] contiguous suffix -> None",
        validate_block({cbfor({spa, v3ok, v2tx})}, {spa, v3ok, v2tx}, st, p, fx, &sub, &reg_lk) == BlockReject::None);
    chk("[v3, v1, v2] interleaved v1 after v3 -> BridgeTxNotLast",
        validate_block({cbf(0)}, {v3ok, spa, v2tx}, st, p, fx, &sub, &reg_lk) == BlockReject::BridgeTxNotLast);
    W12 cid_new = w(0x99);
    Tx v3new = v3ok;
    v3new.chain_id = cid_new;
    Tx v2new = v2tx;
    v2new.chain_id = cid_new;
    chk("[REGISTER(C_new), LOCK(C_new)] -> None",
        validate_block({cbfor({v3new, v2new})}, {v3new, v2new}, st, p, fx, &sub, &reg_empty) == BlockReject::None);
    chk("[LOCK(C_new), REGISTER(C_new)] -> TxInvalid(BridgeLockUnregisteredChain)",
        validate_block({cbf(0)}, {v2new, v3new}, st, p, fx, &sub, &reg_empty) == BlockReject::TxInvalid &&
            sub == Reject::BridgeLockUnregisteredChain);
  }

  // spec: rule:bridgeposition
  // A block at the bridge-op ceiling: an ordinary spend, then registrations of four new chains
  // interleaved with 27 locks spread over them (31 bridge txs, the rest of K left to releases). Each
  // lock may target only a chain registered by an earlier tx of the same block, tracked per chain.
  {
    StateTree sk(32);
    const W12 C[4] = {w(0xA01), w(0xA02), w(0xA03), w(0xA04)};
    uint32_t tag = 0x2000;
    auto coin_of = [&](uint64_t amount) {
      Output o = out(amount, tag);
      tag += 2;
      sk.insert(o.commit());
      return o;
    };
    auto reg_tx = [&](const W12& cid) {
      Output in = coin_of(2000000);
      Tx t{{in}, {out(in.amount - REGISTRATION_FEE - R3 - sec_fee(height, in.amount), tag)}, (uint8_t)3};
      tag += 2;
      t.chain_id = cid;
      return t;
    };
    auto lock_tx = [&](const W12& cid) {
      Output in = coin_of(100000);
      const uint64_t a_lock = 25000;
      Tx t{{in}, {out(in.amount - a_lock - R2v1 - sec_fee(height, in.amount), tag)}, (uint8_t)2, A_MAX, cid, a_lock, 7};
      tag += 2;
      return t;
    };
    Output sp_in = coin_of(500000);
    const Tx spend{{sp_in}, {out(sp_in.amount - R11 - sec_fee(height, sp_in.amount), tag)}};
    tag += 2;
    std::vector<Tx> k_block{spend};
    size_t n_bridge = 0;
    for (int c = 0; c < 4; ++c) {
      k_block.push_back(reg_tx(C[c]));
      ++n_bridge;
      for (int j = 0; j < (c < 3 ? 7 : 6); ++j) {
        k_block.push_back(lock_tx(C[(c + j) % (c + 1)]));
        ++n_bridge;
      }
    }
    chk("K-scale block built as intended: 4 registrations + 27 locks after one spend",
        n_bridge == 31 && k_block.size() == 32);
    chk("[v1, REG(C1), locks.., REG(C4), locks over C1..C4] (31 bridge txs, 4 new chains) -> None",
        validate_block({cbfor(k_block)}, k_block, sk, p, fx, &sub, &reg_empty) == BlockReject::None);

    // The same block with one lock to C4 moved before REG(C4): every other lock still targets a chain
    // registered earlier in the block, so only the per-chain tracking can refuse it.
    std::vector<Tx> early = k_block;
    size_t reg4 = 0;
    for (size_t i = 0; i < early.size(); ++i)
      if (early[i].version == 3 && early[i].chain_id == C[3])
        reg4 = i;
    size_t lock4 = 0;
    for (size_t i = reg4 + 1; i < early.size(); ++i)
      if (early[i].version == 2 && early[i].chain_id == C[3]) {
        lock4 = i;
        break;
      }
    const Tx moved = early[lock4];
    early.erase(early.begin() + static_cast<std::ptrdiff_t>(lock4));
    early.insert(early.begin() + static_cast<std::ptrdiff_t>(reg4), moved);
    chk("same block with LOCK(C4) moved before REG(C4) -> TxInvalid(BridgeLockUnregisteredChain)",
        reg4 > 0 && lock4 > reg4 &&
            validate_block({cbfor(early)}, early, sk, p, fx, &sub, &reg_empty) == BlockReject::TxInvalid &&
            sub == Reject::BridgeLockUnregisteredChain);

    // validate_block takes only the summed total_release_fees; here it is the sum of release_fee
    // over 32 distinct grosses, and no release ops are present.
    uint64_t rfees = 0;
    for (uint64_t i = 0; i < 32; ++i)
      rfees += release_fee(height, 100000 + 997 * i);
    const Tx one{{coin}, {out(coin.amount - R11 - S1, 7)}};
    chk("total_release_fees = sum of 32 release_fee values + a spend, coinbase = emission + sec + total -> None",
        validate_block({cbf(S1 + rfees)}, {one}, st, p, fx, nullptr, nullptr, rfees) == BlockReject::None);
    chk("total_release_fees = sum of 32 release_fee values, coinbase one unit short -> CoinbaseWrongEmission",
        validate_block({cbf(S1 + rfees - 1)}, {one}, st, p, fx, nullptr, nullptr, rfees) ==
            BlockReject::CoinbaseWrongEmission);

    // spec: rule:coinbase — coinbase output count bound (1 <= n_cb <= MAXCB = 2) with exact sum.
    {
      const uint64_t em = emission(height);
      Output cb0{em / 2, w(501), {}};
      Output cb1{em - em / 2, w(502), {}};
      coinbase_salt_12(height, 0, cb0.salt.data());
      coinbase_salt_12(height, 1, cb1.salt.data());
      chk("coinbase with MAXCB (2) outputs summing to emission -> None",
          validate_block({cb0, cb1}, {}, st, p, fx) == BlockReject::None);

      Output t0{em / 3, w(501), {}};
      Output t1{em / 3, w(502), {}};
      Output t2{em - 2 * (em / 3), w(503), {}};
      coinbase_salt_12(height, 0, t0.salt.data());
      coinbase_salt_12(height, 1, t1.salt.data());
      coinbase_salt_12(height, 2, t2.salt.data());
      chk("coinbase with MAXCB+1 (3) outputs summing to exact emission -> CoinbaseWrongEmission",
          validate_block({t0, t1, t2}, {}, st, p, fx) == BlockReject::CoinbaseWrongEmission);
    }
  }

  // spec: rule:releaseheight
  {
    chk("AGG_LAG single-sourced from conformance agg_lag",
        AGG_LAG == conf_u64(slurp("../../conformance/consensus_constants.json"), "agg_lag"));
    for (uint64_t h2 = 1; h2 <= AGG_LAG; h2++) {
      StateTree es(32);
      Output cb{emission(h2), w(999), {}};
      coinbase_salt_12(h2, 0, cb.salt.data());
      FeeCtx fxr{BASE_FEE_GENESIS, h2};
      char nm[96];
      snprintf(nm, sizeof nm, "ramp height %llu: empty block, coinbase = emission -> None", (unsigned long long)h2);
      chk(nm, validate_block({cb}, {}, es, p, fxr) == BlockReject::None);
    }
    using specie_exec::ExecOp;
    using specie_exec::execution_digest;
    auto eqW = [](const specie_exec::W12& a, const specie_exec::W12& b) {
      for (int i = 0; i < 12; i++)
        if (a[i] != b[i])
          return false;
      return true;
    };
    ExecOp o1{specie_exec::OP_OUTPUT_INSERT, 1, 998, w(0x41)};
    ExecOp o4{specie_exec::OP_BRIDGE_RELEASE_INSERT, 1, 500, w(0x42), w(0x43)};
    std::vector<ExecOp> ramp = {o1, o4};
    std::vector<ExecOp> noop4 = {o1};
    chk("exec_root: op-4 at ramp height 1 EXCLUDED (digest == stream without the release)",
        eqW(execution_digest(ramp, 1), execution_digest(noop4, 1)));
    chk("exec_root: op-4 at ramp height AGG_LAG EXCLUDED (digest == stream without the release)",
        eqW(execution_digest(ramp, AGG_LAG), execution_digest(noop4, AGG_LAG)));
    chk("exec_root CONTROL: op-4 at height AGG_LAG+1 (=7) INCLUDED (digest == full stream, != without-release)",
        eqW(execution_digest(ramp, AGG_LAG + 1), execution_digest_postramp(ramp)) &&
            !eqW(execution_digest(ramp, AGG_LAG + 1), execution_digest(noop4, AGG_LAG + 1)));
  }

  {
    std::string cc = slurp("../../conformance/consensus_constants.json");
    struct RN {
      const char* name;
      int val;
    };
    const RN tbl[] = {
        {"None", (int)Reject::None},
        {"MalformedNoInputs", (int)Reject::MalformedNoInputs},
        {"MalformedNoOutputs", (int)Reject::MalformedNoOutputs},
        {"MalformedDuplicateInput", (int)Reject::MalformedDuplicateInput},
        {"BelowFloor", (int)Reject::BelowFloor},
        {"UnknownInput", (int)Reject::UnknownInput},
        {"ChainedSpendNotAllowed", (int)Reject::ChainedSpendNotAllowed},
        {"DoubleSpendInBatch", (int)Reject::DoubleSpendInBatch},
        {"DuplicateNewCommitment", (int)Reject::DuplicateNewCommitment},
        {"BadConservation", (int)Reject::BadConservation},
        {"AmountOverflow", (int)Reject::AmountOverflow},
        {"TooManyInputs", (int)Reject::TooManyInputs},
        {"TooManyOutputs", (int)Reject::TooManyOutputs},
        {"FeeBelowMinimum", (int)Reject::FeeBelowMinimum},
        {"FeeCeilingExceeded", (int)Reject::FeeCeilingExceeded},
        {"BadSignature", (int)Reject::BadSignature},
        {"CommitmentIsEmpty", (int)Reject::CommitmentIsEmpty},
        {"BridgeLockInvalidOutputs", (int)Reject::BridgeLockInvalidOutputs},
        {"BridgeLockAmountOutOfRange", (int)Reject::BridgeLockAmountOutOfRange},
        {"BridgeLockChainIdMismatch", (int)Reject::BridgeLockChainIdMismatch},
        {"BridgeLockReserveMismatch", (int)Reject::BridgeLockReserveMismatch},
        {"BridgeLockFieldsInV1", (int)Reject::BridgeLockFieldsInV1},
        {"BridgeLockMalformedCommitment", (int)Reject::BridgeLockMalformedCommitment},
        {"UnsupportedTxVersion", (int)Reject::UnsupportedTxVersion},
        {"ExpiredTx", (int)Reject::ExpiredTx},
        {"BridgeRegisterInvalidOutputs", (int)Reject::BridgeRegisterInvalidOutputs},
        {"BridgeLockUnregisteredChain", (int)Reject::BridgeLockUnregisteredChain},
        {"IndexOutOfRange", (int)Reject::IndexOutOfRange},
        {"InputSlotMismatch", (int)Reject::InputSlotMismatch},
        {"InputSlotConsumed", (int)Reject::InputSlotConsumed},
        {"OutputSlotOccupied", (int)Reject::OutputSlotOccupied},
    };
    size_t arr = cc.find("\"reject_reasons\"");
    size_t lb = cc.find('[', arr), rb = cc.find(']', lb);
    int checked = 0;
    for (size_t o = cc.find("\"ordinal\"", lb); o != std::string::npos && o < rb; o = cc.find("\"ordinal\"", o + 1)) {
      int ord = (int)std::strtol(cc.c_str() + cc.find(':', o) + 1, nullptr, 10);
      size_t nk = cc.find("\"name\"", o), q1 = cc.find('"', cc.find(':', nk) + 1), q2 = cc.find('"', q1 + 1);
      std::string nm = cc.substr(q1 + 1, q2 - q1 - 1);
      int found = -1;
      for (const auto& e : tbl)
        if (nm == e.name) {
          found = e.val;
          break;
        }
      chk((std::string("Reject ordinal pinned vs registry: ") + nm).c_str(), found == ord);
      checked++;
    }
    chk("reject_reasons registry fully mirrored by the C++ Reject enum (count)",
        checked == (int)(sizeof(tbl) / sizeof(tbl[0])));
  }

  {
    std::string cc = slurp("../../conformance/consensus_constants.json");
    struct BR {
      const char* name;
      int val;
    };
    const BR tbl[] = {
#define SPECIE_BR_ROW(n) {#n, (int)BlockReject::n},
        SPECIE_BLOCK_REJECTS(SPECIE_BR_ROW)
#undef SPECIE_BR_ROW
    };
    const int N = (int)(sizeof(tbl) / sizeof(tbl[0]));

    {
      bool dup = false;
      for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++)
          if (std::string(tbl[i].name) == tbl[j].name)
            dup = true;
      chk("block_rejects: the C++ name list has no duplicate entry", !dup);
    }

    size_t arr = cc.find("\"block_rejects\"");
    size_t lb = arr == std::string::npos ? std::string::npos : cc.find('[', arr);
    size_t rb = lb == std::string::npos ? std::string::npos : cc.find(']', lb);
    chk("block_rejects registry present and well-formed in consensus_constants.json",
        arr != std::string::npos && lb != std::string::npos && rb != std::string::npos && rb > lb);
    if (arr == std::string::npos || lb == std::string::npos || rb == std::string::npos) {
      chk("block_rejects registry non-empty (cannot pin ordinals against an absent registry)", false);
    } else {
      int checked = 0;
      bool dup_ord = false;
      int seen[64] = {0};
      for (size_t o = cc.find("\"ordinal\"", lb); o != std::string::npos && o < rb; o = cc.find("\"ordinal\"", o + 1)) {
        int ord = (int)std::strtol(cc.c_str() + cc.find(':', o) + 1, nullptr, 10);
        size_t nk = cc.find("\"name\"", o), q1 = cc.find('"', cc.find(':', nk) + 1), q2 = cc.find('"', q1 + 1);
        std::string nm = cc.substr(q1 + 1, q2 - q1 - 1);
        if (ord >= 0 && ord < 64) {
          if (seen[ord]++)
            dup_ord = true;
        }
        int found = -1;
        for (const auto& e : tbl)
          if (nm == e.name) {
            found = e.val;
            break;
          }
        chk((std::string("BlockReject ordinal pinned vs registry: ") + nm).c_str(), found == ord);
        if (found == ord)
          chk((std::string("BlockReject name round-trips from the enum value: ") + nm).c_str(),
              std::string(block_reject_name((BlockReject)found)) == nm);
        checked++;
      }
      chk("block_rejects registry non-empty (at least one entry iterated)", checked > 0);
      chk("block_rejects registry has no duplicate ordinal", !dup_ord);
      chk("block_rejects registry fully mirrored by the C++ BlockReject enum (count)", checked == N);
    }
  }

  printf("==== C++ state machine (fee-model economics) reason-pinned: %d passed, %d failed ====\n", pass, fail);
  return fail == 0 ? 0 : 1;
}
