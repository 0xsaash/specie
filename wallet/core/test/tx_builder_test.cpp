// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the transaction builder: coin selection and output construction.
// Checks selection of up to MAX_INPUTS inputs into a payment plus a required self-change output,
// the flat fee and ad-valorem security fee, and that change below FLOOR is rejected, never folded
// into the fee, including the v2 lock's single floating change. Also checks fresh per-output salts,
// invoice-supplied salts, and the bridge lock path.

#include <cstdint>
#include <string>
#include <vector>

#include "test_util.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/fee_model.h"
#include "specie/wallet/fee_model.h"
#include "specie/wallet/tx_builder.h"
#include "specie/wallet/specie_wallet.h"

using namespace specie::wallet;

class CounterSalt : public SaltSource {
public:
  Salt next() override {
    Salt s{};
    uint32_t v = ++ctr_;
    for (int b = 0; b < 4; b++)
      s[b] = uint8_t(v >> (8 * b));
    return s;
  }
  uint32_t ctr_ = 0;
};

static OwnerRoot mkowner(uint8_t b) {
  OwnerRoot o{};
  o[0] = b;
  return o;
}
static Coin mkcoin(uint64_t amount, uint8_t id) {
  Coin c;
  c.amount = amount;
  c.owner = mkowner(0xA0);
  c.commitment[0] = id;
  return c;
}
template <class F> static bool throws(F f) {
  try {
    f();
    return false;
  } catch (const BuildError&) {
    return true;
  }
}

int main() {
  CounterSalt salts;
  TxBuilder b(salts);
  const OwnerRoot R = mkowner(0x50);
  const OwnerRoot CHG = mkowner(0xC0);

  CHECK(throws([&] { b.build({mkcoin(1000000, 1)}, BuildRequest{R, 999998, CHG, std::nullopt, 0}); }));

  CHECK_MSG(
      throws([&] { b.build({mkcoin(1000000, 9)}, BuildRequest{R, 100, CHG, std::nullopt, uint64_t(A_MAX) + 1}); }),
      "fee_max > A_max rejected client-side");

  for (const uint64_t fee : {uint64_t(A_MAX) + 1, UINT64_MAX}) {
    const BuildRequest req{R, 1000000, CHG, std::nullopt, fee};
    const std::vector<Coin> funding{mkcoin(5000000, 1)};
    CHECK(throws([&] { b.build(funding, req); }));
    CHECK(throws([&] { b.build_from(funding, req); }));
  }

  {
    BuildRequest req{R, 1000000, CHG, std::nullopt, 0};
    Tx tx = b.build({mkcoin(5000000, 2)}, req);
    CHECK(tx.outputs.size() == 2);
    CHECK(tx.outputs[1].amount == 5000000 - 1000000 - F_FEE_UNITS - specie::wallet::sec_fee_at_height(5000000, 0));
    CHECK(tx.outputs[1].owner == CHG);
    CHECK(tx.outputs[0].salt != tx.outputs[1].salt);
    CHECK(tx.conserves());
  }

  {
    std::vector<Coin> coins = {mkcoin(3000000, 3), mkcoin(2000000, 4), mkcoin(1000000, 5), mkcoin(500000, 6)};
    BuildRequest req{R, 4000000, CHG, std::nullopt, 0};
    Tx tx = b.build(coins, req);
    CHECK(tx.inputs.size() == 2);
    CHECK(tx.conserves());
  }

  CHECK(throws([&] { b.build({mkcoin(1000050, 7)}, BuildRequest{R, 1000000, CHG, std::nullopt, 0}); }));

  {
    std::vector<Coin> coins = {mkcoin(1000050, 70), mkcoin(1000000, 71)};
    Tx tx = b.build(coins, BuildRequest{R, 1000000, CHG, std::nullopt, 0});
    CHECK(tx.inputs.size() == 2);
    CHECK(tx.outputs.size() == 2);
    CHECK(tx.outputs[0].amount == 1000000);
    CHECK(tx.outputs[1].amount == 2000050 - 1000000 - F_FEE_UNITS - specie::wallet::sec_fee_at_height(2000050, 0));
    CHECK(tx.outputs[1].amount >= uint64_t(FLOOR_UNITS));
    CHECK(tx.conserves());
  }

  CHECK(throws([&] { b.build({mkcoin(1000000, 8)}, BuildRequest{R, 50, CHG, std::nullopt, 0}); }));

  CHECK(throws([&] { b.build({mkcoin(100, 9)}, BuildRequest{R, 1000000, CHG, std::nullopt, 0}); }));

  {
    std::vector<Coin> coins;
    for (int i = 0; i < specie::wallet::MAX_INPUTS + 1; i++)
      coins.push_back(mkcoin(100000, static_cast<uint8_t>(20 + i)));
    CHECK(
        throws([&] { b.build(coins, BuildRequest{R, 100000ull * specie::wallet::MAX_INPUTS, CHG, std::nullopt, 0}); }));
  }

  {
    Salt invsalt{};
    invsalt[0] = 0xEE;
    BuildRequest req{R, 1000000, CHG, invsalt, 0};
    Tx tx = b.build({mkcoin(5000000, 30)}, req);
    CHECK(tx.outputs[0].salt == invsalt);
  }

  auto mkbl = [&](uint64_t a_lock) {
    BridgeLockRequest r;
    r.a_lock = a_lock;
    r.change_owner = CHG;
    r.fee = 0;
    r.chain_id[0] = 1;
    r.mint_selector = 7;
    r.dest[0] = 0xD1;
    r.nonce[0] = 0x9E;
    return r;
  };

  {
    Tx tx = b.build_bridge_lock({mkcoin(5000000, 40)}, mkbl(1000000));
    CHECK(tx.version == TX_VERSION_V2);
    CHECK(tx.a_lock == 1000000);
    CHECK(tx.chain_id[0] == 1);
    CHECK(tx.mint_selector == 7 && tx.dest[0] == 0xD1 && tx.nonce[0] == 0x9E);
    Hash mc{};
    specie_mint_commitment(tx.chain_id.data(), tx.mint_selector, tx.dest.data(), tx.nonce.data(), mc.data());
    CHECK(mc != Hash{});
    CHECK(tx.outputs.size() == 1);
    CHECK(tx.outputs[0].owner == CHG);
    CHECK(tx.conserves());
  }

  {
    auto r = mkbl(1000000);
    r.fee = 5000;
    CHECK_MSG(throws([&] { b.build_bridge_lock({mkcoin(1005000, 41)}, r); }),
              "exact-cover (change==0, n_out==0) bridge-lock is REFUSED — wallet always emits n_out==1");
  }

  CHECK(throws([&] { b.build_bridge_lock({mkcoin(5000000, 42)}, mkbl(50)); }));
  CHECK(throws([&] { b.build_bridge_lock({mkcoin(100, 44)}, mkbl(1000000)); }));
  CHECK(throws([&] {
    auto r = mkbl(1000000);
    r.fee = 1;
    b.build_bridge_lock({mkcoin(5000000, 47)}, r);
  }));

  CHECK(throws([&] { b.build_bridge_lock({mkcoin(5000000, 49)}, mkbl(MIN_LOCK_AMOUNT_UNITS - 1)); }));
  {
    Tx tx = b.build_bridge_lock({mkcoin(5000000, 50)}, mkbl(MIN_LOCK_AMOUNT_UNITS));
    CHECK(tx.version == TX_VERSION_V2);
    CHECK(tx.a_lock == uint64_t(MIN_LOCK_AMOUNT_UNITS));
  }

  {
    auto r1 = mkbl(1000000);
    auto r2 = mkbl(1000000);
    r2.nonce[0] = 0x77;
    Tx t1 = b.build_bridge_lock({mkcoin(5000000, 45)}, r1);
    Tx t2 = b.build_bridge_lock({mkcoin(5000000, 46)}, r2);
    CHECK(t1.nonce != t2.nonce);
    Hash m1{}, m2{};
    specie_mint_commitment(t1.chain_id.data(), t1.mint_selector, t1.dest.data(), t1.nonce.data(), m1.data());
    specie_mint_commitment(t2.chain_id.data(), t2.mint_selector, t2.dest.data(), t2.nonce.data(), m2.data());
    CHECK(m1 != m2);
  }

  {
    const uint64_t AM = uint64_t(A_MAX);
    CHECK(throws(
        [&] { b.build_from({mkcoin(AM + FLOOR_UNITS + 100, 80)}, BuildRequest{R, AM + 1, CHG, std::nullopt, 0}); }));
    CHECK(throws(
        [&] { b.build_from({mkcoin(AM, 81), mkcoin(AM, 82)}, BuildRequest{R, 1000000, CHG, std::nullopt, 0}); }));
    CHECK(!throws([&] { b.build_from({mkcoin(AM + 5000000, 83)}, BuildRequest{R, AM, CHG, std::nullopt, 0}); }));
    CHECK(throws([&] { b.build_bridge_lock({mkcoin(AM, 84), mkcoin(AM, 85)}, mkbl(AM + 1)); }));
    CHECK(throws([&] { b.build_bridge_lock({mkcoin(AM, 86), mkcoin(AM, 87)}, mkbl(1000000)); }));
  }

  {
    Salt cs{};
    cs[0] = 0xC5;
    cs[1] = 0x99;
    Salt rs{};
    rs[0] = 0x12;
    rs[1] = 0x34;
    BuildRequest req{R, 1000000, CHG, rs, 0, cs};
    Tx tx = b.build_from({mkcoin(5000000, 90)}, req);
    CHECK(tx.outputs[0].salt == rs);
    CHECK(tx.outputs[1].salt == cs);
    BuildRequest req2{R, 1000000, CHG, std::nullopt, 0};
    Tx tx2 = b.build_from({mkcoin(5000000, 91)}, req2);
    CHECK(tx2.outputs[1].salt != cs);
    Salt bcs{};
    bcs[0] = 0xBC;
    bcs[1] = 0x77;
    auto rbl = mkbl(1000000);
    rbl.change_salt = bcs;
    Tx txb = b.build_bridge_lock({mkcoin(5000000, 92)}, rbl);
    CHECK(txb.outputs.size() == 1 && txb.outputs[0].salt == bcs);
  }

  {
    const uint64_t amount = uint64_t(FLOOR_UNITS), fee = uint64_t(F_FEE_UNITS);
    const uint64_t sum = amount + fee + uint64_t(FLOOR_UNITS) + 1;
    BuildRequest r0{R, amount, CHG, std::nullopt, fee};
    r0.height = 0;
    CHECK_MSG(throws([&] { b.build_from({mkcoin(sum, 40)}, r0); }),
              "epoch 0 (4 bps from genesis): change = FLOOR+1 < FLOOR + sec is REFUSED (was: sec=0 accepted)");
    BuildRequest r6{R, amount, CHG, std::nullopt, fee};
    r6.height = 6 * 210000;
    CHECK_MSG(throws([&] { b.build_from({mkcoin(sum, 41)}, r6); }),
              "epoch 6: change−sec_fee < FLOOR is REFUSED (was: BelowFloor at inclusion -> frozen inputs)");
    BuildRequest r6b{R, amount, CHG, std::nullopt, fee};
    r6b.height = 6 * 210000;
    CHECK_MSG(!throws([&] { b.build_from({mkcoin(sum + 1'000'000, 42)}, r6b); }),
              "epoch 6: ample change still builds (sizing only tightens the dust boundary)");
  }

  // spec: rule:validtx
  {
    auto r0 = mkbl(1000000);
    r0.height = 0;
    CHECK_MSG(throws([&] { b.build_bridge_lock({mkcoin(1007529, 60)}, r0); }),
              "epoch 0: change(2) <= sec(403) underflows the floating output -> REFUSED");
    auto r6 = mkbl(1000000);
    r6.height = 6 * 210000;
    CHECK_MSG(throws([&] { b.build_bridge_lock({mkcoin(1007529, 61)}, r6); }),
              "epoch 6: change(2) <= sec(403) underflows the floating output -> REFUSED");
    auto r6b = mkbl(1000000);
    r6b.height = 6 * 210000;
    CHECK_MSG(!throws([&] { b.build_bridge_lock({mkcoin(2000000, 62)}, r6b); }),
              "epoch 6: change comfortably >= FLOOR + sec still builds");

    auto r_bnd = mkbl(1000000);
    r_bnd.fee = 5000;
    r_bnd.height = 0;
    const uint64_t exact_sum = 1000000 + 5000 + 410 + uint64_t(FLOOR_UNITS);
    CHECK(specie::wallet::sec_fee_at_height(exact_sum, 0) == 410);
    CHECK(specie::wallet::sec_fee_at_height(exact_sum - 1, 0) == 410);
    CHECK_MSG(throws([&] { b.build_bridge_lock({mkcoin(exact_sum - 1, 65)}, r_bnd); }),
              "boundary: v2 lock change - sec == FLOOR - 1 MUST be rejected");
    Tx tx_exact = b.build_bridge_lock({mkcoin(exact_sum, 66)}, r_bnd);
    CHECK_MSG(tx_exact.outputs.size() == 1 && tx_exact.outputs[0].amount == uint64_t(FLOOR_UNITS),
              "boundary: v2 lock change - sec == FLOOR MUST succeed with exact FLOOR output");
  }

  {
    auto rlo = mkbl(1000000);
    rlo.base_fee = 0;
    const uint64_t fee_lo = b.build_bridge_lock({mkcoin(2000000, 63)}, rlo).fee;
    auto rhi = mkbl(1000000);
    rhi.base_fee = 20000;
    const uint64_t fee_hi = b.build_bridge_lock({mkcoin(2000000, 64)}, rhi).fee;
    const uint64_t sec = specie::wallet::sec_fee_at_height(2000000, 0);
    rhi.height = 7 * HALVING_INTERVAL_BLOCKS - EXPIRY_DELTA_BLOCKS;
    const auto at_epoch = b.build_bridge_lock({mkcoin(2000000, 64)}, rhi);
    CHECK(at_epoch.fee == fee_ceiling_for(1, 1, 20000, 2) + 2400);
    BuildRequest payment{R, 1'000'000, CHG, std::nullopt, 0};
    payment.height = rhi.height;
    const auto pay = b.build_autosized({mkcoin(2000000, 63)}, payment, 20000);
    CHECK(pay.fee == 22500 + 2400);
    CHECK_MSG(fee_lo == fee_for(1, 1, 1, 2) + sec && fee_hi == fee_ceiling_for(1, 1, 20000, 2) + sec && fee_hi > fee_lo,
              "high baseFee raises the bridge fee_max to the node's realized fee + sec (was: rate-1 floor -> frozen)");
  }

  {
    std::vector<Coin> pool = {mkcoin(25000, 71),
                              mkcoin(25000, 72),
                              mkcoin(25000, 73),
                              mkcoin(25000, 74),
                              mkcoin(25000, 75),
                              mkcoin(25000, 76)};
    Tx seeded = b.build(pool, BuildRequest{R, uint64_t(FLOOR_UNITS), CHG, std::nullopt, fee_for(1, 2)});
    std::vector<Coin> sel;
    for (const auto& in : seeded.inputs)
      sel.push_back(in.coin);
    const uint64_t resized = fee_ceiling_for(sel.size(), 2, 0);
    CHECK_MSG(sel.size() == 2 && throws([&] {
                b.build_from(sel, BuildRequest{R, uint64_t(FLOOR_UNITS), CHG, std::nullopt, resized});
              }),
              "the 1-input-seed two-pass under-selects (2 inputs) -> resized fee leaves sub-FLOOR change (the bug)");
    BuildRequest ar{R, uint64_t(FLOOR_UNITS), CHG, std::nullopt, 0};
    ar.height = 0;
    Tx fixed = b.build_autosized(pool, ar, 0);
    CHECK_MSG(fixed.inputs.size() >= 3 && fixed.outputs[1].amount >= uint64_t(FLOOR_UNITS),
              "build_autosized grows the fee with the input count -> selects enough for change >= FLOOR");
  }

  {
    Coin first = mkcoin(5000000, 1), second = first;
    first.slot = 3;
    second.slot = 5;
    const BuildRequest req{R, 1000000, CHG, std::nullopt, 0};
    const auto tx = b.build({first, second}, req);
    CHECK(tx.inputs.size() == 2 && tx.inputs[0].coin.slot != tx.inputs[1].coin.slot);
    CHECK(tx.conserves());
    try {
      std::vector<Coin> many(MAX_INPUTS + 1, first);
      for (uint32_t slot = 0; slot < many.size(); ++slot)
        many[slot].slot = slot;
      b.build(many, req);
      CHECK(false);
    } catch (const BuildError& e) {
      CHECK(std::string(e.what()).find("TWIN_INPUT_LIMIT") != std::string::npos);
    }
  }

  TU_DONE();
}
