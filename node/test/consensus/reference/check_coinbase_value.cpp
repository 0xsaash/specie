// Direct boundary tests of the coinbase value and output-count rules in ledger.hpp.
// Drives production validate_block with pinned literal verdicts: exact emission, halving,
// under-claim, over-claim, security fees, burned realized fees, height-dependent ad-valorem
// release fees (including rejection of the retired flat-F_FEE formula), and 2- vs 3-output
// coinbases.
#include "ledger.hpp"
#include "state_tree.hpp"
#include <cstdint>
#include <cstdio>
#include <vector>

using namespace specie_core;

namespace {

W12 Pat(uint32_t seed) {
  W12 w{};
  for (int i = 0; i < 12; ++i)
    w[i] = seed + static_cast<uint32_t>(i);
  return w;
}

Output MakeCoinbase(uint64_t height, uint64_t index, uint64_t amount, uint32_t owner_seed) {
  Output cb{amount, Pat(owner_seed), {}};
  coinbase_salt_12(height, index, cb.salt.data());
  return cb;
}

// One v1 spend at base_fee = 2: input 1,000,000, realized floor(2 * 7423 / 7527) = 1,
// security fee 4 bps of 1,000,000 = 400 (epochs 0..6), output = 999,599.
constexpr uint64_t kBaseFee = 2;
constexpr uint64_t kInAmt = 1000000;
constexpr uint64_t kOutAmt = 999599;

struct Case {
  const char* name;
  uint64_t height;
  bool with_tx;
  uint64_t release_fees;
  uint64_t reward;
  uint64_t coinbase_sum;
  BlockReject expect;
};

// Release fees at height 1 (8 bps): gross 1,000,000 -> 800; 21,084 -> 16; 100,000,000 -> 80,000.
constexpr Case cases[] = {
    {"genesis_flat", 1, false, 0, 50000000, 50000000, BlockReject::None},
    {"halving_1", 210000, false, 0, 25000000, 25000000, BlockReject::None},
    {"epoch6_with_sec_fee", 1260000, true, 0, 781250, 781650, BlockReject::None},
    {"under_claim", 1, false, 0, 50000000, 49999999, BlockReject::CoinbaseWrongEmission},
    {"over_claim_old_e_plus_surplus", 1, false, 0, 50000000, 50000002, BlockReject::CoinbaseWrongEmission},
    {"genesis_with_sec_fee", 1, true, 0, 50000000, 50000400, BlockReject::None},
    {"genesis_sec_fee_omitted", 1, true, 0, 50000000, 50000000, BlockReject::CoinbaseWrongEmission},
    {"genesis_sec_fee_double_counted", 1, true, 0, 50000000, 50000800, BlockReject::CoinbaseWrongEmission},
    {"genesis_burned_realized_double_counted", 1, true, 0, 50000000, 50000401, BlockReject::CoinbaseWrongEmission},
    {"one_release_ad_valorem", 1, false, 800, 50000000, 50000800, BlockReject::None},
    {"release_fee_retired_flat_rejected", 1, false, 800, 50000000, 50000002, BlockReject::CoinbaseWrongEmission},
    {"release_fee_omitted", 1, false, 800, 50000000, 50000000, BlockReject::CoinbaseWrongEmission},
    {"release_fee_double_paid", 1, false, 800, 50000000, 50001600, BlockReject::CoinbaseWrongEmission},
    {"fee_claimed_with_no_release", 1, false, 0, 50000000, 50000800, BlockReject::CoinbaseWrongEmission},
    {"three_releases_ad_valorem", 1, false, 80816, 50000000, 50080816, BlockReject::None},
    {"mixed_sec_and_release", 1, true, 1600, 50000000, 50002000, BlockReject::None},
    {"mixed_release_part_dropped", 1, true, 1600, 50000000, 50001200, BlockReject::CoinbaseWrongEmission},
};

}  // namespace

int main() {
  int failed = 0;

  if (release_fee(1, 1000000) != 800 || release_fee(1, 21084) != 16 || release_fee(1, 100000000) != 80000) {
    std::fprintf(stderr, "FAIL pinned release_fee values drifted\n");
    return 1;
  }

  Params p{F_FEE, FLOOR};
  StateTree st(32);
  Output spent{kInAmt, Pat(0xA0), Pat(0x11)};
  st.insert(spent.commit());
  Tx tx{{spent}, {Output{kOutAmt, Pat(0xC0), Pat(0xC1)}}};
  tx.fee_max = 1000;
  tx.expiry_height = 2000000;

  for (const auto& c : cases) {
    if (emission(c.height) != c.reward) {
      std::fprintf(stderr, "FAIL %s: emission mismatch\n", c.name);
      ++failed;
      continue;
    }
    FeeCtx fx{kBaseFee, c.height};
    std::vector<Tx> txs;
    if (c.with_tx)
      txs.push_back(tx);
    const BlockReject got = validate_block({MakeCoinbase(c.height, 0, c.coinbase_sum, 0x30)},
                                           txs,
                                           st,
                                           p,
                                           fx,
                                           nullptr,
                                           nullptr,
                                           c.release_fees);
    if (got != c.expect) {
      std::fprintf(stderr, "FAIL %s: got %d want %d\n", c.name, static_cast<int>(got), static_cast<int>(c.expect));
      ++failed;
    }
  }

  // Output count bounds: MAXCB (2) accepted, MAXCB + 1 (3) rejected even with exact emission sum.
  {
    FeeCtx fx{kBaseFee, 1};
    const uint64_t em = emission(1);
    const BlockReject r2 =
        validate_block({MakeCoinbase(1, 0, em / 2, 0x30), MakeCoinbase(1, 1, em - em / 2, 0x40)}, {}, st, p, fx);
    if (r2 != BlockReject::None) {
      std::fprintf(stderr, "FAIL two_output_coinbase: got %d want 0\n", static_cast<int>(r2));
      ++failed;
    }
    const BlockReject r3 = validate_block({MakeCoinbase(1, 0, em / 3, 0x30),
                                           MakeCoinbase(1, 1, em / 3, 0x40),
                                           MakeCoinbase(1, 2, em - 2 * (em / 3), 0x50)},
                                          {},
                                          st,
                                          p,
                                          fx);
    if (r3 != BlockReject::CoinbaseWrongEmission) {
      std::fprintf(stderr, "FAIL three_output_coinbase: got %d want CoinbaseWrongEmission\n", static_cast<int>(r3));
      ++failed;
    }
  }

  if (failed)
    return 1;
  std::printf("==== coinbase-value direct checks: PASS (%zu cases + output-count bounds) ====\n",
              sizeof(cases) / sizeof(cases[0]));
  return 0;
}
