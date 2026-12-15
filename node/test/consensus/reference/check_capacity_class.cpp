// Boundary tests for block capacity-class selection in the C++ consensus implementation.
//
// Each case gives block shape counts (inputs, outputs, bridge txs, matured coins, releases) and the
// expected class (128, 256 or 512), or 0 when the block is invalid. The cases sit on each class
// boundary, including reclassing when segment counts or matured and release entries push a block
// into the next class, and rejection above the top class.
#include "ledger.hpp"
#include <algorithm>
#include <cstdint>
#include <cstdio>

using namespace specie_core;
struct Case {
  const char* name;
  uint64_t cb, tin, tout, v2, v3, matured, releases, expected_class;
};
static constexpr Case cases[] = {
    {"empty_coinbase_only", 1, 0, 0, 0, 0, 0, 0, 128},
    {"small_1tx", 1, 1, 1, 0, 0, 0, 0, 128},
    {"sig_heavy_32in_1out", 1, 32, 1, 0, 0, 0, 0, 128},
    {"class128_sig_boundary", 1, 128, 1, 0, 0, 0, 0, 128},
    {"class256_just_over_128", 1, 129, 1, 0, 0, 0, 0, 256},
    {"output_heavy_fanout", 1, 1, 1000, 0, 0, 0, 0, 128},
    {"v2_bridge_lock_tx", 1, 1, 0, 1, 0, 0, 0, 128},
    {"v3_bridge_register_tx", 1, 1, 1, 0, 1, 0, 0, 128},
    {"no_v3_at_8c_reclasses", 1, 1, 1022, 0, 0, 0, 0, 256},
    {"v3_register_tips_class", 1, 1, 1022, 0, 1, 0, 0, 256},
    {"top_512_sigs", 1, 512, 1, 0, 0, 0, 0, 512},
    {"over_top_513_sigs_invalid", 1, 513, 1, 0, 0, 0, 0, 0},
    {"1024_sigs_invalid", 1, 1024, 1, 0, 0, 0, 0, 0},
    {"over_top_sig_heavy", 1, 1984, 62, 0, 0, 0, 0, 0},
    {"class128_seg_fits_8c_minus_1", 1, 1, 1021, 0, 0, 0, 0, 128},
    {"class128_seg_8c_reclass_to_256", 1, 1, 1022, 0, 0, 0, 0, 256},
    {"class128_seg_8c_plus_1_reclass_to_256", 1, 1, 1023, 0, 0, 0, 0, 256},
    {"class128_matured_tips_to_256", 1, 1, 1021, 0, 0, 1, 0, 256},
    {"class128_release_tips_to_256", 1, 1, 1021, 0, 0, 0, 1, 256},
    {"class256_seg_fits_8c_minus_1", 1, 1, 2045, 0, 0, 0, 0, 256},
    {"class256_seg_8c_reclass_to_512", 1, 1, 2046, 0, 0, 0, 0, 512},
    {"class256_seg_8c_plus_1_reclass_to_512", 1, 1, 2047, 0, 0, 0, 0, 512},
    {"class256_matured_tips_to_512", 1, 1, 2045, 0, 0, 1, 0, 512},
    {"class256_release_tips_to_512", 1, 1, 2045, 0, 0, 0, 1, 512},
    {"class512_seg_fits_8c_minus_1", 1, 1, 4093, 0, 0, 0, 0, 512},
    {"class512_seg_8c_invalid", 1, 1, 4094, 0, 0, 0, 0, 0},
    {"class512_seg_8c_plus_1_invalid", 1, 1, 4095, 0, 0, 0, 0, 0},
    {"class512_matured_over_top_invalid", 1, 1, 4093, 0, 0, 1, 0, 0},
    {"class512_release_over_top_invalid", 1, 1, 4093, 0, 0, 0, 1, 0},
    {"segments8191_invalid", 1, 1, 8189, 0, 0, 0, 0, 0},
    {"oversized_matured_invalid", 1, 1, 8189, 0, 0, 1, 0, 0},
    {"oversized_release_invalid", 1, 1, 8189, 0, 0, 0, 1, 0},
    {"oversized_segments_invalid", 1, 1, 8190, 0, 0, 0, 0, 0},
};
int main() {
  int failed = 0;
  for (const auto& c : cases) {
    const uint64_t segs = c.cb + c.tin + c.tout + c.v2 + c.v3 + c.releases;
    const uint64_t fee_load = std::max(c.tin, (segs + 7) / 8);
    const uint64_t capacity_segs = segs + c.matured;
    const uint64_t capacity_load = std::max(c.tin, (capacity_segs + 8) / 8);
    uint64_t expected = 0;
    for (uint64_t cls : {128ULL, 256ULL, 512ULL})
      if (!expected && cls >= capacity_load)
        expected = cls;
    auto check = [&](const char* what, bool ok) {
      if (!ok) {
        std::fprintf(stderr, "FAIL %s: %s\n", c.name, what);
        ++failed;
      }
    };
    check("case class", expected == c.expected_class);
    check("fee segments", block_segment_count(c.cb, c.tin, c.tout, c.v2, c.v3, c.releases) == segs);
    check("fee load", block_load(c.cb, c.tin, c.tout, c.v2, c.v3, c.releases) == fee_load);
    check("capacity segments",
          block_capacity_segs(c.cb, c.tin, c.tout, c.v2, c.v3, c.matured, c.releases) == capacity_segs);
    check("capacity load",
          block_capacity_load(c.cb, c.tin, c.tout, c.v2, c.v3, c.matured, c.releases) == capacity_load);
    check("capacity class", block_capacity_class(capacity_load) == expected);
  }
  if (failed)
    return 1;
  std::printf("==== capacity-class direct checks: PASS (%zu cases) ====\n", sizeof(cases) / sizeof(cases[0]));
  return 0;
}
