// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Boundary tests for the block capacity class computed by the ledger ABI. A table of
// (coinbase, input, output, bridge lock, bridge register, matured, release) counts is checked
// against specie_block_segment_count, specie_block_load and specie_block_capacity_class. Cases
// sit on each class edge (128, 256, 512) and over the top class, where the block is invalid
// (0).
#include <consensus/block_shape.hpp>
#include <ledger/ledger_abi.h>
#include <tx/transaction.hpp>
#include <boost/test/unit_test.hpp>
#include <algorithm>
#include <cstdint>
#include <initializer_list>
#include <vector>

namespace {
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
    {"one_sig_over_top_invalid", 1, 513, 1, 0, 0, 0, 0, 0},
    {"removed_1024_class_invalid", 1, 1024, 1, 0, 0, 0, 0, 0},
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
    {"class512_seg_8c_over_top_invalid", 1, 1, 4094, 0, 0, 0, 0, 0},
    {"class512_seg_8c_plus_1_over_top_invalid", 1, 1, 4095, 0, 0, 0, 0, 0},
    {"class512_matured_over_top_invalid", 1, 1, 4093, 0, 0, 1, 0, 0},
    {"class512_release_over_top_invalid", 1, 1, 4093, 0, 0, 0, 1, 0},
};
}
BOOST_AUTO_TEST_SUITE(capacity_class)
BOOST_AUTO_TEST_CASE(boundaries_match_the_ledger_abi) {
  for (const auto& c : cases) {
    const uint64_t segs = c.cb + c.tin + c.tout + c.v2 + c.v3 + c.releases;
    const uint64_t fee_load = std::max(c.tin, (segs + 7) / 8);
    const uint64_t capacity_segs = segs + c.matured;
    const uint64_t capacity_load = std::max(c.tin, (capacity_segs + 8) / 8);
    uint64_t expected = 0;
    for (uint64_t cls : {128ULL, 256ULL, 512ULL})
      if (!expected && cls >= capacity_load)
        expected = cls;
    BOOST_CHECK_MESSAGE(expected == c.expected_class, c.name << ": test boundary class changed");
    BOOST_CHECK_MESSAGE(specie_block_segment_count(c.cb, c.tin, c.tout, c.v2, c.v3, c.releases) == segs,
                        c.name << ": segments");
    BOOST_CHECK_MESSAGE(specie_block_load(c.cb, c.tin, c.tout, c.v2, c.v3, c.releases) == fee_load,
                        c.name << ": fee load");
    BOOST_CHECK_MESSAGE(specie_block_capacity_class(c.cb, c.tin, c.tout, c.v2, c.v3, c.matured, c.releases) == expected,
                        c.name << ": capacity class");
  }
}
namespace {
specie::tx::SpecieTransaction ShapeTx(uint8_t version, size_t n_in, size_t n_out) {
  specie::tx::SpecieTransaction t;
  t.version = version;
  t.inputs.resize(n_in);
  t.outputs.resize(n_out);
  return t;
}
}

BOOST_AUTO_TEST_CASE(block_shape_tally_matches_hand_count) {
  const std::vector<specie::tx::SpecieTransaction> txs = {
      ShapeTx(1, 2, 3),
      ShapeTx(1, 1, 1),
      ShapeTx(2, 1, 1),
      ShapeTx(3, 1, 2),
      ShapeTx(1, 5, 1),
  };
  const auto s = specie::consensus::TallyTxShape(txs);
  BOOST_CHECK_EQUAL(s.inputs, 10u);
  BOOST_CHECK_EQUAL(s.outputs, 8u);
  BOOST_CHECK_EQUAL(s.locks, 1u);
  BOOST_CHECK_EQUAL(s.registers, 1u);
  // 14931 + 7423 + 7579 + 7727 + 36623
  BOOST_CHECK_EQUAL(s.vsize, 74283u);
  BOOST_CHECK_EQUAL(s.vsize,
                    specie_tx_vsize(1, 2, 3) + specie_tx_vsize(1, 1, 1) + specie_tx_vsize(2, 1, 1) +
                        specie_tx_vsize(3, 1, 2) + specie_tx_vsize(1, 5, 1));

  specie::consensus::TxShape inc;
  for (const auto& t : txs)
    specie::consensus::AddTxShape(inc, t);
  BOOST_CHECK_EQUAL(inc.inputs, s.inputs);
  BOOST_CHECK_EQUAL(inc.outputs, s.outputs);
  BOOST_CHECK_EQUAL(inc.locks, s.locks);
  BOOST_CHECK_EQUAL(inc.registers, s.registers);
  BOOST_CHECK_EQUAL(inc.vsize, s.vsize);

  BOOST_CHECK_EQUAL(specie::consensus::BlockCapacityClass(s, 1, 2, 1),
                    specie_block_capacity_class(1, 10, 8, 1, 1, 2, 1));
  BOOST_CHECK_EQUAL(specie::consensus::BlockLoad(s, 1, 1), specie_block_load(1, 10, 8, 1, 1, 1));
  // load = max(10 inputs, ceil(22 segments / 8)) = 10
  BOOST_CHECK_EQUAL(specie::consensus::BlockLoad(s, 1, 1), 10u);
  BOOST_CHECK_EQUAL(specie::consensus::BlockCapacityClass(s, 1, 2, 1), 128u);
  // 13 framing + 2 * 56 coinbase + 74283 + 152 release
  BOOST_CHECK_EQUAL(specie::consensus::BlockPayloadVbytes(s, 2, 1), 74560u);
  BOOST_CHECK_EQUAL(specie::consensus::BlockPayloadVbytes(s, 2, 1), specie_payload_vbytes(2, 74283, 1));

  BOOST_CHECK_EQUAL(specie::consensus::TallyTxShape({}).vsize, 0u);
}

// 1 coinbase output + 1 input + 6 outputs is 8 segments; the bridge tx's own segment makes 9,
// which tips the load from ceil(8 / 8) = 1 to ceil(9 / 8) = 2.
BOOST_AUTO_TEST_CASE(block_load_counts_the_bridge_tx_segment) {
  for (const uint8_t version : {uint8_t{2}, uint8_t{3}}) {
    BOOST_TEST_CONTEXT("version " << unsigned(version)) {
      const auto s = specie::consensus::TallyTxShape({ShapeTx(version, 1, 6)});
      BOOST_CHECK_EQUAL(specie::consensus::BlockLoad(s, 1, 0), 2u);
      const auto plain = specie::consensus::TallyTxShape({ShapeTx(1, 1, 6)});
      BOOST_CHECK_EQUAL(specie::consensus::BlockLoad(plain, 1, 0), 1u);
    }
  }
}
BOOST_AUTO_TEST_SUITE_END()
