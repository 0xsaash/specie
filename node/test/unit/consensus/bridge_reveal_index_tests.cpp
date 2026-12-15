// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Regression test for the bridge release reveal format. For a bridge release (op 4) the op
// word folds the placement index into limbs 2 and 3 and the gross amount into limbs 4 and 5
// (16 bits each); for a lock (op 3) and a register (op 5) limbs 2..5 are zero. The bridge-op
// digest therefore binds index and gross for releases, so the membership reveal must publish
// both or a destination cannot rebuild the leaf. The test drives ComputeBridgeOpDigest and
// checks that index and gross are carried verbatim for releases, that each leaf reconstructs
// from [op_type, tx_index, index, gross, pair], that every 16-bit limb binds, and that a wrong
// index or gross is rejected. Locks and registers are index- and amount-independent (controls).
// JSON serialization of the getbridgemembership RPC is covered by bridge_mixed_matrix_test.

#include <chainstate/block_transition.hpp>
#include <chainstate/coinbase_ring.hpp>
#include <consensus/exec_root.hpp>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <vector>

using specie::tx::Word;
using specie::chainstate::TransitionOp;
using specie::chainstate::BridgeOpLeaf;
using specie::chainstate::ComputeBridgeOpDigest;

namespace {
Word Cw(uint8_t seed) {
  Word w{};
  w[0] = seed;
  return w;
}

specie_exec::W12 ReconstructOpWord(uint32_t op_type, uint32_t tx_index, uint32_t index, uint64_t gross) {
  specie_exec::W12 a{};
  a[0] = op_type;
  a[1] = tx_index;
  const bool is_release = op_type == specie_exec::OP_BRIDGE_RELEASE_INSERT;
  const uint32_t idx = is_release ? index : 0u;
  a[2] = idx & 0xFFFFu;
  a[3] = idx >> 16;
  if (is_release) {
    a[4] = static_cast<uint32_t>(gross & 0xFFFFu);
    a[5] = static_cast<uint32_t>((gross >> 16) & 0xFFFFu);
  }
  return a;
}
Word ReconstructLeaf(const BridgeOpLeaf& L, uint32_t index_override, uint64_t gross_override) {
  const specie_exec::W12 ow = ReconstructOpWord(L.op_type, L.tx_index, index_override, gross_override);
  const specie_exec::W12 leaf = specie_exec::h2(ow, specie::chainstate::WordToW12(L.pair.data()));
  Word w{};
  specie::chainstate::W12ToWord(leaf, w.data());
  return w;
}
}

BOOST_AUTO_TEST_SUITE(bridge_reveal_index)

BOOST_AUTO_TEST_CASE(release_index_is_revealed_and_binds_both_limbs) {
  const uint32_t BIG = 0x1ABCDu;
  // 0x3D090: low limb 0xD090, high limb 0x3, both nonzero.
  const uint64_t GROSS = 250000;
  const uint64_t LOCK_AMT = 777;

  std::vector<TransitionOp> ops;
  ops.push_back({specie_exec::OP_BRIDGE_RELEASE_INSERT, Cw(0x11), Cw(0x12), 1, BIG, GROSS});
  ops.push_back({specie_exec::OP_BRIDGE_LOCK_RESERVE, Cw(0x21), Cw(0x22), 2, BIG, LOCK_AMT});
  ops.push_back({specie_exec::OP_BRIDGE_REGISTER_INSERT, Cw(0x31), Cw(0x32), 3, BIG, LOCK_AMT});

  std::vector<BridgeOpLeaf> leaves;
  const Word digest = ComputeBridgeOpDigest(ops, &leaves);
  BOOST_REQUIRE_EQUAL(leaves.size(), 3u);

  BOOST_CHECK_EQUAL(leaves[0].index, BIG);
  BOOST_CHECK_EQUAL(leaves[1].index, 0u);
  BOOST_CHECK_EQUAL(leaves[2].index, 0u);
  BOOST_CHECK_EQUAL(leaves[0].gross, GROSS);
  BOOST_CHECK_EQUAL(leaves[1].gross, 0u);
  BOOST_CHECK_EQUAL(leaves[2].gross, 0u);

  specie_exec::W12 acc{};
  for (const auto& L : leaves) {
    BOOST_CHECK_MESSAGE(ReconstructLeaf(L, L.index, L.gross) == L.leaf,
                        "leaf (op_type " << L.op_type << ") must reconstruct from [op_type,tx_index,index,gross,pair]");
    acc = specie_exec::h2(acc, specie::chainstate::WordToW12(L.leaf.data()));
  }
  Word folded{};
  specie::chainstate::W12ToWord(acc, folded.data());
  BOOST_CHECK_MESSAGE(folded == digest, "folding the revealed leaves must reproduce the committed digest");

  const BridgeOpLeaf& rel = leaves[0];
  BOOST_REQUIRE_EQUAL(rel.op_type, specie_exec::OP_BRIDGE_RELEASE_INSERT);

  BOOST_CHECK_MESSAGE(
      ReconstructLeaf(rel, BIG & 0xFFFFu, GROSS) != rel.leaf,
      "the high 16-bit index limb (index>>16) must bind — a truncated index must not reconstruct the leaf");

  BOOST_CHECK_MESSAGE(ReconstructLeaf(rel, BIG + 1, GROSS) != rel.leaf,
                      "a wrong release index must not reconstruct the leaf");
  BOOST_CHECK_MESSAGE(ReconstructLeaf(rel, 0u, GROSS) != rel.leaf,
                      "index 0 (the old formula) must NOT reconstruct a nonzero-slot release");

  BOOST_CHECK_MESSAGE(ReconstructLeaf(rel, BIG, GROSS + 1) != rel.leaf,
                      "a wrong release gross must not reconstruct the leaf");
  BOOST_CHECK_MESSAGE(ReconstructLeaf(rel, BIG, GROSS & 0xFFFFu) != rel.leaf,
                      "the high 16-bit gross limb (limb 5) must bind");
  BOOST_CHECK_MESSAGE(ReconstructLeaf(rel, BIG, 0u) != rel.leaf, "gross 0 must not reconstruct a nonzero release");

  for (size_t i : {size_t{1}, size_t{2}}) {
    const BridgeOpLeaf& L = leaves[i];
    BOOST_CHECK_MESSAGE(ReconstructLeaf(L, BIG + 7777, 0u) == L.leaf,
                        "op-3/op-5 (op_type " << L.op_type
                                              << ") must bind neither index nor amount — reconstructs with "
                                                 "index and gross zeroed");
  }
}

BOOST_AUTO_TEST_SUITE_END()
