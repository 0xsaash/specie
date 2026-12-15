// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests K, the per-block ceiling on bridge ops (locks, registrations and releases). A lock, a
// registration and a release all draw down one shared budget, so mixed blocks are counted
// across kinds. A per-kind implementation (bounding only the kind that carries a foreign
// proof) would pass per-kind tests but fails the mixed cases here. Also checks the pure
// structural rule that no ordinary tx may follow a bridge op. Not covered: the SubmitBlock
// receipt gate, which needs a fully signed valid block.
#include <consensus/bridge_op_ceiling.hpp>
#include <consensus/consensus_constants.h>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

using specie::tx::BlockBody;
using specie::tx::BlockRelease;
using specie::tx::SpecieTransaction;
using specie::tx::Word;
using specie::consensus::BridgeOpCeiling;
using specie::consensus::BridgeOpsInTx;
using specie::consensus::BridgeOpsWithinCeiling;
using specie::consensus::CountBridgeOps;
using specie::consensus::NoTxAfterBridgeOp;

namespace {

Word W(uint8_t seed) {
  Word w{};
  for (size_t i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(seed + i);
  return w;
}

SpecieTransaction Tx(uint8_t version) {
  SpecieTransaction t;
  t.version = version;
  t.inputs.push_back({1'000'000, W(0xA0), W(0xA1), {}});
  t.outputs.push_back({900'000, W(0xC0), W(0xC1)});
  return t;
}

BlockRelease Rel(uint8_t tag) {
  BlockRelease r;
  r.chain_id = W(tag);
  r.gross = 123'456;
  r.dest = W(static_cast<uint8_t>(tag + 1));
  r.nf = W(static_cast<uint8_t>(tag + 2));
  return r;
}

}

BOOST_AUTO_TEST_SUITE(bridge_op_ceiling)

BOOST_AUTO_TEST_CASE(only_bridge_versions_contribute_an_op) {
  BOOST_CHECK_EQUAL(BridgeOpsInTx(Tx(1)), 0u);
  BOOST_CHECK_EQUAL(BridgeOpsInTx(Tx(specie::consensus::TX_VERSION_BRIDGE_LOCK)), 1u);
  BOOST_CHECK_EQUAL(BridgeOpsInTx(Tx(specie::consensus::TX_VERSION_BRIDGE_REGISTER)), 1u);
}

BOOST_AUTO_TEST_CASE(a_block_with_no_bridge_op_counts_zero) {
  BlockBody bb;
  BOOST_CHECK_EQUAL(CountBridgeOps(bb), 0u);
  bb.coinbase.push_back({5000, W(0x11)});
  for (int i = 0; i < 5; ++i)
    bb.txs.push_back(Tx(1));
  BOOST_CHECK_EQUAL(CountBridgeOps(bb), 0u);
  BOOST_CHECK(BridgeOpsWithinCeiling(bb));
}

BOOST_AUTO_TEST_CASE(different_kinds_draw_down_one_shared_budget) {
  const uint64_t K = BridgeOpCeiling();
  BOOST_REQUIRE_EQUAL(K, 32u);

  const auto lock = Tx(specie::consensus::TX_VERSION_BRIDGE_LOCK);
  const auto reg = Tx(specie::consensus::TX_VERSION_BRIDGE_REGISTER);

  {
    BlockBody bb;
    for (uint64_t i = 0; i < K; ++i)
      bb.txs.push_back(lock);
    BOOST_CHECK_EQUAL(CountBridgeOps(bb), K);
    BOOST_CHECK(BridgeOpsWithinCeiling(bb));
    bb.txs.push_back(reg);
    BOOST_CHECK_EQUAL(CountBridgeOps(bb), K + 1);
    BOOST_CHECK_MESSAGE(!BridgeOpsWithinCeiling(bb), "K locks + 1 register exceeds shared budget K");
  }
  {
    BlockBody bb;
    for (uint64_t i = 0; i < K; ++i)
      bb.txs.push_back(lock);
    bb.releases.push_back(Rel(0x30));
    BOOST_CHECK_EQUAL(CountBridgeOps(bb), K + 1);
    BOOST_CHECK_MESSAGE(!BridgeOpsWithinCeiling(bb), "K locks + 1 release exceeds shared budget K");
  }
  {
    BlockBody bb;
    for (uint64_t i = 0; i < K; ++i)
      bb.txs.push_back(reg);
    bb.releases.push_back(Rel(0x30));
    BOOST_CHECK_EQUAL(CountBridgeOps(bb), K + 1);
    BOOST_CHECK_MESSAGE(!BridgeOpsWithinCeiling(bb), "K registers + 1 release exceeds shared budget K");
  }
}

BOOST_AUTO_TEST_CASE(two_of_one_kind_exceeds_the_ceiling) {
  const uint64_t K = BridgeOpCeiling();
  {
    BlockBody bb;
    for (uint64_t i = 0; i <= K; ++i)
      bb.txs.push_back(Tx(specie::consensus::TX_VERSION_BRIDGE_LOCK));
    BOOST_CHECK_EQUAL(CountBridgeOps(bb), K + 1);
    BOOST_CHECK(!BridgeOpsWithinCeiling(bb));
  }
  {
    BlockBody bb;
    for (uint64_t i = 0; i <= K; ++i)
      bb.txs.push_back(Tx(specie::consensus::TX_VERSION_BRIDGE_REGISTER));
    BOOST_CHECK_EQUAL(CountBridgeOps(bb), K + 1);
    BOOST_CHECK(!BridgeOpsWithinCeiling(bb));
  }
  {
    BlockBody bb;
    for (uint64_t i = 0; i <= K; ++i)
      bb.releases.push_back(Rel(static_cast<uint8_t>(0x30 + i)));
    BOOST_CHECK_EQUAL(CountBridgeOps(bb), K + 1);
    BOOST_CHECK(!BridgeOpsWithinCeiling(bb));
  }
}

BOOST_AUTO_TEST_CASE(the_ceiling_is_the_generated_constant) {
  BOOST_CHECK_EQUAL(BridgeOpCeiling(), static_cast<uint64_t>(specie::consensus::MAX_BRIDGE_PROOFS));
}

BOOST_AUTO_TEST_CASE(no_tx_after_bridge_op_position_rule) {
  const auto ord = Tx(1);
  const auto lock = Tx(specie::consensus::TX_VERSION_BRIDGE_LOCK);
  const auto reg = Tx(specie::consensus::TX_VERSION_BRIDGE_REGISTER);

  {
    BlockBody bb;
    BOOST_CHECK(NoTxAfterBridgeOp(bb));
  }
  {
    BlockBody bb;
    bb.txs = {ord, ord, ord};
    BOOST_CHECK(NoTxAfterBridgeOp(bb));
  }

  {
    BlockBody bb;
    bb.txs = {lock};
    BOOST_CHECK(NoTxAfterBridgeOp(bb));
  }
  {
    BlockBody bb;
    bb.txs = {reg};
    BOOST_CHECK(NoTxAfterBridgeOp(bb));
  }

  {
    BlockBody bb;
    bb.txs = {ord, ord, lock};
    BOOST_CHECK_MESSAGE(NoTxAfterBridgeOp(bb), "a lock LAST is legal");
  }
  {
    BlockBody bb;
    bb.txs = {ord, reg};
    BOOST_CHECK_MESSAGE(NoTxAfterBridgeOp(bb), "a register LAST is legal");
  }

  {
    BlockBody bb;
    bb.txs = {lock, ord};
    BOOST_CHECK_MESSAGE(!NoTxAfterBridgeOp(bb), "a lock FIRST (an ordinary tx follows it) is forbidden");
  }
  {
    BlockBody bb;
    bb.txs = {ord, lock, ord};
    BOOST_CHECK_MESSAGE(!NoTxAfterBridgeOp(bb), "a lock in the MIDDLE is forbidden");
  }
  {
    BlockBody bb;
    bb.txs = {reg, ord};
    BOOST_CHECK_MESSAGE(!NoTxAfterBridgeOp(bb), "a register FIRST is forbidden — the op-5 twin");
  }
  {
    BlockBody bb;
    bb.txs = {ord, reg, ord};
    BOOST_CHECK_MESSAGE(!NoTxAfterBridgeOp(bb), "a register in the MIDDLE is forbidden");
  }

  {
    BlockBody bb;
    bb.txs = {lock, ord};
    BOOST_CHECK(BridgeOpsWithinCeiling(bb));
    BOOST_CHECK(!NoTxAfterBridgeOp(bb));
  }
  {
    BlockBody bb;
    bb.txs = {ord};
    bb.releases.push_back(Rel(0x30));
    BOOST_CHECK_MESSAGE(NoTxAfterBridgeOp(bb), "a payload release is not a tx — it does not constrain tx position");
  }

  // At the ceiling: K bridge txs (locks and registers interleaved) after ordinary txs are legal; an
  // ordinary tx anywhere inside or after a long bridge run is not, even when the last tx is a bridge tx.
  const size_t K = static_cast<size_t>(specie::consensus::MAX_BRIDGE_PROOFS);
  {
    BlockBody bb;
    bb.txs = {ord, ord};
    for (size_t i = 0; i < K; ++i)
      bb.txs.push_back(i % 3 == 0 ? reg : lock);
    BOOST_CHECK_MESSAGE(NoTxAfterBridgeOp(bb), "K interleaved locks and registers after ordinary txs are legal");
    BOOST_CHECK(BridgeOpsWithinCeiling(bb));
  }
  {
    BlockBody bb;
    for (size_t i = 0; i < K / 2; ++i)
      bb.txs.push_back(lock);
    bb.txs.push_back(ord);
    for (size_t i = 0; i < K / 2 - 1; ++i)
      bb.txs.push_back(i % 2 ? reg : lock);
    BOOST_CHECK_MESSAGE(!NoTxAfterBridgeOp(bb), "an ordinary tx between two runs of bridge txs is forbidden");
  }
  {
    BlockBody bb;
    bb.txs = {ord};
    for (size_t i = 0; i < K - 1; ++i)
      bb.txs.push_back(lock);
    bb.txs.push_back(ord);
    BOOST_CHECK_MESSAGE(!NoTxAfterBridgeOp(bb), "an ordinary tx after K-1 locks is forbidden");
  }
  {
    BlockBody bb;
    for (size_t i = 0; i < K; ++i) {
      bb.txs.push_back(ord);
      bb.txs.push_back(lock);
    }
    BOOST_CHECK_MESSAGE(!NoTxAfterBridgeOp(bb), "alternating ordinary and bridge txs is forbidden");
  }
}

BOOST_AUTO_TEST_CASE(all_bridge_operation_counts_use_one_budget) {
  const uint64_t K = BridgeOpCeiling();
  BOOST_REQUIRE_EQUAL(K, 32u);
  unsigned accepted = 0, rejected = 0;
  for (uint64_t locks : {0ULL, 1ULL, 10ULL, 16ULL, 31ULL, 32ULL, 33ULL}) {
    for (uint64_t regs : {0ULL, 1ULL, 10ULL, 16ULL, 31ULL, 32ULL, 33ULL}) {
      for (uint64_t rels : {0ULL, 1ULL, 10ULL, 16ULL, 31ULL, 32ULL, 33ULL}) {
        BlockBody bb;
        bb.coinbase.push_back({5000, W(0x11)});
        for (uint64_t i = 0; i < locks; ++i)
          bb.txs.push_back(Tx(specie::consensus::TX_VERSION_BRIDGE_LOCK));
        for (uint64_t i = 0; i < regs; ++i)
          bb.txs.push_back(Tx(specie::consensus::TX_VERSION_BRIDGE_REGISTER));
        for (uint64_t i = 0; i < rels; ++i)
          bb.releases.push_back(Rel(static_cast<uint8_t>(0x40 + i)));

        const uint64_t total = locks + regs + rels;
        BOOST_CHECK_MESSAGE(CountBridgeOps(bb) == total,
                            "count mismatch: locks=" << locks << " registers=" << regs << " releases=" << rels);
        BOOST_CHECK_MESSAGE(BridgeOpsWithinCeiling(bb) == (total <= K),
                            "ceiling mismatch: locks=" << locks << " registers=" << regs << " releases=" << rels);
        (total <= K ? accepted : rejected)++;
      }
    }
  }
  BOOST_CHECK(accepted > 0 && rejected > 0);
}

BOOST_AUTO_TEST_SUITE_END()
