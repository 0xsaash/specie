// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the canonical op order and tx_index produced by BuildBlockOps (block_transition.cpp).
// AssignPlacement maps equal-commitment inputs onto distinct live slots (def:placement P2).
// The op digest is bound to header.executionRoot, so the op table must be emitted in the
// boundary-aware canonical order (def:execroot): matured-coinbase inserts first, then each
// transaction in block order (its input deletes, then its output inserts, with bridge lock and
// register ops at their own transaction's position), with release ops carrying their own placement.
// Each op carries a tx_index. The order and indices are consensus.
// A dedicated test is needed because the template and connect sides both call BuildBlockOps, so an
// ordering bug would give matching but wrong roots on both sides. The tests also check the roots
// against the conformance execution vectors and the effects batch.

#include <chainstate/block_transition.hpp>
#include <ledger/coin_state.hpp>
#include <tx/transaction.hpp>
#include <consensus/consensus_constants.h>

#include <boost/test/unit_test.hpp>

#include <univalue.h>

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <sstream>
#include <vector>

using specie::chainstate::BuildBlockOps;
using specie::chainstate::TransitionOp;
using specie::chainstate::ComputeExecutionRoot;
using specie::tx::Word;

namespace {
Word W(uint8_t id) {
  Word w{};
  w[0] = id;
  return w;
}

specie::tx::TxInput In(uint8_t id) {
  specie::tx::TxInput x;
  x.amount = 1000 + id;
  x.owner = W(id);
  x.salt = W(0x80 + id);
  return x;
}
specie::tx::TxOutput Out(uint8_t id) {
  specie::tx::TxOutput x;
  x.amount = 500 + id;
  x.owner = W(0x40 + id);
  x.salt = W(0xC0 + id);
  return x;
}
}

BOOST_AUTO_TEST_SUITE(block_transition)

BOOST_AUTO_TEST_CASE(build_block_ops_canonical_order) {
  specie::tx::BlockBody bb;
  specie::tx::SpecieTransaction t1;
  t1.inputs = {In(1), In(2)};
  t1.outputs = {Out(1)};
  specie::tx::SpecieTransaction t2;
  t2.inputs = {In(3)};
  t2.outputs = {Out(2), Out(3)};
  bb.txs = {t1, t2};
  const std::vector<Word> matured = {W(0x10), W(0x11)};
  bb.matured_slots = {0, 1};

  std::vector<TransitionOp> ops;
  BOOST_REQUIRE(BuildBlockOps(matured, bb, specie::consensus::AGG_LAG + 1, ops));

  BOOST_REQUIRE_EQUAL(ops.size(), 8u);
  std::vector<uint32_t> types, txis;
  for (const auto& o : ops) {
    types.push_back(o.op_type);
    txis.push_back(o.tx_index);
  }
  const std::vector<uint32_t> expected_types{2, 2, 0, 0, 1, 0, 1, 1};
  const std::vector<uint32_t> expected_txis{0, 0, 1, 1, 1, 2, 2, 2};
  BOOST_CHECK_MESSAGE(
      types == expected_types,
      "op order must be matured(2) -> per-tx[deletes(0), outputs(1)]; a reorder is a consensus divergence");
  BOOST_CHECK_MESSAGE(txis == expected_txis,
                      "tx_index carry must be matured=0, then +1 per tx-start held across the tx's ops");

  size_t last2 = 0, first_txop = ops.size();
  for (size_t i = 0; i < ops.size(); ++i) {
    if (ops[i].op_type == 2)
      last2 = i;
    else
      first_txop = std::min(first_txop, i);
  }
  BOOST_CHECK_MESSAGE(last2 < first_txop, "all matured-coinbase inserts precede the per-tx ops");
}

BOOST_AUTO_TEST_CASE(build_block_ops_pairs_matured_slots_positionally_and_checks_count) {
  const uint64_t h = specie::consensus::AGG_LAG + 1;
  const std::vector<Word> two = {W(0x10), W(0x11)};
  auto body = [](std::vector<uint32_t> slots) {
    specie::tx::BlockBody bb;
    bb.matured_slots = std::move(slots);
    return bb;
  };

  {
    std::vector<TransitionOp> ops;
    BOOST_REQUIRE(BuildBlockOps(two, body({7, 3}), h, ops));
    BOOST_REQUIRE_EQUAL(ops.size(), 2u);
    BOOST_CHECK(ops[0].op_type == specie::consensus::OP_COINBASE_INSERT && ops[0].index == 7u);
    BOOST_CHECK(ops[1].op_type == specie::consensus::OP_COINBASE_INSERT && ops[1].index == 3u);
    BOOST_CHECK_MESSAGE(ops[0].commitment == two[0], "ops[0] carries matured[0]'s commitment");
    BOOST_CHECK_MESSAGE(ops[1].commitment == two[1], "ops[1] carries matured[1]'s commitment");
  }
  {
    std::vector<TransitionOp> ops;
    BOOST_CHECK_MESSAGE(!BuildBlockOps(two, body({7}), h, ops), "missing matured slot is rejected");
  }
  {
    std::vector<TransitionOp> ops;
    BOOST_CHECK_MESSAGE(!BuildBlockOps(two, body({7, 3, 5}), h, ops), "extra matured slot is rejected");
  }
  {
    std::vector<TransitionOp> ops;
    BOOST_CHECK(BuildBlockOps({W(0x10)}, body({4}), h, ops) && ops.size() == 1 && ops[0].index == 4u);
  }
  {
    std::vector<TransitionOp> ops;
    BOOST_CHECK(BuildBlockOps({}, body({}), h, ops) && ops.empty());
  }
  {
    std::vector<TransitionOp> ops;
    BOOST_CHECK_MESSAGE(!BuildBlockOps({}, body({7}), h, ops),
                        "empty matured_cb with spurious recorded matured slots must be rejected");
  }
  {
    const std::vector<Word> three = {W(0x10), W(0x11), W(0x12)};
    std::vector<TransitionOp> ops;
    BOOST_CHECK_MESSAGE(!BuildBlockOps(three, body({1, 2, 3}), h, ops),
                        "matured_cb count above MAXCB must be rejected");
  }
  {
    specie::tx::BlockBody bb = body({7, 3});
    specie::tx::SpecieTransaction lk;
    lk.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    lk.chain_id = W(0x33);
    lk.a_lock = 21000;
    lk.mint_selector = 1;
    lk.dest = W(0x90);
    lk.nonce = W(0x91);
    lk.inputs = {In(1)};
    lk.outputs = {Out(1)};
    bb.txs = {lk};
    std::vector<TransitionOp> full_ops, bridge_ops;
    BOOST_REQUIRE(BuildBlockOps(two, bb, h, full_ops));
    BOOST_REQUIRE(specie::chainstate::BuildBridgeOps(bb, h, bridge_ops));
    BOOST_CHECK(specie::chainstate::ComputeBridgeOpDigest(bridge_ops) ==
                specie::chainstate::ComputeBridgeOpDigest(full_ops));
  }
}

BOOST_AUTO_TEST_CASE(o15_same_matured_pairs_feed_execroot_placedblock_and_the_effects_roundtrip) {
  const uint64_t h = specie::consensus::AGG_LAG + 1;
  const std::vector<Word> matured = {W(0x10), W(0x11)};
  specie::tx::BlockBody bb;
  bb.matured_slots = {7, 3};
  specie::tx::SpecieTransaction t;
  t.inputs = {In(1)};
  t.outputs = {Out(1)};
  bb.txs = {t};

  std::vector<TransitionOp> ops;
  BOOST_REQUIRE(BuildBlockOps(matured, bb, h, ops));

  specie::ledger::PlacedBlock pblk;
  BOOST_REQUIRE(BuildPlacedBlock(ops, pblk));
  BOOST_REQUIRE_EQUAL(pblk.coinbase_matured.size(), 2u);
  BOOST_CHECK(pblk.coinbase_matured[0].first == matured[0] && pblk.coinbase_matured[0].second == 7u);
  BOOST_CHECK(pblk.coinbase_matured[1].first == matured[1] && pblk.coinbase_matured[1].second == 3u);

  const Word er = ComputeExecutionRoot(ops, h);
  {
    specie::tx::BlockBody bb_swap = bb;
    bb_swap.matured_slots = {3, 7};
    std::vector<TransitionOp> ops_swap;
    BOOST_REQUIRE(BuildBlockOps(matured, bb_swap, h, ops_swap));
    BOOST_CHECK_MESSAGE(ComputeExecutionRoot(ops_swap, h) != er, "exec-root folds the recorded matured SLOTS");
  }
  {
    const std::vector<Word> m_diff = {W(0x12), W(0x11)};
    std::vector<TransitionOp> ops_c;
    BOOST_REQUIRE(BuildBlockOps(m_diff, bb, h, ops_c));
    BOOST_CHECK_MESSAGE(ComputeExecutionRoot(ops_c, h) != er, "exec-root folds the matured COMMITMENTS");
  }

  std::vector<uint8_t> effects;
  SerializeEffects(ops, effects);
  constexpr size_t kOp = 1 + 48;
  BOOST_REQUIRE(effects.size() >= 4 + 2 * kOp);
  std::vector<Word> matured_cb(2);
  for (size_t j = 0; j < 2; ++j) {
    BOOST_REQUIRE_EQUAL(effects[4 + j * kOp], 0x00);
    std::copy_n(effects.data() + 4 + j * kOp + 1, 48, matured_cb[j].begin());
  }
  std::vector<TransitionOp> ops_rt;
  BOOST_REQUIRE(BuildBlockOps(matured_cb, bb, h, ops_rt));
  specie::ledger::PlacedBlock pblk_rt;
  BOOST_REQUIRE(BuildPlacedBlock(ops_rt, pblk_rt));
  BOOST_CHECK_MESSAGE(
      pblk_rt.coinbase_matured == pblk.coinbase_matured,
      "block_commit's effects-reconstructed matured_cb reproduces the SAME (commitment, slot) pairs the "
      "ring-derived side built — exec-root and state application consume identical inputs");
  BOOST_CHECK_MESSAGE(
      ComputeExecutionRoot(ops_rt, h) == er,
      "and the execution root over the reconstructed ops equals the original — one source, no divergence");
}

BOOST_AUTO_TEST_CASE(execution_root_is_order_sensitive) {
  specie::tx::BlockBody bb;
  specie::tx::SpecieTransaction t;
  t.inputs = {In(5)};
  t.outputs = {Out(5)};
  bb.txs = {t};
  const std::vector<Word> matured = {W(0x20)};
  bb.matured_slots = {0};

  std::vector<TransitionOp> ops;
  BOOST_REQUIRE(BuildBlockOps(matured, bb, specie::consensus::AGG_LAG + 1, ops));
  BOOST_REQUIRE_GE(ops.size(), 2u);

  const Word canonical = ComputeExecutionRoot(ops, specie::consensus::AGG_LAG + 1);

  std::vector<TransitionOp> reordered = ops;
  std::swap(reordered.front(), reordered.back());
  const Word permuted = ComputeExecutionRoot(reordered, specie::consensus::AGG_LAG + 1);

  BOOST_CHECK_MESSAGE(canonical != permuted,
                      "executionRoot is order-sensitive: reordering the op table must change the root");
}

BOOST_AUTO_TEST_CASE(boundary_aware_execution_root_closes_p1_merged_attack) {
  specie::tx::BlockBody bb_merged;
  {
    specie::tx::SpecieTransaction m;
    m.inputs = {In(1), In(2)};
    m.outputs = {Out(1)};
    bb_merged.txs = {m};
  }

  specie::tx::BlockBody bb_split;
  {
    specie::tx::SpecieTransaction a;
    a.inputs = {In(1)};
    specie::tx::SpecieTransaction b;
    b.inputs = {In(2)};
    b.outputs = {Out(1)};
    bb_split.txs = {a, b};
  }

  const std::vector<Word> matured;
  std::vector<TransitionOp> ops_m, ops_s;
  BOOST_REQUIRE(BuildBlockOps(matured, bb_merged, specie::consensus::AGG_LAG + 1, ops_m));
  BOOST_REQUIRE(BuildBlockOps(matured, bb_split, specie::consensus::AGG_LAG + 1, ops_s));

  BOOST_REQUIRE_EQUAL(ops_m.size(), ops_s.size());
  bool types_and_commitments_identical = true, tx_index_differs = false;
  for (size_t i = 0; i < ops_m.size(); ++i) {
    if (ops_m[i].op_type != ops_s[i].op_type || ops_m[i].commitment != ops_s[i].commitment)
      types_and_commitments_identical = false;
    if (ops_m[i].tx_index != ops_s[i].tx_index)
      tx_index_differs = true;
  }
  BOOST_CHECK_MESSAGE(types_and_commitments_identical,
                      "merged and [A,B] decode to the SAME op sequence — the discriminator can ONLY be tx_index");
  BOOST_CHECK_MESSAGE(tx_index_differs, "the boundary the attack exploits: tx_index diverges (1,1,1 vs 1,2,2)");

  BOOST_CHECK_MESSAGE(ComputeExecutionRoot(ops_m, specie::consensus::AGG_LAG + 1) !=
                          ComputeExecutionRoot(ops_s, specie::consensus::AGG_LAG + 1),
                      "CLOSED: merged vs [A,B] executionRoots must differ (a boundary-free leaf folds them equal)");
}

// spec: def:execroot
BOOST_AUTO_TEST_CASE(tx_sourced_bridge_op_is_interleaved_at_its_own_tx_index) {
  specie::tx::BlockBody bb;
  specie::tx::SpecieTransaction t1;
  t1.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
  t1.inputs = {In(1)};
  t1.outputs = {Out(1)};
  t1.a_lock = 300;
  t1.mint_selector = 7;
  t1.dest = W(0x71);
  t1.nonce = W(0x72);
  specie::tx::SpecieTransaction t2;
  t2.inputs = {In(2)};
  t2.outputs = {Out(2)};
  bb.txs = {t1, t2};
  const std::vector<Word> matured;

  std::vector<TransitionOp> ops;
  BOOST_REQUIRE(BuildBlockOps(matured, bb, specie::consensus::AGG_LAG + 1, ops));

  BOOST_REQUIRE_EQUAL(ops.size(), 5u);
  int lock_count = 0;
  size_t lock_pos = 0;
  for (size_t i = 0; i < ops.size(); ++i)
    if (ops[i].op_type == 3u) {
      ++lock_count;
      lock_pos = i;
    }
  BOOST_REQUIRE_EQUAL(lock_count, 1);

  BOOST_CHECK_MESSAGE(lock_pos == 2u,
                      "the lock is folded at its own tx's position (immediately after tx1's outputs), NOT trailing — a "
                      "trailing builder puts it at index 4");
  BOOST_CHECK_MESSAGE(
      ops[lock_pos].tx_index == 1u,
      "the lock shares its OWN tx's index (1), NOT the final tx count N (2) — the discriminator this case exists for");
  BOOST_CHECK(ops[3].op_type == 0u && ops[3].tx_index == 2u);
  BOOST_CHECK(ops[4].op_type == 1u && ops[4].tx_index == 2u);
}

BOOST_AUTO_TEST_CASE(tx_sourced_register_is_interleaved_at_its_own_tx_index) {
  specie::tx::BlockBody bb;
  specie::tx::SpecieTransaction t1;
  t1.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
  t1.inputs = {In(1)};
  t1.outputs = {Out(1)};
  specie::tx::SpecieTransaction t2;
  t2.inputs = {In(2)};
  t2.outputs = {Out(2)};
  bb.txs = {t1, t2};

  std::vector<TransitionOp> ops;
  BOOST_REQUIRE(BuildBlockOps({}, bb, specie::consensus::AGG_LAG + 1, ops));
  BOOST_REQUIRE_EQUAL(ops.size(), 5u);

  BOOST_CHECK_MESSAGE(ops[2].op_type == 5u, "the op-5 register sits at its own tx's position");
  BOOST_CHECK_EQUAL(ops[2].tx_index, 1u);
  const Word cid = specie::tx::RegParamsChainId(t1.reg_params);
  BOOST_CHECK_MESSAGE(ops[2].commitment == cid && ops[2].mint_commitment == cid,
                      "op-5's leaf wraps h2(chain_id, chain_id) — both pair halves are the chain_id");
}

BOOST_AUTO_TEST_CASE(a_last_position_bridge_tx_cannot_distinguish_the_orders) {
  specie::tx::BlockBody bb;
  specie::tx::SpecieTransaction t1;
  t1.inputs = {In(1)};
  t1.outputs = {Out(1)};
  specie::tx::SpecieTransaction t2;
  t2.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
  t2.inputs = {In(2)};
  t2.outputs = {Out(2)};
  t2.a_lock = 300;
  t2.mint_selector = 7;
  t2.dest = W(0x71);
  t2.nonce = W(0x72);
  bb.txs = {t1, t2};

  std::vector<TransitionOp> ops;
  BOOST_REQUIRE(BuildBlockOps({}, bb, specie::consensus::AGG_LAG + 1, ops));
  BOOST_CHECK_MESSAGE(ops.back().op_type == 3u && ops.back().tx_index == 2u,
                      "with the bridge tx last, interleaved and trailing agree — both put the lock at the end with "
                      "tx_index = N = 2. This is why the single-tx fixtures stayed green through the fork.");
}

BOOST_AUTO_TEST_CASE(build_block_ops_zeroes_placement_for_bridge_lock_and_register) {
  specie::tx::BlockBody bb;
  specie::tx::SpecieTransaction lk;
  lk.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
  lk.inputs = {In(1)};
  lk.outputs = {Out(1)};
  lk.a_lock = 300;
  lk.mint_selector = 7;
  lk.dest = W(0x71);
  lk.nonce = W(0x72);
  specie::tx::SpecieTransaction rg;
  rg.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
  rg.inputs = {In(2)};
  rg.outputs = {Out(2)};
  bb.txs = {lk, rg};

  std::vector<TransitionOp> ops;
  BOOST_REQUIRE(BuildBlockOps({}, bb, specie::consensus::AGG_LAG + 1, ops));
  int locks = 0, regs = 0;
  for (const auto& o : ops) {
    if (o.op_type == specie::consensus::OP_BRIDGE_LOCK_RESERVE) {
      ++locks;
      BOOST_CHECK_MESSAGE(o.index == 0u, "op-3 lock carries ZERO placement");
    }
    if (o.op_type == specie::consensus::OP_BRIDGE_REGISTER) {
      ++regs;
      BOOST_CHECK_MESSAGE(o.index == 0u, "op-5 register carries ZERO placement");
    }
  }
  BOOST_CHECK(locks == 1 && regs == 1);
}

BOOST_AUTO_TEST_CASE(exec_root_folds_state_op_placement_and_ignores_bridge_placement) {
  const uint64_t h = specie::consensus::AGG_LAG + 1;
  auto mk = [](uint32_t op, Word c, Word m, uint32_t txi, uint32_t idx) {
    TransitionOp o{};
    o.op_type = op;
    o.commitment = c;
    o.mint_commitment = m;
    o.tx_index = txi;
    o.index = idx;
    return o;
  };
  const std::vector<TransitionOp> ops = {
      mk(specie::consensus::OP_INPUT_DELETE, W(0x11), {}, 1, 5),
      mk(specie::consensus::OP_OUTPUT_INSERT, W(0x22), {}, 1, 9),
      mk(specie::consensus::OP_BRIDGE_RELEASE, W(0x33), W(0x44), 1, 11),
  };
  const Word er = ComputeExecutionRoot(ops, h);
  {
    auto v = ops;
    v[0].index = 6;
    BOOST_CHECK_MESSAGE(ComputeExecutionRoot(v, h) != er, "exec-root folds the INPUT-delete slot");
  }
  {
    auto v = ops;
    v[1].index = 10;
    BOOST_CHECK_MESSAGE(ComputeExecutionRoot(v, h) != er, "exec-root folds the OUTPUT-insert slot");
  }
  {
    auto v = ops;
    v[2].index = 12;
    BOOST_CHECK_MESSAGE(ComputeExecutionRoot(v, h) != er, "exec-root folds the RELEASE slot");
  }

  {
    const std::vector<TransitionOp> lk = {mk(specie::consensus::OP_BRIDGE_LOCK_RESERVE, W(0x55), W(0x66), 1, 0)};
    auto v = lk;
    v[0].index = 99;
    BOOST_CHECK_MESSAGE(ComputeExecutionRoot(v, h) == ComputeExecutionRoot(lk, h),
                        "op-3 lock slot is zeroed — not folded into execRoot");
  }
  {
    const std::vector<TransitionOp> rg = {mk(specie::consensus::OP_BRIDGE_REGISTER, W(0x77), W(0x77), 1, 0)};
    auto v = rg;
    v[0].index = 99;
    BOOST_CHECK_MESSAGE(ComputeExecutionRoot(v, h) == ComputeExecutionRoot(rg, h),
                        "op-5 register slot is zeroed — not folded into execRoot");
  }
}

BOOST_AUTO_TEST_CASE(build_block_ops_sequence_matches_the_conformance_vector) {
  std::ifstream f("conformance/execution_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/execution_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE(j.read(ss.str()));
  BOOST_REQUIRE_MESSAGE(j.exists("bridge_lock_multitx_block"), "regenerate execution_kats.json ");
  const UniValue& kops = j["bridge_lock_multitx_block"]["ops"];

  specie::tx::BlockBody bb;
  specie::tx::SpecieTransaction t1;
  t1.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
  t1.inputs = {In(1)};
  t1.outputs = {Out(1)};
  t1.a_lock = 300;
  t1.mint_selector = 7;
  t1.dest = W(0x71);
  t1.nonce = W(0x72);
  specie::tx::SpecieTransaction t2;
  t2.inputs = {In(2)};
  t2.outputs = {Out(2)};
  bb.txs = {t1, t2};

  std::vector<TransitionOp> ops;
  BOOST_REQUIRE(BuildBlockOps({}, bb, specie::consensus::AGG_LAG + 1, ops));
  BOOST_REQUIRE_EQUAL(ops.size(), kops.size());
  for (size_t i = 0; i < ops.size(); ++i) {
    BOOST_CHECK_MESSAGE(ops[i].op_type == (uint32_t)kops[i]["op_type"].getInt<int>(),
                        "op[" << i << "] op_type must match the conformance sequence");
    BOOST_CHECK_MESSAGE(ops[i].tx_index == (uint32_t)kops[i]["tx_index"].getInt<int>(),
                        "op[" << i << "] tx_index must match the conformance sequence");
  }
}

BOOST_AUTO_TEST_CASE(a_release_is_an_smt_insert_and_reaches_the_effects_batch) {
  specie::tx::BlockBody bb;
  specie::tx::SpecieTransaction t;
  t.inputs = {In(1)};
  t.outputs = {Out(1)};
  bb.txs = {t};
  specie::tx::BlockRelease r;
  r.chain_id = W(0x30);
  r.gross = 100'000;
  r.dest = W(0x31);
  r.nf = W(0x32);
  bb.releases.push_back(r);

  std::vector<TransitionOp> ops;
  BOOST_REQUIRE(BuildBlockOps({}, bb, specie::consensus::AGG_LAG + 1, ops));

  BOOST_REQUIRE_EQUAL(ops.size(), 3u);
  BOOST_CHECK_MESSAGE(ops.back().op_type == 4u, "the release trails every tx-sourced op");
  BOOST_CHECK_EQUAL(ops.back().tx_index, 1u);

  std::vector<uint8_t> fx;
  specie::chainstate::SerializeEffects(ops, fx);
  const uint32_t n = static_cast<uint32_t>(fx[0]) | (static_cast<uint32_t>(fx[1]) << 8) |
                     (static_cast<uint32_t>(fx[2]) << 16) | (static_cast<uint32_t>(fx[3]) << 24);
  BOOST_CHECK_MESSAGE(n == 3u, "the released coin is one of the block's SMT effects, not a registry-only op");
  const size_t rec = 4 + 2 * (1 + 48);
  BOOST_REQUIRE(fx.size() >= rec + 49);
  BOOST_CHECK_MESSAGE(fx[rec] == 0x00,
                      "a release INSERTS; encoding it as a delete would remove a coin that never existed");
  specie::tx::Word coin{};
  std::copy(fx.begin() + rec + 1, fx.begin() + rec + 49, coin.begin());
  BOOST_CHECK_MESSAGE(
      coin == ops.back().commitment,
      "the inserted commitment IS the op-4 leaf's coin — if the two ever differ, stateRoot and executionRoot "
      "commit to different coins for the same release");

  specie::tx::BlockBody with_lock = bb;
  with_lock.txs[0].version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
  with_lock.txs[0].a_lock = 300;
  with_lock.txs[0].mint_selector = 7;
  with_lock.txs[0].dest = W(0x71);
  with_lock.txs[0].nonce = W(0x72);
  std::vector<TransitionOp> ops2;
  BOOST_REQUIRE(BuildBlockOps({}, with_lock, specie::consensus::AGG_LAG + 1, ops2));
  std::vector<uint8_t> fx2;
  specie::chainstate::SerializeEffects(ops2, fx2);
  const uint32_t n2 = static_cast<uint32_t>(fx2[0]) | (static_cast<uint32_t>(fx2[1]) << 8);
  BOOST_CHECK_MESSAGE(n2 == 3u, "adding an op-3 lock adds an op-STREAM entry but NOT an effect");
}

// The documented canonical order at the bridge-op ceiling: two ordinary txs, then 20 bridge txs
// (registers and locks on three chains, each with its own inputs and outputs), then 12 releases,
// 32 bridge ops in all. Every op must sit at its documented position with its own tx_index: each
// tx's deletes, then its inserts, then its lock or register op, under that tx's 1-based index; then
// every release, in body order, with tx_index equal to the tx count. Only deletes, inserts and releases are coin-state effects.
// One matured coinbase leads the stream at tx_index 0.
BOOST_AUTO_TEST_CASE(the_canonical_order_holds_at_k_bridge_ops) {
  using specie::consensus::MAX_BRIDGE_PROOFS;
  specie::tx::BlockBody bb;
  const std::vector<Word> matured = {W(0x1F)};
  bb.matured_slots = {42};
  {
    specie::tx::SpecieTransaction t0;
    t0.inputs = {In(1), In(2)};
    t0.outputs = {Out(1)};
    specie::tx::SpecieTransaction t1;
    t1.inputs = {In(3)};
    t1.outputs = {Out(2), Out(3)};
    bb.txs = {t0, t1};
  }
  size_t n_bridge_tx = 0;
  for (uint8_t i = 0; i < 20; ++i) {
    specie::tx::SpecieTransaction t;
    t.inputs = {In(static_cast<uint8_t>(10 + i))};
    t.outputs = {Out(static_cast<uint8_t>(10 + i))};
    if (i % 5 == 0) {
      t.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
      t.reg_params.anchor_genesis = W(0x90);
      t.reg_params.burn_contract = W(static_cast<uint8_t>(0x50 + i));
      t.reg_params.envelope_version = 1;
    } else {
      t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
      t.chain_id = W(static_cast<uint8_t>(0x30 + i % 3));
      t.a_lock = 300 + i;
      t.mint_selector = 7;
      t.dest = W(0x71);
      t.nonce = W(static_cast<uint8_t>(0x60 + i));
    }
    bb.txs.push_back(t);
    ++n_bridge_tx;
  }
  for (uint8_t i = 0; i < 12; ++i) {
    specie::tx::BlockRelease r;
    r.chain_id = W(static_cast<uint8_t>(0x30 + i % 3));
    r.gross = 100'000 + i;
    r.dest = W(static_cast<uint8_t>(0xA0 + i));
    r.nf = W(static_cast<uint8_t>(0xB0 + i));
    bb.releases.push_back(r);
  }
  BOOST_REQUIRE_EQUAL(n_bridge_tx + bb.releases.size(), static_cast<size_t>(MAX_BRIDGE_PROOFS));

  std::vector<std::pair<uint32_t, uint32_t>> want;
  want.push_back({2u, 0u});
  size_t effects = 1;
  for (uint32_t k0 = 0; k0 < bb.txs.size(); ++k0) {
    const auto& t = bb.txs[k0];
    const uint32_t ti = k0 + 1;  // tx_index 0 belongs to the matured coinbase inserts
    for (size_t k = 0; k < t.inputs.size(); ++k)
      want.push_back({0u, ti});
    for (size_t k = 0; k < t.outputs.size(); ++k)
      want.push_back({1u, ti});
    effects += t.inputs.size() + t.outputs.size();
    if (t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK)
      want.push_back({3u, ti});
    else if (t.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER)
      want.push_back({5u, ti});
  }
  const uint32_t n_tx = static_cast<uint32_t>(bb.txs.size());
  for (size_t k = 0; k < bb.releases.size(); ++k)
    want.push_back({4u, n_tx});
  effects += bb.releases.size();

  std::vector<TransitionOp> ops;
  BOOST_REQUIRE(BuildBlockOps(matured, bb, specie::consensus::AGG_LAG + 1, ops));
  BOOST_REQUIRE_EQUAL(ops.size(), want.size());
  BOOST_CHECK(ops[0].commitment == matured[0] && ops[0].index == 42u);
  size_t rel_seen = 0;
  for (size_t i = 0; i < ops.size(); ++i) {
    BOOST_CHECK_MESSAGE(ops[i].op_type == want[i].first && ops[i].tx_index == want[i].second,
                        "op " << i << " is (" << ops[i].op_type << ", tx " << ops[i].tx_index << "), want ("
                              << want[i].first << ", tx " << want[i].second << ")");
    if (ops[i].op_type == 4u) {
      BOOST_CHECK_MESSAGE(ops[i].amount == bb.releases[rel_seen].gross,
                          "release op " << rel_seen << " is the body's release " << rel_seen);
      ++rel_seen;
    }
  }
  BOOST_CHECK_EQUAL(rel_seen, bb.releases.size());

  std::vector<uint8_t> fx;
  specie::chainstate::SerializeEffects(ops, fx);
  const uint32_t n = static_cast<uint32_t>(fx[0]) | (static_cast<uint32_t>(fx[1]) << 8) |
                     (static_cast<uint32_t>(fx[2]) << 16) | (static_cast<uint32_t>(fx[3]) << 24);
  BOOST_CHECK_EQUAL(n, effects);
}

namespace {
specie::tx::BlockRelease Rel(uint8_t id, uint64_t gross) {
  specie::tx::BlockRelease r;
  r.chain_id = W(0x30);
  r.gross = gross;
  r.dest = W(static_cast<uint8_t>(0xA0 + id));
  r.nf = W(static_cast<uint8_t>(0xB0 + id));
  r.index = 20u + id;
  return r;
}

uint32_t EffectCount(const std::vector<uint8_t>& fx) {
  BOOST_REQUIRE(fx.size() >= 4);
  return static_cast<uint32_t>(fx[0]) | (static_cast<uint32_t>(fx[1]) << 8) | (static_cast<uint32_t>(fx[2]) << 16) |
         (static_cast<uint32_t>(fx[3]) << 24);
}

// Minimal parseable body: one coinbase output, no txs, the given releases under one witness batch.
std::vector<uint8_t> ReleaseOnlyBody(const std::vector<specie::tx::BlockRelease>& rels) {
  specie::tx::BlockBody bb;
  specie::tx::CoinbaseOutput cb;
  cb.amount = 1;
  cb.owner = W(0x01);
  bb.coinbase = {cb};
  bb.releases = rels;
  specie::tx::ReleaseWitness w;
  w.b_cnt = static_cast<uint32_t>(rels.size());
  bb.witnesses = {w};
  return specie::tx::SerializeBlockBody(bb);
}
}

// spec: def:execroot
// No txs: the tx count is 0, so releases take tx_index 0, the same as the matured coinbase.
BOOST_AUTO_TEST_CASE(a_release_only_block_puts_releases_at_tx_index_zero) {
  specie::tx::BlockBody bb;
  const std::vector<Word> matured = {W(0x1E)};
  bb.matured_slots = {5};
  bb.releases = {Rel(0, 100'000), Rel(1, 200'000)};

  std::vector<TransitionOp> ops;
  BOOST_REQUIRE(BuildBlockOps(matured, bb, specie::consensus::AGG_LAG + 1, ops));
  BOOST_REQUIRE_EQUAL(ops.size(), 3u);
  BOOST_CHECK(ops[0].op_type == 2u && ops[0].tx_index == 0u && ops[0].index == 5u);
  BOOST_CHECK(ops[1].op_type == 4u && ops[1].tx_index == 0u);
  BOOST_CHECK(ops[2].op_type == 4u && ops[2].tx_index == 0u);
  BOOST_CHECK_EQUAL(ops[1].amount, 100'000u);
  BOOST_CHECK_EQUAL(ops[2].amount, 200'000u);
  BOOST_CHECK_EQUAL(ops[1].index, 20u);
  BOOST_CHECK_EQUAL(ops[2].index, 21u);

  std::vector<uint8_t> fx;
  specie::chainstate::SerializeEffects(ops, fx);
  BOOST_CHECK_EQUAL(EffectCount(fx), 3u);
}

// spec: rule:releaseheight
// Post-ramp, a release with net below FLOOR or gross above MAX_RELEASE_AMOUNT fails the op build.
// At height <= AGG_LAG the release is dropped before the gate, so the same body still builds.
BOOST_AUTO_TEST_CASE(the_release_gate_runs_only_post_ramp) {
  const uint64_t post = specie::consensus::AGG_LAG + 1;
  const uint64_t ramp = specie::consensus::AGG_LAG;
  const uint64_t below_floor = 1;
  const uint64_t above_max = static_cast<uint64_t>(specie::consensus::MAX_RELEASE_AMOUNT_UNITS) + 1;
  static_assert(static_cast<uint64_t>(specie::consensus::MAX_RELEASE_AMOUNT_UNITS) + 1 <= specie::tx::A_MAX);

  auto body = [](uint64_t gross) {
    specie::tx::BlockBody bb;
    bb.releases = {Rel(0, gross)};
    return bb;
  };
  {
    std::vector<TransitionOp> ops;
    BOOST_REQUIRE_MESSAGE(BuildBlockOps({}, body(100'000), post, ops), "control: an in-range release builds");
    BOOST_CHECK_EQUAL(ops.size(), 1u);
  }
  for (uint64_t g : {below_floor, above_max}) {
    std::vector<TransitionOp> ops;
    BOOST_CHECK_MESSAGE(!BuildBlockOps({}, body(g), post, ops), "post-ramp gross " << g << " must fail the gate");
    std::vector<TransitionOp> ramp_ops;
    BOOST_CHECK_MESSAGE(BuildBlockOps({}, body(g), ramp, ramp_ops) && ramp_ops.empty(),
                        "ramp gross " << g << " skips the gate and drops the release");
  }

  // The body parser already rejects gross above MAX_RELEASE_AMOUNT, so only the floor reaches
  // the gate through BridgeOpDigestFromBody.
  {
    Word d{};
    BOOST_REQUIRE_MESSAGE(specie::chainstate::BridgeOpDigestFromBody(ReleaseOnlyBody({Rel(0, 100'000)}), post, d),
                          "control: the serialized release-only body parses and builds");
    BOOST_CHECK(!(d == Word{}));
  }
  {
    const auto bytes = ReleaseOnlyBody({Rel(0, below_floor)});
    Word d{};
    BOOST_CHECK_MESSAGE(!specie::chainstate::BridgeOpDigestFromBody(bytes, post, d),
                        "post-ramp below-floor release fails");
    Word r{};
    r[0] = 0xFF;
    BOOST_CHECK_MESSAGE(specie::chainstate::BridgeOpDigestFromBody(bytes, ramp, r) && r == Word{},
                        "ramp below-floor release builds with a ZERO bridge digest");
  }
  {
    Word d{};
    BOOST_CHECK(!specie::chainstate::BridgeOpDigestFromBody(ReleaseOnlyBody({Rel(0, above_max)}), post, d));
  }
}

BOOST_AUTO_TEST_CASE(a_ramp_release_is_stripped_from_the_op_stream) {
  specie::tx::BlockBody bb;
  specie::tx::SpecieTransaction t;
  t.inputs = {In(1)};
  t.outputs = {Out(1)};
  bb.txs = {t};
  specie::tx::BlockRelease r;
  r.chain_id = W(0x30);
  r.gross = 100'000;
  r.dest = W(0x31);
  r.nf = W(0x32);
  bb.releases.push_back(r);

  std::vector<TransitionOp> post;
  BOOST_REQUIRE(BuildBlockOps({}, bb, specie::consensus::AGG_LAG + 1, post));
  Word released{};
  bool post_has_op4 = false;
  for (const auto& o : post)
    if (o.op_type == 4u) {
      post_has_op4 = true;
      released = o.commitment;
    }
  BOOST_REQUIRE_MESSAGE(post_has_op4, "post-ramp control: the release must be a real op-4");
  const Word post_bd = specie::chainstate::ComputeBridgeOpDigest(post);
  BOOST_REQUIRE_MESSAGE(!(post_bd == Word{}), "post-ramp control: a real release folds a non-ZERO bridge digest");

  for (uint64_t h = 1; h <= static_cast<uint64_t>(specie::consensus::AGG_LAG); ++h) {
    std::vector<TransitionOp> ramp;
    BOOST_REQUIRE(BuildBlockOps({}, bb, h, ramp));

    const bool has_op4 = std::any_of(ramp.begin(), ramp.end(), [](const TransitionOp& o) { return o.op_type == 4u; });
    BOOST_CHECK_MESSAGE(!has_op4, "ramp height " << h << ": op-4 must be stripped (it mints nothing below AGG_LAG)");

    std::vector<uint8_t> fx;
    specie::chainstate::SerializeEffects(ramp, fx);
    const uint32_t n = static_cast<uint32_t>(fx[0]) | (static_cast<uint32_t>(fx[1]) << 8) |
                       (static_cast<uint32_t>(fx[2]) << 16) | (static_cast<uint32_t>(fx[3]) << 24);
    BOOST_CHECK_MESSAGE(n == 2u,
                        "ramp height " << h << ": the released coin must NOT be an SMT effect (got " << n << ")");
    for (size_t off = 4; off + 49 <= fx.size(); off += 49) {
      Word c{};
      std::copy(fx.begin() + off + 1, fx.begin() + off + 49, c.begin());
      BOOST_CHECK_MESSAGE(!(c == released), "ramp height " << h << ": the released coin is LIVE in S — unbacked mint");
    }

    const Word bd = specie::chainstate::ComputeBridgeOpDigest(ramp);
    BOOST_CHECK_MESSAGE(bd == Word{},
                        "ramp height " << h << ": bridge-op digest must be ZERO12 (no leaf folded into bridgeRoot)");
    BOOST_CHECK_MESSAGE(!(bd == post_bd),
                        "ramp height " << h << ": ramp bridge digest must differ from the real post-ramp release");
  }
}

BOOST_AUTO_TEST_CASE(assign_placement_gives_equal_commitments_distinct_slots) {
  specie::ledger::CoinState view;
  specie::tx::SpecieTransaction t;
  t.inputs = {In(1), In(1)};
  t.outputs = {Out(1)};
  Word cin{};
  BOOST_REQUIRE(specie::tx::Commitment(t.inputs[0].amount, t.inputs[0].owner, t.inputs[0].salt, cin));
  auto seed = [&] {
    std::vector<uint64_t> slot;
    BOOST_REQUIRE(view.PeekCreates(1, slot));
    specie::ledger::PlacedBlock b;
    b.txs.push_back({{}, {{cin, slot[0]}}});
    specie::ledger::Word r{};
    std::vector<uint8_t> rec;
    BOOST_REQUIRE(view.ApplyPlaced(b, r, rec) == specie::ledger::CoinStateStatus::OK);
    BOOST_REQUIRE(view.Checkpoint() == specie::ledger::CoinStateStatus::OK);
    return slot[0];
  };
  const uint64_t a = seed();
  const uint64_t bslot = seed();
  BOOST_REQUIRE_NE(a, bslot);

  specie::tx::BlockBody bb;
  bb.txs = {t};
  BOOST_REQUIRE(specie::chainstate::AssignPlacement(bb, view, 0, 1));
  BOOST_CHECK_NE(bb.txs[0].inputs[0].index, bb.txs[0].inputs[1].index);
  BOOST_CHECK((bb.txs[0].inputs[0].index == a && bb.txs[0].inputs[1].index == bslot) ||
              (bb.txs[0].inputs[0].index == bslot && bb.txs[0].inputs[1].index == a));

  specie::tx::BlockBody one;
  one.txs = {t};
  specie::ledger::CoinState single;
  {
    std::vector<uint64_t> slot;
    BOOST_REQUIRE(single.PeekCreates(1, slot));
    specie::ledger::PlacedBlock b;
    b.txs.push_back({{}, {{cin, slot[0]}}});
    specie::ledger::Word r{};
    std::vector<uint8_t> rec;
    BOOST_REQUIRE(single.ApplyPlaced(b, r, rec) == specie::ledger::CoinStateStatus::OK);
  }
  BOOST_CHECK(!specie::chainstate::AssignPlacement(one, single, 0, 1));
}

BOOST_AUTO_TEST_SUITE_END()
