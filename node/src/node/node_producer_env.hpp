// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// NodeProducerEnv, the ProducerEnv (producer driver seam) wired to the live NodeContext.
//
// It supplies what the driver needs: coverage as a hash-keyed walk of the aggregate store, and
// prev_agg and commit as block-hash store lookups, and Assemble, which catches the trailing
// replica up, checks the parent state root and gathers effects, the ring witness, sequential
// bridge witnesses, and the header into a witness bundle. This is the production producer: the
// driver runs over it against the real prover daemon under -prove, or a mock fold under -provemock.
#ifndef SPECIE_NODE_NODE_PRODUCER_ENV_HPP
#define SPECIE_NODE_NODE_PRODUCER_ENV_HPP

#include <consensus/fold/producer_driver.hpp>
#include <consensus/fold/witness_emitter.hpp>
#include <consensus/block_shape.hpp>
#include <consensus/bridge_op_ceiling.hpp>
#include <consensus/consensus_constants.h>
#include <ledger/ledger_abi.h>
#include <node/node_context.hpp>
#include <node/node_confirmed_chain.hpp>
#include <node/node_durable_blocks.hpp>
#include <node/producer_body.hpp>
#include <node/producer_trailing.hpp>
#include <chainstate/aggregate_store.hpp>
#include <chainstate/block.hpp>
#include <tx/transaction.hpp>

#include <uint256.h>

#include <cstdint>
#include <functional>
#include <optional>
#include <span>
#include <vector>

namespace specie::node {

// ProducerEnv implementation backed by the live node and a trailing coin-state replica.
class NodeProducerEnv : public specie::consensus::fold::ProducerEnv {
public:
  NodeProducerEnv(NodeContext& node,
                  specie::ledger::ICoinState& trailing_engine,
                  int64_t start_height = 0,
                  uint256 start_hash = uint256(),
                  std::function<void(int64_t, const uint256&)> on_checkpoint = nullptr)
      : m_node(node), m_chain(node), m_blocks(node),
        m_trailing(trailing_engine,
                   m_chain,
                   m_blocks,
                   start_height,
                   start_hash.IsNull() ? StartHash(node, start_height) : start_hash,
                   std::move(on_checkpoint)) {}

  // Contiguous covered prefix of the active chain, memoized per tip and gap epoch.
  int64_t Cov() override {
    specie::chainstate::AggregateStore* store = m_node.AggStore();
    if (!store)
      return 0;
    uint256 tip{};
    const bool have_tip = m_node.ActiveBlockId(static_cast<int64_t>(m_node.Height()), tip);
    const uint64_t epoch = m_node.AggGapEpoch();

    int64_t start = 0;
    if (m_cov_valid && have_tip && tip == m_cov_tip && epoch == m_cov_epoch)
      start = m_cov_value;

    int64_t h = start;
    uint256 id;
    while (m_node.ActiveBlockId(h + 1, id) && store->Has(id))
      ++h;

    m_cov_value = h;
    m_cov_tip = have_tip ? tip : uint256{};
    m_cov_epoch = epoch;
    m_cov_valid = true;
    return h;
  }

  int64_t Target() override { return static_cast<int64_t>(m_node.Height()); }

  // Gathers block_wire, witness bundle and prev_agg for height H from one coherent branch.
  bool Assemble(int64_t H,
                std::vector<uint8_t>& block_wire,
                std::vector<uint8_t>& witness_bundle,
                std::vector<uint8_t>& prev_agg) override {
    prev_agg.clear();
    if (!m_trailing.CatchUpTo(H - 1))
      return false;

    uint256 anchor{};
    // Capture block H's hash once and read every later input by that hash and its immutable ancestry,
    // so a reorg during the non-atomic gather cannot mix branches.
    if (!m_node.ActiveBlockId(H, anchor))
      return false;

    if (m_assemble_hook)
      m_assemble_hook();

    uint256 parent_hash{};
    if (!m_node.ParentHashOf(anchor, parent_hash))
      return false;
    specie::ledger::Word parent_root{};
    if (!m_node.GetConfirmedStateRootByHash(parent_hash, parent_root))
      return false;
    if (m_assemble_read_hook)
      m_assemble_read_hook(1);
    // Gated on H, not on a null parent hash: block 1's parent is genesis, whose hash is nonzero,
    // and the base step must fold onto the daemon's genesis base with an empty prev_agg.
    if (H > 1) {
      specie::chainstate::AggregateStore* store = m_node.AggStore();
      if (store)
        (void)store->Read(parent_hash, prev_agg);
    }

    std::vector<uint8_t> effects;
    std::vector<uint64_t> effect_indices;
    if (!m_node.GetConfirmedPlacedEffectsByHash(anchor, effects, effect_indices))
      return false;
    if (m_assemble_read_hook)
      m_assemble_read_hook(2);
    specie::consensus::fold::RingSlot ring_slot;
    std::vector<specie::consensus::fold::CoinbasePreimage> matured;
    if (!m_node.GetConfirmedRingWitnessByHash(anchor, ring_slot, matured))
      return false;
    if (m_assemble_read_hook)
      m_assemble_read_hook(3);
    if (!m_node.BlockWireByHash(anchor, block_wire))
      return false;

    uint64_t n_coinbase = 0, load_class = 0;
    std::vector<uint32_t> non_s_after_effect;
    if (!BlockSegParams(block_wire, matured.size(), n_coinbase, load_class, non_s_after_effect))
      return false;

    std::vector<specie::consensus::fold::BridgeWitness> bridges;
    if (!m_node.GetConfirmedBridgeWitnessByHash(anchor, bridges))
      return false;

    uint256 anchor_after{};
    if (!m_node.ActiveBlockId(H, anchor_after) || anchor_after != anchor)
      return false;

    const auto st = specie::consensus::fold::AssembleWitnessBundle(m_trailing.Engine(),
                                                                   parent_root,
                                                                   effects,
                                                                   ring_slot,
                                                                   matured,
                                                                   n_coinbase,
                                                                   load_class,
                                                                   witness_bundle,
                                                                   bridges,
                                                                   effect_indices,
                                                                   non_s_after_effect);
    return st == specie::consensus::fold::AssembleStatus::Ok;
  }

  // Stores the aggregate for the block and advances the trailing replica to H.
  bool Commit(int64_t H, std::span<const uint8_t> block_wire, const std::vector<uint8_t>& agg) override {
    if (block_wire.size() < static_cast<size_t>(specie::consensus::HEADER_BYTES))
      return false;
    CBlockHeader hdr;
    if (!hdr.Deserialize(block_wire.data(), CBlockHeader::HEADER_SIZE))
      return false;
    const uint256 id = hdr.GetHash();
    if (!m_node.CommitAggregate(id, agg))
      return false;

    uint256 active_at_H{};
    if (!m_node.ActiveBlockId(H, active_at_H) || active_at_H != id)
      return true;

    if (m_commit_postcheck_hook) {
      auto h = m_commit_postcheck_hook;
      m_commit_postcheck_hook = nullptr;
      h();
    }

    if (!m_trailing.CatchUpTo(H)) {
      uint256 after_fail{};
      if (!m_node.ActiveBlockId(H, after_fail) || after_fail != id)
        return true;
      return false;
    }
    m_node.NoteProducerCoveredIfActive(H, id);
    return true;
  }

  // True once per distinct active block at H, so the driver re-assembles after a reorg.
  bool Reconcile(int64_t H) override {
    uint256 cur{};
    if (!m_node.ActiveBlockId(H, cur))
      return false;
    if (H == m_reconcile_height && cur == m_reconcile_block)
      return false;
    m_reconcile_height = H;
    m_reconcile_block = cur;
    return true;
  }

  bool Cancelled() override { return m_node.ProducerStopRequested(); }

  void NoteProveSample(int64_t H, int64_t fold_ms) override { m_node.NoteProveSample(H, fold_ms); }

  ProducerTrailing& Trailing() { return m_trailing; }

  void SetAssembleInterleaveHookForTest(std::function<void()> h) { m_assemble_hook = std::move(h); }

  void SetAssembleReadHookForTest(std::function<void(int)> h) { m_assemble_read_hook = std::move(h); }

  void SetCommitPostCheckHookForTest(std::function<void()> h) { m_commit_postcheck_hook = std::move(h); }

private:
  static uint256 StartHash(const NodeContext& node, int64_t start_height) {
    uint256 h;
    if (start_height > 0 && node.ActiveBlockId(start_height, h))
      return h;
    return uint256();
  }

  static bool BlockSegParams(std::span<const uint8_t> block_wire,
                             uint64_t n_matured,
                             uint64_t& n_coinbase,
                             uint64_t& load_class,
                             std::vector<uint32_t>& non_s_after_effect) {
    constexpr size_t H = static_cast<size_t>(specie::consensus::HEADER_BYTES);
    if (block_wire.size() < H)
      return false;
    specie::tx::BlockBody bb;
    if (!DeserializeProducerBody(block_wire.subspan(H), bb))
      return false;
    uint32_t s_seen = static_cast<uint32_t>(n_matured);
    non_s_after_effect.clear();
    for (const auto& t : bb.txs) {
      s_seen += static_cast<uint32_t>(t.inputs.size() + t.outputs.size());
      if (specie::consensus::BridgeOpsInTx(t))
        non_s_after_effect.push_back(s_seen);
    }
    load_class = specie::consensus::BlockCapacityClass(specie::consensus::TallyTxShape(bb.txs),
                                                       bb.coinbase.size(),
                                                       n_matured,
                                                       bb.releases.size());
    if (load_class == 0)
      return false;
    n_coinbase = bb.coinbase.size();
    return true;
  }

  NodeContext& m_node;
  NodeConfirmedChain m_chain;
  NodeDurableBlocks m_blocks;
  ProducerTrailing m_trailing;

  int64_t m_cov_value{0};
  uint256 m_cov_tip{};
  uint64_t m_cov_epoch{0};
  bool m_cov_valid{false};

  int64_t m_reconcile_height{-1};
  uint256 m_reconcile_block{};

  std::function<void()> m_assemble_hook;
  std::function<void(int)> m_assemble_read_hook;
  std::function<void()> m_commit_postcheck_hook;
};

}

#endif
