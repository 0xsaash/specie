// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// The production IConfirmedChain: connects ProducerTrailing to the live NodeContext.
// It forwards confirmed-chain facts (tip height, per-height state root) to NodeContext accessors,
// which take cs_main and read the active chain. This seam lets the isolation-tested
// ProducerTrailing run over the real chain unchanged.
#ifndef SPECIE_NODE_NODE_CONFIRMED_CHAIN_HPP
#define SPECIE_NODE_NODE_CONFIRMED_CHAIN_HPP

#include <node/frontier_state.hpp>
#include <node/producer_trailing.hpp>
#include <node/node_context.hpp>

#include <cstdint>
#include <vector>

namespace specie::node {

// Confirmed-chain view over a NodeContext, by height and by block hash.
class NodeConfirmedChain : public IConfirmedChain, public IBlockDataByHash {
public:
  explicit NodeConfirmedChain(const NodeContext& node) : m_node(node) {}

  int64_t TipHeight() const override { return static_cast<int64_t>(m_node.Height()); }
  bool GetStateRoot(int64_t height, specie::ledger::Word& out) const override {
    return m_node.GetConfirmedStateRoot(height, out);
  }

  bool StateRootByHash(const uint256& hash, specie::ledger::Word& out) const override {
    return m_node.GetConfirmedStateRootByHash(hash, out);
  }

private:
  const NodeContext& m_node;
};

}

#endif
