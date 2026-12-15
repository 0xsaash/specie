// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Per-block ceiling K on bridge ops of every kind: lock, register and release combined.
// The fold aggregate has K uniform op slots, so a block may carry at most K bridge ops in total
// (MAX_BRIDGE_PROOFS, despite its name, is a slot count). Without a node-side check, a block with
// too many ops would validate natively but no producer could prove it.
// Both checks here are structural: they read only wire fields, no registry or tip state, so they
// are safe at receipt where the block's chain position is not yet settled.
// Also defines the position rule: bridge txs must form the tail of the block's tx list.
#ifndef SPECIE_CONSENSUS_BRIDGE_OP_CEILING_HPP
#define SPECIE_CONSENSUS_BRIDGE_OP_CEILING_HPP

#include <consensus/consensus_constants.h>
#include <tx/transaction.hpp>

#include <cstddef>
#include <cstdint>

namespace specie::consensus {

// Number of bridge ops a tx contributes: 1 for a lock or register tx, else 0.
inline uint64_t BridgeOpsInTx(const specie::tx::SpecieTransaction& t) {
  return (t.version == TX_VERSION_BRIDGE_LOCK || t.version == TX_VERSION_BRIDGE_REGISTER) ? 1u : 0u;
}

// Total bridge ops in a body: bridge txs plus payload releases.
inline uint64_t CountBridgeOps(const specie::tx::BlockBody& bb) {
  uint64_t n = bb.releases.size();
  for (const auto& t : bb.txs)
    n += BridgeOpsInTx(t);
  return n;
}

// Maximum bridge ops allowed per block.
inline uint64_t BridgeOpCeiling() {
  return static_cast<uint64_t>(MAX_BRIDGE_PROOFS);
}

// True if the body's total bridge ops do not exceed the ceiling.
inline bool BridgeOpsWithinCeiling(const specie::tx::BlockBody& bb) {
  return CountBridgeOps(bb) <= BridgeOpCeiling();
}

// spec: rule:bridgeposition
// True if no ordinary tx follows a bridge tx in the body.
inline bool NoTxAfterBridgeOp(const specie::tx::BlockBody& bb) {
  bool seen_bridge = false;
  for (const auto& t : bb.txs) {
    const bool is_bridge = BridgeOpsInTx(t) != 0;
    // Consensus rule: an ordinary tx after a bridge tx makes the order-sensitive execution root
    // diverge from what the circuit proves, so the block would be unprovable.
    if (seen_bridge && !is_bridge)
      return false;
    if (is_bridge)
      seen_bridge = true;
  }
  return true;
}

}

#endif
