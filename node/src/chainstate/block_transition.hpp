// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Block state-transition derivation. One canonical op list per block drives both the coin-state
// leaf-effects (giving the new state root) and the executionRoot (op-digest MD-fold). def:execroot
//
// Canonical op order must match the prover's BlockAir, since executionRoot is an order-sensitive fold:
//   1. matured-coinbase inserts (tx_index 0)
//   2. per transaction in block order: input deletes, output inserts, then its own tx-sourced bridge
//      op (lock or register), all sharing that transaction's tx_index
//   3. trailing payload-sourced releases (tx_index = the final tx count)
// The block's own coinbase enters the maturity ring and matures into the state later.
// rule:releaseheight is applied at op-list construction.
#pragma once

#include <tx/transaction.hpp>
#include <ledger/i_coin_state.hpp>

#include <cstdint>
#include <span>
#include <vector>

namespace specie::chainstate {

// spec: def:execroot
// One op: type, commitment, paired mint or nullifier, tx index, slot and amount (release gross).
struct TransitionOp {
  uint32_t op_type;
  specie::tx::Word commitment;
  specie::tx::Word mint_commitment{};
  uint32_t tx_index{0};
  uint32_t index{0};
  uint64_t amount{0};
};

// spec: rule:releaseheight
// A release at height <= AGG_LAG is a ramp no-op and is dropped here, at the single source, so
// effects, executionRoot and the bridge digest all agree. height has no default.
// Builds the canonical op list for a block; false if matured_cb and bb.matured_slots disagree in
// count or exceed MAXCB, a commitment cannot be derived, or a release fails its gate.
bool BuildBlockOps(const std::vector<specie::tx::Word>& matured_cb,
                   const specie::tx::BlockBody& bb,
                   uint64_t height,
                   std::vector<TransitionOp>& out);

// Builds only the bridge-op subset (locks, registrations and ramp-gated releases) from a block
// body, with the same tx_index numbering and release gate as BuildBlockOps, without requiring
// the ring's matured coinbase commitments.
bool BuildBridgeOps(const specie::tx::BlockBody& bb, uint64_t height, std::vector<TransitionOp>& out);

// Producer-side: fills every input and create slot in the body from the coin-state view.
// Each input gets a distinct live slot holding its commitment; a slot already used in this
// block is skipped so equal-commitment twins (def:placement P2) receive different indices.
bool AssignPlacement(specie::tx::BlockBody& bb,
                     const specie::ledger::ICoinState& view,
                     size_t n_matured,
                     uint64_t height);

// Regroups the op list into a PlacedBlock (commitments plus recorded slots) for ApplyPlaced.
bool BuildPlacedBlock(const std::vector<TransitionOp>& ops, specie::ledger::PlacedBlock& out);

// Which ops touch the state tree is a per-op property: op-4 release inserts into it, so a
// threshold such as op_type < 3 is wrong.
// Serializes the state-tree leaf effects: a u32 count, then a tag byte and commitment per effect.
void SerializeEffects(const std::vector<TransitionOp>& ops, std::vector<uint8_t>& out);

// Emits the recorded slot of each effect, parallel to SerializeEffects.
void SerializeEffectIndices(const std::vector<TransitionOp>& ops, std::vector<uint64_t>& out);

// Computes executionRoot as the order-dependent op-digest fold over the ops.
specie::tx::Word ComputeExecutionRoot(const std::vector<TransitionOp>& ops, uint64_t height);

// One folded bridge-op leaf, including the release gross when the op is a release.
struct BridgeOpLeaf {
  uint32_t op_type{0};
  uint32_t tx_index{0};
  uint32_t index{0};
  specie::tx::Word pair{};
  specie::tx::Word leaf{};
  uint64_t gross{0};
};

// ops must already be the ramp-filtered stream from BuildBlockOps; no height gating happens here.
// Folds the bridge ops (lock, release, register) into a digest; zero if the block has none.
specie::tx::Word ComputeBridgeOpDigest(const std::vector<TransitionOp>& ops,
                                       std::vector<BridgeOpLeaf>* out_leaves = nullptr);

// Bridge-op digest from a serialized body; false if the body does not parse.
bool BridgeOpDigestFromBody(std::span<const uint8_t> body, uint64_t height, specie::tx::Word& out);

}
