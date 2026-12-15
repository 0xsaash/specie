// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Witness emitter: builds the witness bundle's streams for one block from its apply-order effects.
//
// The state stream authenticates each path against a caller-supplied coin-state view. That view
// must hold the state root of the parent of the block being folded, which can lie below the tip
// because coverage lags. The emitter never reads the live tip root itself. Deletes prove the present
// leaf; inserts prove the empty slot the create will land in, taken from the real allocator's
// read-only peek rather than a reimplementation. Also builds the ring slot and bridge witnesses and
// assembles and encodes the complete bundle.
#ifndef SPECIE_CONSENSUS_FOLD_WITNESS_EMITTER_HPP
#define SPECIE_CONSENSUS_FOLD_WITNESS_EMITTER_HPP

#include <consensus/fold/witness_bundle.hpp>
#include <ledger/i_coin_state.hpp>
#include <consensus/ring.hpp>

#include <cstdint>
#include <span>
#include <vector>

namespace specie_core {
struct RegistryTree;
struct NullifierTree;
}

namespace specie::consensus::fold {

// Outcome of building the state stream.
enum class EmitStatus {
  Ok = 0,
  MalformedEffects,
  ProofUnavailable,
  AllocExhausted,
};

// Builds the class-padded per-segment state stream against view.Root(); output is partial unless Ok.
EmitStatus BuildStateWitnesses(const specie::ledger::ICoinState& view,
                               std::span<const uint8_t> effects,
                               uint64_t n_coinbase,
                               uint64_t max_segs,
                               std::vector<StateWitness>& out,
                               std::span<const uint64_t> indices = {},
                               std::span<const uint32_t> non_s_after_effect = {});

// Builds the ring slot opening for height % RING_SLOTS against the ring at the parent root.
RingSlot BuildRingSlotWitness(const specie_core::CoinbaseRing& ring, uint64_t height);

// Inputs of one sequential bridge op: kind, chain id, nullifier, amount, and register anchor.
struct BridgeOpInput {
  BridgeOpTag op = BridgeOpTag::Lock;
  specie::ledger::Word chain_id{};
  specie::ledger::Word nf{};
  uint64_t amount = 0;
  specie::ledger::Word anchor_state{};
};

// Outcome of building the bridge witness.
enum class BridgeEmitStatus {
  Ok = 0,
  NotRegistered,
  DuplicateChain,
  DuplicateNf,
  ReserveUnderflow,
  TooManyOps,
  TreeError,
};

// Builds one stream-2 witness from the entering registry and nullifier trees without mutating them.
BridgeEmitStatus BuildBridgeWitness(const specie_core::RegistryTree& reg,
                                    const specie_core::NullifierTree& nul,
                                    const BridgeOpInput& in,
                                    BridgeWitness& out);

// Builds one stream-2 witness per op against the trees the previous op left; does not mutate inputs.
BridgeEmitStatus BuildBridgeWitnessSequence(const specie_core::RegistryTree& reg,
                                            const specie_core::NullifierTree& nul,
                                            std::span<const BridgeOpInput> ops,
                                            std::vector<BridgeWitness>& out);

// Outcome of assembling a full bundle; BundleStale means the view is not the folding parent.
enum class AssembleStatus {
  Ok,
  BundleStale,
  EmitError,
};

// Assembles and encodes a full bundle; returns BundleStale unless the view root is the parent root.
AssembleStatus AssembleWitnessBundle(const specie::ledger::ICoinState& trailing_view,
                                     const specie::ledger::Word& parent_state_root,
                                     std::span<const uint8_t> effects,
                                     const RingSlot& ring_slot,
                                     const std::vector<CoinbasePreimage>& matured,
                                     uint64_t n_coinbase,
                                     uint64_t load_class,
                                     std::vector<uint8_t>& out_wire,
                                     std::span<const BridgeWitness> bridges = {},
                                     std::span<const uint64_t> indices = {},
                                     std::span<const uint32_t> non_s_after_effect = {});

}

#endif
