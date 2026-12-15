// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Witness bundle: the byte-exact artifact the node hands its own fold daemon for each block.
//
// A bundle holds stream 1, one state-tree path entry per segment in apply order, and stream 2,
// the bridge registry/nullifier witnesses, one per bridge op in block order, each against the
// trees the previous op left. It also carries the coinbase-ring slot and the maturing coinbase
// preimages. Every path authenticates against the state root of the parent of the block being
// folded, not the live tip. Bundles are never gossiped.
// The layout is pinned by the fold-prover interface spec and a conformance vector.
// State depth is fixed by the tree; ring depth is per network. A decoder rejects a skew in either
// with a typed status instead of mis-parsing.
#ifndef SPECIE_CONSENSUS_FOLD_WITNESS_BUNDLE_HPP
#define SPECIE_CONSENSUS_FOLD_WITNESS_BUNDLE_HPP

#include <consensus/consensus_constants.h>
#include <ledger/i_coin_state.hpp>

#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <vector>

namespace specie::consensus::fold {

inline constexpr uint8_t kWitnessBundleMagic[4] = {'S', 'W', 'B', 'N'};
inline constexpr uint8_t kWitnessBundleVersion = 1;

inline constexpr uint8_t kStateDepth = static_cast<uint8_t>(specie::consensus::TREE_DEPTH);
inline constexpr uint8_t kRingDepthMax = 7;
inline constexpr uint32_t kMaxMatured = 256;

inline constexpr size_t kWord12Bytes = sizeof(specie::ledger::Word);

namespace detail {
inline constexpr size_t kPathBytes = static_cast<size_t>(kStateDepth) * kWord12Bytes;
inline constexpr size_t kRingPathBytes = static_cast<size_t>(kRingDepthMax) * kWord12Bytes;
inline constexpr size_t kLeafPreimage = 2 * kWord12Bytes + 8;
inline constexpr size_t kMaxSegs = 8 * static_cast<size_t>(specie::consensus::TOP_SIG_CLASS) - 1;
inline constexpr size_t kPathsPerSegS = 2;
inline constexpr size_t kCoinbasePreimg = 2 * kWord12Bytes + 8;
inline constexpr size_t kRingSlotsMax = static_cast<size_t>(specie::consensus::RING_SLOTS);
inline constexpr size_t kWireFixed = 64;
inline constexpr size_t kMargin = size_t{1} << 20;

inline constexpr size_t kStateTerm = kPathsPerSegS * kMaxSegs * (kPathBytes + kLeafPreimage);
inline constexpr size_t kRingTerm = kRingPathBytes + kRingSlotsMax * kCoinbasePreimg;
inline constexpr size_t kBridgeTerm = 2 + static_cast<size_t>(specie::consensus::MAX_BRIDGE_PROOFS) * (1 + 1612 + 4488);
}

inline constexpr uint32_t kMaxSegs = static_cast<uint32_t>(detail::kMaxSegs);

// Upper bound on an encoded bundle; the decoder rejects anything larger before allocating.
inline constexpr size_t kMaxBundleSize =
    detail::kWireFixed + detail::kStateTerm + detail::kRingTerm + detail::kBridgeTerm + detail::kMargin;

// One state-stream entry: leaf index, leaf and a full-depth sibling path.
struct StateWitness {
  uint8_t op_tag = 0;
  uint64_t index = 0;
  specie::ledger::Word leaf{};
  std::vector<specie::ledger::Word> siblings;
};

// The coinbase-ring slot opening (index, old leaf, ring-depth siblings), required on every bundle.
struct RingSlot {
  uint32_t index = 0;
  specie::ledger::Word leaf_old{};
  std::vector<specie::ledger::Word> siblings;
};

// Preimage of a maturing coinbase commitment, from the block RING_SLOTS earlier.
struct CoinbasePreimage {
  uint64_t amount = 0;
  specie::ledger::Word owner{};
  specie::ledger::Word salt{};
};

inline constexpr size_t kBridgeTreeSiblings = 30;

// Raw registry leaf fields from which the fold recomputes the leaf.
struct RegEntry {
  specie::ledger::Word chain_id{};
  specie::ledger::Word anchor_state{};
  uint32_t mono = 0;
  uint64_t balance = 0;
  uint64_t next_index = 0;
  specie::ledger::Word next_value{};
};
// A registry entry with its authentication path against the entering registry root.
struct RegPath {
  uint64_t index = 0;
  RegEntry entry;
  std::vector<specie::ledger::Word> siblings;
};
// Opening of the slot just below a new index in the post-splice tree, pinning the allocation.
struct SlotOpening {
  specie::ledger::Word leaf{};
  std::vector<specie::ledger::Word> siblings;
};
// Register insert: low-leaf path before the splice plus the appended slot's path after it.
struct RegSplice {
  RegPath low;
  uint64_t new_index = 0;
  std::vector<specie::ledger::Word> new_siblings;
  SlotOpening prev;
};
// The nullifier-tree low leaf (predecessor of the new nullifier) with its path.
struct NullPath {
  uint64_t low_index = 0;
  specie::ledger::Word low_key{};
  specie::ledger::Word low_next_value{};
  uint64_t low_next_index = 0;
  std::vector<specie::ledger::Word> siblings;
};
// Release nullifier insert: low-leaf path before the splice plus the appended slot's path after.
struct NullSplice {
  NullPath low;
  uint64_t new_index = 0;
  std::vector<specie::ledger::Word> new_siblings;
  SlotOpening prev;
};

enum class BridgeOpTag : uint8_t { Lock = 0, Register = 1, Release = 2 };
// Stream-2 witness for one bridge op; only the members named by op_tag are used.
struct BridgeWitness {
  BridgeOpTag op_tag = BridgeOpTag::Lock;
  RegPath reg;
  RegSplice reg_splice;
  NullSplice null_splice;
};

// The full witness for one block; bridge_flag is 0, 1 or 2 for no, one or 2..K bridge ops.
struct WitnessBundle {
  uint8_t ring_depth = 0;
  std::vector<StateWitness> state;
  RingSlot ring;
  std::vector<CoinbasePreimage> matured;
  std::vector<BridgeWitness> bridges;
};

// Typed decode outcome; every non-Ok value is a retryable decode failure, never a halt.
enum class BundleDecodeStatus {
  Ok = 0,
  TooLarge,
  BadMagic,
  VersionSkew,
  StateDepthSkew,
  RingDepthSkew,
  CountExceedsBound,
  NonCanonical,
  Truncated,
  Malformed,
  UnsupportedBridge,
  TrailingBytes,
  BadFlag,
  BadBridgeTag,
};

// Serializes a bundle to its canonical, deterministic wire bytes.
std::vector<uint8_t> EncodeWitnessBundle(const WitnessBundle& b);

// Parses wire bytes with bounded allocation and depth checks; out is valid only on Ok.
BundleDecodeStatus DecodeWitnessBundle(std::span<const uint8_t> wire, uint8_t expected_ring_depth, WitnessBundle& out);

}

#endif
