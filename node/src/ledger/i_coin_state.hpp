// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// ICoinState: the coin-state seam used by the commit path, recovery and the node.
// It is the narrow contract needed from durable state: apply or revert a placed block,
// checkpoint to disk, read the last checkpointed root, and query coin liveness and membership.
// The sole implementation is CoinState (coin_state.hpp).
//
// Roots and commitments are 48-byte width-24 Words in per-limb little-endian form. All calls
// come from the commit path, which the chain state manager serializes behind cs_main.
#ifndef SPECIE_LEDGER_I_COIN_STATE_HPP
#define SPECIE_LEDGER_I_COIN_STATE_HPP

#include <array>
#include <cstdint>
#include <span>
#include <vector>

namespace specie::ledger {

// Result of a coin-state operation; REJECTED means consensus-invalid, not a state fault.
enum class CoinStateStatus {
  OK = 0,
  MALFORMED = 1,
  IO_ERROR = 2,
  CORRUPT = 3,
  // REJECTED means the transition is consensus-invalid; the state is left consistent.
  // Callers reject the block and never treat it as a coin-state fault.
  REJECTED = 4,
};

using Word = std::array<uint8_t, 48>;

// Sibling path proving a commitment's presence in the index-keyed state tree.
struct MembershipProof {
  bool present = false;
  uint64_t index = 0;
  Word leaf{};
  std::vector<Word> siblings;
  bool corrupt = false;
};

// A block's commitments with their recorded slots, in authoritative apply order.
struct PlacedBlock {
  struct Tx {
    std::vector<std::pair<Word, uint64_t>> inputs, outputs;
  };
  std::vector<std::pair<Word, uint64_t>> coinbase_matured;
  std::vector<Tx> txs;
};

class ICoinState {
public:
  virtual ~ICoinState() = default;

  // Callers must preserve the order of PlacedBlock: allocator holes depend on create order.
  // Applies a block at its recorded slots, returning the new root and a revert record.
  virtual CoinStateStatus ApplyPlaced(const PlacedBlock& b, Word& out_root, std::vector<uint8_t>& out_record) {
    (void)b;
    (void)out_root;
    (void)out_record;
    return CoinStateStatus::MALFORMED;
  }
  // Exactly undoes a placed apply from its record, or fails with no mutation.
  virtual CoinStateStatus RevertPlaced(std::span<const uint8_t> record, Word& out_root) {
    (void)record;
    (void)out_root;
    return CoinStateStatus::MALFORMED;
  }
  // Replays a recorded placement onto the parent state during recovery roll-forward.
  virtual CoinStateStatus ApplyPlacedRecordForward(std::span<const uint8_t> record, Word& out_root) {
    (void)record;
    (void)out_root;
    return CoinStateStatus::MALFORMED;
  }

  // Makes the current in-memory state crash-durable.
  virtual CoinStateStatus Checkpoint() = 0;

  // Returns the root of the last successful checkpoint, which a restart recovers to.
  [[nodiscard]] virtual Word PersistedRoot() const = 0;

  // True iff the commitment is live in the current state.
  [[nodiscard]] virtual bool Contains(const uint8_t* commitment48) const = 0;

  // Fills the live slot indices holding this commitment, in ascending order.
  // True iff at least one instance is live. def:placement P2: equal commitments
  // occupy distinct slots.
  [[nodiscard]] virtual bool LiveSlots(const uint8_t* commitment48, std::vector<uint64_t>& out) const {
    (void)commitment48;
    out.clear();
    return false;
  }

  // Fills a membership proof for a commitment; true iff it is live.
  [[nodiscard]] virtual bool Prove(const uint8_t* commitment48, MembershipProof& out) const {
    (void)commitment48;
    (void)out;
    return false;
  }

  // Fills the authentication path for an index, occupied or empty; true iff occupied.
  [[nodiscard]] virtual bool ProveIndex(uint64_t index, MembershipProof& out) const {
    (void)index;
    (void)out;
    return false;
  }

  // Returns the next n slot indices a create would assign, without mutating state.
  [[nodiscard]] virtual bool PeekCreates(size_t n, std::vector<uint64_t>& out) const {
    (void)n;
    (void)out;
    return false;
  }

  // Returns the current, possibly uncheckpointed, state root.
  [[nodiscard]] virtual Word Root() const = 0;

  // Resets the state in place to its last durable checkpoint; false on I/O error.
  virtual bool Reopen() = 0;

  // Startup torn-state verdicts; Count is a terminal sentinel and never a verdict.
  enum class Consistency {
    Ok,
    MissingHighWater,
    FreeIndexOutOfRange,
    MapCountMismatch,
    TreeLeafMismatch,
    BadNodeHash,
    MapTreeMismatch,
    HoleSetNotCanonical,
    LiveSlotMarkedEmpty,
    Count
  };
  // Detects a torn durable state (cheap, or full when deep); a failure requires reindex.
  virtual Consistency CheckConsistency(bool deep) {
    (void)deep;
    return Consistency::Ok;
  }

  // True iff opening the durable engine failed, so the engine must not be touched.
  [[nodiscard]] virtual bool FailedOpen() const { return false; }

  // Test-only copy of the index allocator state, which the root does not reflect.
  struct AllocatorSnapshot {
    uint64_t h = 0;
    std::vector<uint64_t> free;
    std::vector<std::pair<uint64_t, uint64_t>> holes;
    std::vector<uint64_t> pending;
  };
  [[nodiscard]] virtual bool TestAllocatorSnapshot(AllocatorSnapshot& out) const {
    (void)out;
    return false;
  }
};

}

#endif
