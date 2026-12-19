// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Leaf cursor policy: decides which XMSS leaf a device may sign with next.
// Implements wr:cursor and wr:multidevice.
//
// Each address is an XMSS tree and every spend consumes one leaf. A leaf must be used at most once:
// two messages signed under one leaf disclose its key, and a forger can then spend every coin at
// the address. This header is the pure decision of which leaf is safe, so it can be tested without
// a signer, a vault or a disk.
// wr:cursor: the cursor is derived from the durable bind-once map, never stored a second time, and
// signing fails closed when it is unavailable. wr:multidevice: a device with no enrolled leaf range
// must not sign and must not default to the whole tree; that case throws.

#ifndef SPECIE_WALLET_LEAF_CURSOR_H
#define SPECIE_WALLET_LEAF_CURSOR_H

#include <cstdint>
#include <optional>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace specie::wallet {

// Height of the XMSS tree behind each address.
inline constexpr uint32_t LEAF_TREE_HEIGHT = 16;
// Number of leaves, so signatures, per address.
inline constexpr uint64_t LEAF_CAPACITY = uint64_t(1) << LEAF_TREE_HEIGHT;

// Half-open bands per address: payments, end-of-life sweeps, then disaster recovery.
inline constexpr uint64_t DISASTER_LEAF_BEGIN = LEAF_CAPACITY - 16384;
inline constexpr uint64_t SWEEP_LEAF_BEGIN = DISASTER_LEAF_BEGIN - 1024;
// Safety stride added to every touched address on a vault-less (Tier-2) seed restore to clear
// leaves that may have signed expired unconfirmed or unbroadcast transactions.
inline constexpr uint64_t TIER2_RESTORE_LEAF_STRIDE = 1024;
// Smaller stride used if a touched address is already inside its sweep-only reserve zone.
inline constexpr uint64_t TIER2_RESTORE_RESERVE_STRIDE = 64;
// Minimum sweep leaves preserved when clamping the reserve-zone stride.
inline constexpr uint64_t TIER2_RESTORE_MIN_SWEEP_LEAVES = 16;

// Compute the Tier-2 vault-less restore leaf fence from the observed on-chain floor.
inline uint64_t tier2_restore_leaf_fence(uint64_t chain_floor) {
  if (chain_floor < SWEEP_LEAF_BEGIN) {
    const uint64_t jumped = chain_floor + TIER2_RESTORE_LEAF_STRIDE;
    return jumped > SWEEP_LEAF_BEGIN ? SWEEP_LEAF_BEGIN : jumped;
  }
  const uint64_t reserve_cap = DISASTER_LEAF_BEGIN - TIER2_RESTORE_MIN_SWEEP_LEAVES;
  if (chain_floor < reserve_cap) {
    const uint64_t jumped = chain_floor + TIER2_RESTORE_RESERVE_STRIDE;
    return jumped > reserve_cap ? reserve_cap : jumped;
  }
  return chain_floor;
}

// Half-open leaf interval [lo, hi) enrolled to one device for one branch.
struct LeafRange {
  uint64_t lo = 0;
  uint64_t hi = 0;
  bool valid() const { return hi > lo && hi <= LEAF_CAPACITY; }
  bool contains(uint64_t leaf) const { return leaf >= lo && leaf < hi; }
};

// One past the highest observed leaf in the supplied device ranges, or zero if none.
uint64_t observed_leaf_floor_in(const std::set<uint32_t>& leaves, const std::vector<LeafRange>& ranges);

// Write-once record of the leaf range a device holds on one branch; grants nest inside it.
struct RangeRecord {
  std::string device_id;
  uint32_t change = 0;
  LeafRange range;
  bool valid() const { return !device_id.empty() && change <= 1 && range.valid(); }
};

// Thrown when the device has no enrolled range for the branch; it must not sign.
struct NoLeafRange : std::runtime_error {
  NoLeafRange()
      : std::runtime_error("no enrolled leaf range for this device/branch — refusing to sign "
                           "(wr:multidevice: a device without a range MUST NOT default to the whole tree)") {}
};

// Thrown when every leaf in the device's range is spent.
struct LeafRangeExhausted : std::runtime_error {
  LeafRangeExhausted()
      : std::runtime_error("leaf range exhausted — refusing to sign (a wrapped cursor "
                           "would re-offer a consumed leaf and forfeit the address)") {}
};

// Thrown when an ordinary spend would use a reserve leaf; only a sweep may.
struct AddressSweepOnly : std::runtime_error {
  AddressSweepOnly()
      : std::runtime_error("address is SWEEP-ONLY: this leaf is reserved for an end-of-life sweep to a fresh "
                           "address (wr:exhaust).") {}
};

// Fresh ordinary and end-of-life signatures cannot use the disaster-recovery band.
struct DisasterLeafReserved : std::runtime_error {
  DisasterLeafReserved()
      : std::runtime_error(
            "RECOVERY_LEAF_RESERVED: ordinary payments and end-of-life sweeps cannot use recovery leaves") {}
};

// Thrown when the cursor cannot be read, so signing fails closed.
struct CursorUnavailable : std::runtime_error {
  CursorUnavailable() : std::runtime_error("leaf cursor unavailable — failing closed (wr:cursor)") {}
};

// Next leaf to sign: the maximum of range floor, highest bound leaf + 1 and handle cursor.
uint64_t next_leaf(const LeafRange& range,
                   std::optional<uint64_t> highest_bound_in_range,
                   std::optional<uint64_t> handle_cursor);

// Result of a grant: the grantee's new record and the granter's remaining effective interval.
struct RangeGrant {
  RangeRecord granter_effective_after;
  RangeRecord grantee;
};

// Thrown when a grant would hand out consumed leaves or leave the granter none.
struct UngrantableRange : std::runtime_error {
  explicit UngrantableRange(const std::string& why) : std::runtime_error("cannot grant leaf range: " + why) {}
};

// Grants normal-payment leaves and any adjacent sweep tail held by the granter.
RangeGrant carve_range(const std::vector<RangeRecord>& claims,
                       const std::string& granter,
                       const std::string& grantee,
                       uint32_t change,
                       uint64_t cursor,
                       uint64_t leaves);

// Returns the device's lowest record for a branch; throws NoLeafRange when absent.
const LeafRange& range_for(const std::vector<RangeRecord>& records, const std::string& device_id, uint32_t change);

// True if inner lies strictly inside outer, which is the shape of a grant.
bool nested_in(const LeafRange& inner, const LeafRange& outer);

// True if two records on one branch rewrite each other or partially overlap.
bool ranges_conflict(const RangeRecord& a, const RangeRecord& b);

// Device's records minus records nested in them, lowest first; empty if not enrolled.
std::vector<LeafRange> effective_ranges(const std::vector<RangeRecord>& records,
                                        const std::string& device_id,
                                        uint32_t change);

// Lowest effective interval, informational; throws NoLeafRange without a record.
LeafRange effective_range(const std::vector<RangeRecord>& records, const std::string& device_id, uint32_t change);

// Lowest effective interval with an unused leaf at or above the cursor.
LeafRange signing_range(const std::vector<RangeRecord>& records,
                        const std::string& device_id,
                        uint32_t change,
                        uint64_t cursor);

}

#endif
