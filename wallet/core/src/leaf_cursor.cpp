// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Leaf-range arithmetic for multi-device signing with one-time XMSS leaves.
// Each device holds a write-once interval of leaves per branch; a grant carves a sub-interval from
// the top of the granter's interval, and nested intervals are legitimate while partial overlaps are
// conflicts. next_leaf picks the next leaf to sign as the maximum of every lower bound on consumed
// leaves, never leaving the device's interval. Two devices signing one leaf forfeits the address.

#include "specie/wallet/leaf_cursor.h"
#include <algorithm>

namespace specie::wallet {

uint64_t observed_leaf_floor_in(const std::set<uint32_t>& leaves, const std::vector<LeafRange>& ranges) {
  uint64_t floor = 0;
  for (const auto& range : ranges) {
    if (!range.valid())
      continue;
    const auto end = leaves.lower_bound(uint32_t(range.hi));
    if (end != leaves.begin()) {
      const auto leaf = *std::prev(end);
      if (leaf >= range.lo && leaf < range.hi)
        floor = std::max(floor, uint64_t(leaf) + 1);
    }
  }
  return floor;
}

// Returns the next unconsumed leaf in range, throwing if none remains or no range is enrolled.
uint64_t next_leaf(const LeafRange& range,
                   std::optional<uint64_t> highest_bound_in_range,
                   std::optional<uint64_t> handle_cursor) {
  if (!range.valid())
    throw NoLeafRange();

  uint64_t next = range.lo;

  if (highest_bound_in_range) {
    if (*highest_bound_in_range >= LEAF_CAPACITY - 1)
      throw LeafRangeExhausted();
    const uint64_t after_bound = *highest_bound_in_range + 1;
    if (after_bound > next)
      next = after_bound;
  }
  if (handle_cursor) {
    if (*handle_cursor > next)
      next = *handle_cursor;
  }

  if (next >= range.hi || next >= LEAF_CAPACITY)
    throw LeafRangeExhausted();
  return next;
}

// Carves a grant from the top of the granter's range without overlapping other claims.
RangeGrant carve_range(const std::vector<RangeRecord>& claims,
                       const std::string& granter,
                       const std::string& grantee,
                       uint32_t change,
                       uint64_t cursor,
                       uint64_t leaves) {
  if (grantee.empty() || granter.empty())
    throw UngrantableRange("empty device id");
  if (granter == grantee)
    throw UngrantableRange("a device may not assign a range to itself");
  if (leaves == 0)
    throw UngrantableRange("zero leaves");
  for (const auto& r : claims)
    if (r.change == change && r.device_id == grantee)
      throw UngrantableRange("the grantee already holds a range on this branch (intervals are write-once)");

  const LeafRange mine = signing_range(claims, granter, change, cursor);
  const uint64_t normal_end = std::min(mine.hi, SWEEP_LEAF_BEGIN);
  if (mine.lo >= normal_end)
    throw UngrantableRange("normal-payment range exhausted");
  if (leaves >= normal_end - mine.lo)
    throw UngrantableRange("grant would consume the granter's whole range of normal-payment leaves");
  const uint64_t split = normal_end - leaves;

  if (split <= cursor)
    throw UngrantableRange("grant would hand out leaves at or below the granter's cursor — those may "
                           "already be spent, and two devices signing one leaf forfeits the address");

  // The uppermost grant also owns the available end-of-life tail.
  const LeafRange gift{split, std::min(mine.hi, DISASTER_LEAF_BEGIN)};
  for (const auto& r : claims) {
    if (r.change != change || r.device_id == granter)
      continue;
    if (ranges_conflict(RangeRecord{grantee, change, gift}, r) || nested_in(r.range, gift))
      throw UngrantableRange("grant would overlap " + r.device_id + "'s interval on this branch");
  }
  return RangeGrant{RangeRecord{granter, change, LeafRange{mine.lo, split}}, RangeRecord{grantee, change, gift}};
}

// True when inner lies strictly inside outer.
bool nested_in(const LeafRange& inner, const LeafRange& outer) {
  return outer.lo <= inner.lo && inner.hi <= outer.hi && !(inner.lo == outer.lo && inner.hi == outer.hi);
}

// True when two records overlap other than by a legitimate grant nesting.
bool ranges_conflict(const RangeRecord& a, const RangeRecord& b) {
  if (a.change != b.change)
    return false;
  const bool same_interval = a.range.lo == b.range.lo && a.range.hi == b.range.hi;
  if (a.device_id == b.device_id)
    return !same_interval && a.range.lo < b.range.hi && b.range.lo < a.range.hi;
  const bool overlap = a.range.lo < b.range.hi && b.range.lo < a.range.hi;
  if (!overlap)
    return false;
  return !(nested_in(a.range, b.range) || nested_in(b.range, a.range));
}

std::vector<LeafRange> effective_ranges(const std::vector<RangeRecord>& records,
                                        const std::string& device_id,
                                        uint32_t change) {
  std::vector<LeafRange> out;
  for (const auto& rec : records) {
    if (rec.change != change || rec.device_id != device_id)
      continue;
    LeafRange eff = rec.range;
    for (const auto& r : records)
      if (r.change == change && r.device_id != device_id && nested_in(r.range, rec.range) && r.range.lo < eff.hi)
        eff.hi = r.range.lo;
    if (eff.valid())
      out.push_back(eff);
  }
  std::sort(out.begin(), out.end(), [](const LeafRange& a, const LeafRange& b) { return a.lo < b.lo; });
  return out;
}

LeafRange effective_range(const std::vector<RangeRecord>& records, const std::string& device_id, uint32_t change) {
  const LeafRange& rec = range_for(records, device_id, change);
  LeafRange eff = rec;
  for (const auto& r : records)
    if (r.change == change && r.device_id != device_id && nested_in(r.range, rec) && r.range.lo < eff.hi)
      eff.hi = r.range.lo;
  return eff;
}

// Returns the lowest effective interval of the device that has room at or above the cursor.
LeafRange signing_range(const std::vector<RangeRecord>& records,
                        const std::string& device_id,
                        uint32_t change,
                        uint64_t cursor) {
  const std::vector<LeafRange> ivs = effective_ranges(records, device_id, change);
  if (ivs.empty()) {
    (void)range_for(records, device_id, change);
    throw LeafRangeExhausted();
  }
  for (const auto& iv : ivs)
    if (std::max(iv.lo, cursor) < iv.hi)
      return iv;
  throw LeafRangeExhausted();
}

// Returns the device's lowest recorded range on a branch, throwing if it has none.
const LeafRange& range_for(const std::vector<RangeRecord>& records, const std::string& device_id, uint32_t change) {
  const LeafRange* best = nullptr;
  for (const auto& r : records)
    if (r.change == change && r.device_id == device_id && (!best || r.range.lo < best->lo))
      best = &r.range;
  if (!best)
    throw NoLeafRange();
  if (!best->valid())
    throw NoLeafRange();
  return *best;
}

}
