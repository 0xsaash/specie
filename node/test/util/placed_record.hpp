// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test helper that applies a leaf-effects buffer to a coin state as a placed block.
// PlacedBlockFromEffects converts the buffer into a PlacedBlock against a coin state view.
// ApplyEffectsAsPlaced applies it, producing the same record the live block connect writes
// (placed journal followed by allocator journal), which the durable follower and trailing
// engines require. The reference state must be a durable CoinState: an in-memory one emits an
// empty allocator journal that the durable consumer rejects.
// Effects buffer: u32 LE count, then per op a tag byte (0 insert, 1 delete) and a 48-byte commitment.

#ifndef SPECIE_TEST_UTIL_PLACED_RECORD_HPP
#define SPECIE_TEST_UTIL_PLACED_RECORD_HPP

#include <ledger/coin_state.hpp>

#include <cstdint>
#include <span>
#include <vector>

namespace specie::testutil {

// Builds a single-tx PlacedBlock from an effects buffer; false if malformed or unresolvable.
inline bool PlacedBlockFromEffects(const specie::ledger::ICoinState& view,
                                   std::span<const uint8_t> eff,
                                   specie::ledger::PlacedBlock& out) {
  out = specie::ledger::PlacedBlock{};
  if (eff.size() < 4)
    return false;
  const uint32_t n = (uint32_t)eff[0] | ((uint32_t)eff[1] << 8) | ((uint32_t)eff[2] << 16) | ((uint32_t)eff[3] << 24);
  specie::ledger::PlacedBlock::Tx tx;
  std::vector<specie::ledger::Word> inserts;
  std::size_t off = 4;
  for (uint32_t k = 0; k < n; ++k) {
    if (off + 1 + 48 > eff.size())
      return false;
    const uint8_t tag = eff[off];
    specie::ledger::Word c{};
    std::copy(eff.begin() + off + 1, eff.begin() + off + 1 + 48, c.begin());
    off += 1 + 48;
    if (tag == 0x01) {
      specie::ledger::MembershipProof mp;
      if (!view.Prove(c.data(), mp))
        return false;
      tx.inputs.push_back({c, mp.index});
    } else {
      inserts.push_back(c);
    }
  }
  if (off != eff.size())
    return false;
  std::vector<uint64_t> slots;
  if (!view.PeekCreates(inserts.size(), slots))
    return false;
  for (std::size_t i = 0; i < inserts.size(); ++i)
    tx.outputs.push_back({inserts[i], slots[i]});
  out.txs.push_back(std::move(tx));
  return true;
}

inline bool ApplyEffectsAsPlaced(
    specie::ledger::CoinState& ref,
    std::span<const uint8_t> eff,
    // Applies an effects buffer to a durable CoinState as a placed block, returning root and record.
    specie::ledger::Word& root,
    std::vector<uint8_t>& record,
    specie::ledger::PlacedBlock& placed) {
  if (!PlacedBlockFromEffects(ref, eff, placed))
    return false;
  return ref.ApplyPlaced(placed, root, record) == specie::ledger::CoinStateStatus::OK;
}
inline bool ApplyEffectsAsPlaced(specie::ledger::CoinState& ref,
                                 std::span<const uint8_t> eff,
                                 specie::ledger::Word& root,
                                 std::vector<uint8_t>& record) {
  specie::ledger::PlacedBlock pb;
  return ApplyEffectsAsPlaced(ref, eff, root, record, pb);
}

}

#endif
