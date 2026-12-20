// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Encode recovery evidence in the authenticated wallet journal and passive backup.
#include "binding_record.hpp"
namespace specie::wallet {
void record_recovery_path(RecoveryLeafMap& into, const Path& path) {
  if (!path.valid())
    throw std::invalid_argument("invalid wallet signing coordinate");
  if (path.leaf >= DISASTER_LEAF_BEGIN)
    into[{path.change, path.index}].set(path.leaf - DISASTER_LEAF_BEGIN);
}

bool merge_recovery_leaves(RecoveryLeafMap& into, const RecoveryLeafMap& incoming) {
  for (const auto& entry : incoming)
    if (entry.first.first > 1)
      throw std::invalid_argument("invalid recovery observation branch");
  bool changed = false;
  for (const auto& [address, bits] : incoming) {
    if (bits.none())
      continue;
    auto& local = into[address];
    if ((bits & ~local).any()) {
      local |= bits;
      changed = true;
    }
  }
  return changed;
}

static constexpr size_t bitmap_bytes = RecoveryLeafSet{}.size() / 8;
static_assert(bitmap_bytes == 2048);
void append_recovery_leaves(std::vector<uint8_t>& out, const RecoveryLeafMap& leaves) {
  for (const auto& [address, bits] : leaves) {
    if (address.first > 1 || bits.none())
      throw std::invalid_argument("invalid recovery leaf record");
    for (const uint32_t word : {address.first, address.second})
      for (unsigned shift = 0; shift < 32; shift += 8)
        out.push_back(uint8_t(word >> shift));
    for (size_t byte = 0; byte < bitmap_bytes; ++byte) {
      uint8_t value = 0;
      for (size_t bit = 0; bit < 8; ++bit)
        if (bits.test(byte * 8 + bit))
          value |= uint8_t(1u << bit);
      out.push_back(value);
    }
  }
}

std::optional<RecoveryLeafMap> read_recovery_leaves(const uint8_t* p, const uint8_t* end) {
  if (size_t(end - p) % (8 + bitmap_bytes) != 0)
    return std::nullopt;
  const auto word = [&]() {
    uint32_t v = 0;
    for (unsigned shift = 0; shift < 32; shift += 8)
      v |= uint32_t(*p++) << shift;
    return v;
  };
  RecoveryLeafMap leaves;
  while (p != end) {
    const auto branch = word();
    const auto index = word();
    const auto [it, inserted] = leaves.try_emplace({branch, index});
    if (branch > 1 || !inserted)
      return std::nullopt;
    for (size_t byte = 0; byte < bitmap_bytes; ++byte) {
      const auto value = *p++;
      for (size_t bit = 0; bit < 8; ++bit)
        if (value & (1u << bit))
          it->second.set(byte * 8 + bit);
    }
    if (it->second.none())
      return std::nullopt;
  }
  return leaves;
}
}
