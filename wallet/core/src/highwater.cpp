// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Persistence for the wallet's anti-rollback high-water file (keys/highwater).
// It records, per (change, index) address, the highest one-time signing leaf used, plus the scan
// position, in a single keyed-MAC-protected record. Loading fails closed: only an absent file counts
// as empty, so a truncated, corrupt or unreadable file cannot erase the floor and allow leaf reuse.

#include "specie/wallet/highwater.h"
#include "specie/wallet/leaf_cursor.h"

#include <cstring>
#include <stdexcept>

#include "specie/wallet/atomic_file.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/wallet_mac.h"

namespace specie::wallet {

namespace {

bool valid_floor(uint32_t branch, uint64_t cursor) {
  return branch <= 1 && cursor <= LEAF_CAPACITY;
}

constexpr char MAGIC[8] = {'S', 'P', 'C', 'H', 'W', 'T', 'R', '1'};

void put_u32(std::vector<uint8_t>& v, uint32_t x) {
  for (int i = 0; i < 4; i++)
    v.push_back(uint8_t(x >> (8 * i)));
}
void put_u64(std::vector<uint8_t>& v, uint64_t x) {
  for (int i = 0; i < 8; i++)
    v.push_back(uint8_t(x >> (8 * i)));
}
uint32_t get_u32(const uint8_t* p) {
  uint32_t x = 0;
  for (int i = 0; i < 4; i++)
    x |= uint32_t(p[i]) << (8 * i);
  return x;
}
uint64_t get_u64(const uint8_t* p) {
  uint64_t x = 0;
  for (int i = 0; i < 8; i++)
    x |= uint64_t(p[i]) << (8 * i);
  return x;
}

}

// Returns the shared wallet MAC key; byte-identical to the key used for the high-water file.
std::array<uint8_t, 32> highwater_mac_key(const std::function<Seed(const Path&)>& seed_for) {
  return wallet_mac_key(seed_for);
}

std::vector<uint8_t> highwater_serialize(const HighWater& h, const std::function<Seed(const Path&)>& seed_for) {
  std::vector<uint8_t> v(MAGIC, MAGIC + 8);
  put_u64(v, h.birthday);
  put_u64(v, h.last_scanned_height);
  v.insert(v.end(), h.last_scanned_hash.begin(), h.last_scanned_hash.end());
  if (h.hw.size() > UINT32_MAX)
    throw std::invalid_argument("too many wallet signing floors");
  put_u32(v, uint32_t(h.hw.size()));
  for (const auto& [key, leaf] : h.hw) {
    if (!valid_floor(key.first, leaf))
      throw std::invalid_argument("invalid address or cursor in wallet signing floors");
    put_u32(v, key.first);
    put_u32(v, key.second);
    put_u64(v, leaf);
  }
  wallet_mac_append(v, seed_for);
  return v;
}

std::optional<HighWater> highwater_deserialize(const std::vector<uint8_t>& b,
                                               const std::function<Seed(const Path&)>& seed_for) {
  std::vector<uint8_t> body = b;
  if (!wallet_mac_verify_strip(body, seed_for))
    return std::nullopt;
  const size_t signed_len = body.size();
  if (signed_len < 8 + 8 + 8 + 48 + 4)
    return std::nullopt;
  if (std::memcmp(body.data(), MAGIC, 8) != 0)
    return std::nullopt;

  HighWater h;
  size_t p = 8;
  auto need = [&](size_t n) { return p + n <= signed_len; };
  if (!need(8 + 8 + 48 + 4))
    return std::nullopt;
  h.birthday = get_u64(&body[p]);
  p += 8;
  h.last_scanned_height = get_u64(&body[p]);
  p += 8;
  std::memcpy(h.last_scanned_hash.data(), &body[p], 48);
  p += 48;
  const uint32_t count = get_u32(&body[p]);
  p += 4;
  for (uint32_t i = 0; i < count; i++) {
    if (!need(4 + 4 + 8))
      return std::nullopt;
    const uint32_t change = get_u32(&body[p]);
    p += 4;
    const uint32_t index = get_u32(&body[p]);
    p += 4;
    const uint64_t leaf = get_u64(&body[p]);
    p += 8;
    if (!valid_floor(change, leaf) || !h.hw.emplace(std::make_pair(change, index), leaf).second)
      return std::nullopt;
  }
  if (p != signed_len)
    return std::nullopt;
  return h;
}

std::optional<HighWater> highwater_load(const std::string& path, const std::function<Seed(const Path&)>& seed_for) {
  std::vector<uint8_t> buf;
  if (path.empty())
    return std::nullopt;
  const ReadStatus rs = read_file_status(path, buf);
  if (rs == ReadStatus::Absent)
    return std::nullopt;
  if (rs == ReadStatus::Unreadable)
    throw std::runtime_error(
        "keys/highwater exists but is UNREADABLE (a symlink, a permission denial, or a non-file at the path) "
        "— refusing to load it as an empty floor (that would erase the anti-rollback high-water and let a "
        "used one-time leaf re-sign -> theft). Restore the real file.");
  // A present file that fails MAC or parse is tamper: throw, never return empty, or truncating
  // the file would erase the floor and let a used one-time leaf sign again.
  auto h = highwater_deserialize(buf, seed_for);
  if (!h)
    throw std::runtime_error(
        "keys/highwater failed its keyed MAC or parse — tampered or corrupt; refusing to load (a truncated "
        "high-water would erase the anti-rollback floor and let a used one-time leaf re-sign -> theft). "
        "Restore from backup or rescan to rebuild it.");
  return h;
}

void highwater_store(const std::string& path, const HighWater& h, const std::function<Seed(const Path&)>& seed_for) {
  if (path.empty())
    return;
  atomic_write(path, highwater_serialize(h, seed_for));
}

}
