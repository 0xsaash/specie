// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Encrypted vault holding the wallet's signing bindings, pending leaf allocations and leaf
// ranges, with the merge rules used to combine replicas from several devices.
// The vault key is derived from the BIP39 seed; contents are sealed with XChaCha20-Poly1305.
// Merging never overwrites a binding or range it already holds and reports conflicts.

#include "specie/wallet/vault.h"

#include <algorithm>
#include <set>

#include <sodium.h>

#include <cstring>
#include <stdexcept>

#include "specie/wallet/abi.h"
#include "specie/wallet/secure_wipe.h"
#include "specie/wallet/sha256.h"

namespace specie::wallet {

namespace {

constexpr char PT_MAGIC[8] = {'S', 'P', 'C', 'V', 'L', 'T', 'P', 'F'};
constexpr char BLOB_MAGIC[8] = {'S', 'P', 'C', 'V', 'A', 'U', 'L', 'F'};
constexpr uint32_t KB_P = 0x7f000001u;

void put_u32(std::vector<uint8_t>& v, uint32_t x) {
  for (int i = 0; i < 4; i++)
    v.push_back(uint8_t(x >> (8 * i)));
}
uint32_t get_u32(const uint8_t* p) {
  uint32_t x = 0;
  for (int i = 0; i < 4; i++)
    x |= uint32_t(p[i]) << (8 * i);
  return x;
}

std::vector<uint8_t> serialize_content(const VaultContent& c) {
  std::vector<uint8_t> v(PT_MAGIC, PT_MAGIC + 8);
  put_u32(v, uint32_t(c.bindings.size()));
  for (const auto& [path, b] : c.bindings) {
    put_u32(v, path.change);
    put_u32(v, path.index);
    put_u32(v, path.leaf);
    v.insert(v.end(), b.dig.begin(), b.dig.end());
    const auto rb = b.replay.serialize();
    put_u32(v, uint32_t(rb.size()));
    v.insert(v.end(), rb.begin(), rb.end());
  }
  put_u32(v, uint32_t(c.pending_allocs.size()));
  for (const auto& p : c.pending_allocs) {
    put_u32(v, p.change);
    put_u32(v, p.index);
    put_u32(v, p.leaf);
  }
  put_u32(v, uint32_t(c.ranges.size()));
  for (const auto& r : c.ranges) {
    put_u32(v, uint32_t(r.device_id.size()));
    v.insert(v.end(), r.device_id.begin(), r.device_id.end());
    put_u32(v, r.change);
    put_u32(v, uint32_t(r.range.lo));
    put_u32(v, uint32_t(r.range.hi));
  }
  return v;
}

std::optional<VaultContent> parse_content(const std::vector<uint8_t>& v) {
  if (v.size() < 8 + 4)
    return std::nullopt;
  if (std::memcmp(v.data(), PT_MAGIC, 8) != 0)
    return std::nullopt;
  VaultContent c;
  const uint8_t* p = v.data() + 8;
  const uint8_t* end = v.data() + v.size();
  auto need = [&](size_t n) { return p + n <= end; };
  auto read_path = [&](Path& path) -> bool {
    if (!need(12))
      return false;
    path.change = get_u32(p);
    p += 4;
    path.index = get_u32(p);
    p += 4;
    path.leaf = get_u32(p);
    p += 4;
    return true;
  };
  if (!need(4))
    return std::nullopt;
  uint32_t nb = get_u32(p);
  p += 4;
  for (uint32_t i = 0; i < nb; i++) {
    Path path;
    if (!read_path(path))
      return std::nullopt;
    if (!need(48 + 4))
      return std::nullopt;
    Binding b;
    std::memcpy(b.dig.data(), p, 48);
    p += 48;
    uint32_t rblen = get_u32(p);
    p += 4;
    if (!need(rblen))
      return std::nullopt;
    auto rb = ReplayBlob::deserialize(std::vector<uint8_t>(p, p + rblen));
    if (!rb)
      return std::nullopt;
    b.replay = *rb;
    p += rblen;
    c.bindings[path] = std::move(b);
  }
  if (!need(4))
    return std::nullopt;
  uint32_t np = get_u32(p);
  p += 4;
  for (uint32_t i = 0; i < np; i++) {
    Path path;
    if (!read_path(path))
      return std::nullopt;
    c.pending_allocs.push_back(path);
  }
  if (!need(4))
    return std::nullopt;
  uint32_t nr = get_u32(p);
  p += 4;
  for (uint32_t i = 0; i < nr; i++) {
    if (!need(4))
      return std::nullopt;
    uint32_t dlen = get_u32(p);
    p += 4;
    if (!need(dlen))
      return std::nullopt;
    RangeRecord r;
    r.device_id.assign(reinterpret_cast<const char*>(p), dlen);
    p += dlen;
    if (!need(12))
      return std::nullopt;
    r.change = get_u32(p);
    p += 4;
    r.range.lo = get_u32(p);
    p += 4;
    r.range.hi = get_u32(p);
    p += 4;
    if (r.device_id.empty() || r.change > 1 || !r.range.valid())
      return std::nullopt;
    c.ranges.push_back(std::move(r));
  }
  if (p != end)
    return std::nullopt;
  return c;
}

}

std::array<uint8_t, 48> derive_vault_key(const std::array<uint8_t, 64>& bip39) {
  std::array<uint8_t, 48> half{};
  ScopeWipe _half(half);
  for (int i = 0; i < 8; i++) {
    uint32_t vv = uint32_t(bip39[32 + 4 * i]) | (uint32_t(bip39[32 + 4 * i + 1]) << 8) |
                  (uint32_t(bip39[32 + 4 * i + 2]) << 16) | (uint32_t(bip39[32 + 4 * i + 3]) << 24);
    vv %= KB_P;
    for (int k = 0; k < 4; k++)
      half[4 * i + k] = uint8_t(vv >> (8 * k));
  }
  std::array<uint8_t, 48> dom{};
  for (int k = 0; k < 4; k++)
    dom[k] = uint8_t(DOM_VLT >> (8 * k));
  std::array<uint8_t, 48> le{};
  ScopeWipe _le(le);
  if (specie_hash_h2(half.data(), dom.data(), le.data()) != SPECIE_SIG_VALID)
    throw std::runtime_error("derive_vault_key: h2 failed");
  std::array<uint8_t, 48> out{};
  for (int i = 0; i < 12; i++)
    for (int k = 0; k < 4; k++)
      out[4 * i + k] = le[4 * i + (3 - k)];
  return out;
}

std::vector<uint8_t> Vault::encode_ranges(const std::vector<RangeRecord>& ranges) {
  VaultContent content;
  content.ranges = ranges;
  return serialize_content(content);
}

std::optional<std::vector<RangeRecord>> Vault::decode_ranges(const std::vector<uint8_t>& bytes) {
  auto content = parse_content(bytes);
  if (!content || content->ranges.empty() || !content->bindings.empty() || !content->pending_allocs.empty())
    return std::nullopt;
  return std::move(content->ranges);
}

std::vector<uint8_t> Vault::seal(const std::array<uint8_t, 48>& vault_key, const VaultContent& content) {
  if (sodium_init() < 0)
    throw std::runtime_error("Vault::seal: sodium_init failed");
  std::vector<uint8_t> vkbytes(vault_key.begin(), vault_key.end());
  ScopeWipe _vk(vkbytes);
  auto key = sha256(vkbytes);
  ScopeWipe _k(key);
  std::vector<uint8_t> blob(BLOB_MAGIC, BLOB_MAGIC + 8);
  uint8_t nonce[crypto_aead_xchacha20poly1305_ietf_NPUBBYTES];
  randombytes_buf(nonce, sizeof nonce);
  blob.insert(blob.end(), nonce, nonce + sizeof nonce);
  std::vector<uint8_t> pt = serialize_content(content);
  ScopeWipe _pt(pt);
  std::vector<uint8_t> ct(pt.size() + crypto_aead_xchacha20poly1305_ietf_ABYTES);
  unsigned long long ctlen = 0;
  crypto_aead_xchacha20poly1305_ietf_encrypt(ct.data(),
                                             &ctlen,
                                             pt.data(),
                                             pt.size(),
                                             blob.data(),
                                             blob.size(),
                                             nullptr,
                                             nonce,
                                             key.data());
  ct.resize(ctlen);
  blob.insert(blob.end(), ct.begin(), ct.end());
  return blob;
}

std::optional<VaultContent> Vault::open(const std::array<uint8_t, 48>& vault_key, const std::vector<uint8_t>& blob) {
  if (sodium_init() < 0)
    return std::nullopt;
  constexpr size_t HDR = 8 + crypto_aead_xchacha20poly1305_ietf_NPUBBYTES;
  if (blob.size() < HDR + crypto_aead_xchacha20poly1305_ietf_ABYTES || std::memcmp(blob.data(), BLOB_MAGIC, 8) != 0)
    return std::nullopt;
  std::vector<uint8_t> vkbytes(vault_key.begin(), vault_key.end());
  ScopeWipe _vk(vkbytes);
  auto key = sha256(vkbytes);
  ScopeWipe _k(key);
  const uint8_t* nonce = blob.data() + 8;
  const uint8_t* ct = blob.data() + HDR;
  const size_t ctlen = blob.size() - HDR;
  std::vector<uint8_t> pt(ctlen);
  ScopeWipe _pt(pt);
  unsigned long long ptlen = 0;
  if (crypto_aead_xchacha20poly1305_ietf_decrypt(pt.data(),
                                                 &ptlen,
                                                 nullptr,
                                                 ct,
                                                 ctlen,
                                                 blob.data(),
                                                 HDR,
                                                 nonce,
                                                 key.data()) != 0)
    return std::nullopt;
  pt.resize(ptlen);
  return parse_content(pt);
}

std::vector<MergeConflict> Vault::merge(VaultContent& into,
                                        const VaultContent& incoming,
                                        std::vector<RangeConflict>* out_range_conflicts) {
  std::vector<MergeConflict> conflicts;
  for (const auto& [path, b] : incoming.bindings) {
    auto it = into.bindings.find(path);
    if (it == into.bindings.end()) {
      into.bindings[path] = b;
    } else if (it->second.dig != b.dig) {
      conflicts.push_back(MergeConflict{path, it->second.dig, b.dig});
    }
  }
  for (const auto& p : incoming.pending_allocs) {
    bool have = false;
    for (const auto& q : into.pending_allocs)
      if (q == p) {
        have = true;
        break;
      }
    if (!have)
      into.pending_allocs.push_back(p);
  }

  std::vector<RangeConflict> rconf;
  for (const auto& in_r : incoming.ranges) {
    bool held = false;
    for (const auto& x : into.ranges)
      if (x.change == in_r.change && x.device_id == in_r.device_id && x.range.lo == in_r.range.lo &&
          x.range.hi == in_r.range.hi) {
        held = true;
        break;
      }
    if (held)
      continue;
    for (const auto& ex : into.ranges)
      if (ranges_conflict(ex, in_r))
        rconf.push_back(RangeConflict{in_r.change, ex.device_id, in_r.device_id, ex.range, in_r.range});
    into.ranges.push_back(in_r);
  }
  if (!rconf.empty()) {
    // Range conflicts are safety-critical evidence of overlapping leaf grants and are never
    // dropped silently; a caller without a conflict sink gets an exception.
    if (!out_range_conflicts)
      throw UnhandledRangeConflict();
    out_range_conflicts->insert(out_range_conflicts->end(), rconf.begin(), rconf.end());
  }
  return conflicts;
}

std::vector<RangeRecord> Vault::usable_after_conflicts(const std::vector<RangeRecord>& claims,
                                                       const std::vector<RangeConflict>& conflicts) {
  if (conflicts.empty())
    return claims;
  std::set<uint32_t> frozen;
  for (const auto& c : conflicts)
    frozen.insert(c.change);
  std::vector<RangeRecord> out;
  for (const auto& r : claims)
    if (!frozen.count(r.change))
      out.push_back(r);
  return out;
}

}
