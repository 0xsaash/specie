// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Encrypted vault holding the wallet's signing bindings, pending leaf allocations and leaf
// ranges, with the merge rules used to combine replicas from several devices.
// The vault key is derived from the BIP39 seed; contents are sealed with XChaCha20-Poly1305.
// Merging never overwrites a binding or range it already holds and reports conflicts.

#include "binding_record.hpp"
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
constexpr char WRITER_MAGIC[8] = {'S', 'P', 'C', 'V', 'L', 'T', 'W', '3'};
constexpr char LOCAL_MAGIC[8] = {'S', 'P', 'C', 'V', 'L', 'T', 'L', '1'};
constexpr char BLOB_MAGIC[8] = {'S', 'P', 'C', 'V', 'A', 'U', 'L', '2'};
constexpr char UNSCOPED_MAGIC[8] = {'S', 'P', 'C', 'V', 'A', 'U', 'L', 'F'};
using ScopeTag = std::array<uint8_t, 16>;
constexpr size_t NONCE_SIZE = crypto_aead_xchacha20poly1305_ietf_NPUBBYTES;
constexpr size_t TAG_OFFSET = sizeof(BLOB_MAGIC) + NONCE_SIZE;
constexpr size_t HEADER_SIZE = TAG_OFFSET + ScopeTag{}.size();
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

void put_u64(std::vector<uint8_t>& out, uint64_t value) {
  put_u32(out, uint32_t(value));
  put_u32(out, uint32_t(value >> 32));
}

uint64_t get_u64(const uint8_t* p) {
  return uint64_t(get_u32(p)) | (uint64_t(get_u32(p + 4)) << 32);
}

void put_sequence(std::vector<uint8_t>& out, const std::string& id, uint64_t sequence) {
  if (id.empty() || id.size() > UINT32_MAX || sequence == 0)
    throw std::invalid_argument("invalid vault writer or sequence");
  put_u32(out, uint32_t(id.size()));
  out.insert(out.end(), id.begin(), id.end());
  put_u64(out, sequence);
}

bool read_sequence(const uint8_t*& p, const uint8_t* end, std::string& id, uint64_t& sequence) {
  if (end - p < 12)
    return false;
  const auto size = get_u32(p);
  if (!size || size > size_t(end - p - 12))
    return false;
  p += 4;
  id.assign(reinterpret_cast<const char*>(p), size);
  p += size;
  sequence = get_u64(p);
  p += 8;
  return sequence != 0;
}

std::vector<uint8_t> serialize_content(const VaultContent& c) {
  const auto* magic = c.writer ? WRITER_MAGIC : PT_MAGIC;
  std::vector<uint8_t> v(magic, magic + 8);
  if (c.writer) {
    const auto& w = *c.writer;
    if (w.scanned_height < -1 || (w.scanned_height == -1 && w.scanned_hash != Hash{}))
      throw std::invalid_argument("invalid vault scan checkpoint");
    put_sequence(v, w.device_id, w.sequence);
    put_u64(v, uint64_t(w.scanned_height));
    v.insert(v.end(), w.scanned_hash.begin(), w.scanned_hash.end());
  }
  auto reserved = c.recovery_leaves;
  put_u32(v, uint32_t(c.bindings.size()));
  for (const auto& [path, b] : c.bindings) {
    record_recovery_path(reserved, path);
    put_u32(v, path.change);
    put_u32(v, path.index);
    put_u32(v, path.leaf);
    append_binding_record(v, b);
  }
  put_u32(v, uint32_t(c.pending_allocs.size()));
  for (const auto& p : c.pending_allocs) {
    if (!p.valid() || p.leaf != 0)
      throw std::invalid_argument("invalid pending address allocation");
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
  if (c.writer) {
    append_signing_freezes(v, c.freezes);
    append_recovery_leaves(v, reserved);
  }
  return v;
}

std::optional<VaultContent> parse_content(const std::vector<uint8_t>& v, bool writer_snapshot) {
  if (v.size() < 8 + 4)
    return std::nullopt;
  if (std::memcmp(v.data(), writer_snapshot ? WRITER_MAGIC : PT_MAGIC, 8) != 0)
    return std::nullopt;
  VaultContent c;
  const uint8_t* p = v.data() + 8;
  const uint8_t* end = v.data() + v.size();
  auto need = [&](size_t n) { return n <= size_t(end - p); };
  if (writer_snapshot) {
    VaultWriter w;
    if (!read_sequence(p, end, w.device_id, w.sequence) || !need(8 + w.scanned_hash.size()))
      return std::nullopt;
    const auto height = get_u64(p);
    if (height > INT64_MAX && height != UINT64_MAX)
      return std::nullopt;
    w.scanned_height = height == UINT64_MAX ? -1 : int64_t(height);
    p += 8;
    std::copy_n(p, w.scanned_hash.size(), w.scanned_hash.begin());
    p += w.scanned_hash.size();
    if (w.scanned_height == -1 && w.scanned_hash != Hash{})
      return std::nullopt;
    c.writer = std::move(w);
  }
  auto read_path = [&](Path& path) -> bool {
    if (!need(12))
      return false;
    path.change = get_u32(p);
    p += 4;
    path.index = get_u32(p);
    p += 4;
    path.leaf = get_u32(p);
    p += 4;
    return path.valid();
  };
  if (!need(4))
    return std::nullopt;
  uint32_t nb = get_u32(p);
  p += 4;
  for (uint32_t i = 0; i < nb; i++) {
    Path path;
    if (!read_path(path))
      return std::nullopt;
    auto binding = read_binding_record(p, end);
    if (!binding || !c.bindings.emplace(path, std::move(*binding)).second)
      return std::nullopt;
  }
  if (!need(4))
    return std::nullopt;
  uint32_t np = get_u32(p);
  p += 4;
  for (uint32_t i = 0; i < np; i++) {
    Path path;
    if (!read_path(path) || path.leaf != 0)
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
    if (!r.valid())
      return std::nullopt;
    c.ranges.push_back(std::move(r));
  }
  if (writer_snapshot) {
    auto freezes = read_signing_freezes(p, end);
    if (!freezes)
      return std::nullopt;
    c.freezes = std::move(*freezes);
    auto leaves = read_recovery_leaves(p, end);
    if (!leaves)
      return std::nullopt;
    c.recovery_leaves = std::move(*leaves);
    for (const auto& entry : c.bindings)
      record_recovery_path(c.recovery_leaves, entry.first);
  } else if (p != end) {
    return std::nullopt;
  }
  return c;
}

}

std::array<uint8_t, 32> seed_fingerprint(const std::array<uint8_t, 64>& seed) {
  std::vector<uint8_t> bytes{'S', 'P', 'C', 'S', 'E', 'E', 'D', 'F', 'P'};
  bytes.insert(bytes.end(), seed.begin(), seed.end());
  ScopeWipe wipe(bytes);
  return sha256(bytes);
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

std::vector<uint8_t> Vault::encode_ranges(const std::vector<RangeRecord>& ranges, const VaultSequences& sequences) {
  VaultContent content;
  content.ranges = ranges;
  auto claims = serialize_content(content);
  std::vector<uint8_t> out(LOCAL_MAGIC, LOCAL_MAGIC + 8);
  put_u32(out, uint32_t(sequences.size()));
  for (const auto& [id, seq] : sequences)
    put_sequence(out, id, seq);
  out.insert(out.end(), claims.begin(), claims.end());
  return out;
}

std::optional<std::vector<RangeRecord>> Vault::decode_ranges(const std::vector<uint8_t>& bytes,
                                                             VaultSequences& sequences) {
  if (bytes.size() < 12)
    return std::nullopt;
  const uint8_t* p = bytes.data();
  const uint8_t* end = p + bytes.size();
  VaultSequences seen;
  if (std::memcmp(p, LOCAL_MAGIC, 8) != 0)
    return std::nullopt;
  const auto count = get_u32(p + 8);
  p += 12;
  for (uint32_t i = 0; i < count; ++i) {
    std::string id;
    uint64_t seq;
    if (!read_sequence(p, end, id, seq) || !seen.emplace(id, seq).second)
      return std::nullopt;
  }
  auto content = parse_content(std::vector<uint8_t>(p, end), false);
  if (!content || !content->bindings.empty() || !content->pending_allocs.empty())
    return std::nullopt;
  sequences = std::move(seen);
  return std::move(content->ranges);
}

// A fresh nonce also keeps the public selector from linking separate exports.
static ScopeTag vault_scope_tag(const Seed& key, VaultScope scope, const uint8_t* nonce) {
  std::vector<uint8_t> identity(BLOB_MAGIC, BLOB_MAGIC + sizeof(BLOB_MAGIC));
  identity.insert(identity.end(), nonce, nonce + NONCE_SIZE);
  identity.insert(identity.end(), scope.fingerprint.begin(), scope.fingerprint.end());
  identity.push_back(static_cast<uint8_t>(scope.network));
  put_u32(identity, scope.account);
  ScopeTag tag;
  if (sodium_init() < 0 ||
      crypto_generichash(tag.data(), tag.size(), identity.data(), identity.size(), key.data(), key.size()) != 0)
    throw std::runtime_error("could not compute the vault scope");
  return tag;
}

VaultScopeMatch Vault::scope_match(const Seed& key, VaultScope scope, const std::vector<uint8_t>& blob) {
  if (blob.size() < sizeof(BLOB_MAGIC))
    return VaultScopeMatch::Unrelated;
  if (std::memcmp(blob.data(), UNSCOPED_MAGIC, sizeof(UNSCOPED_MAGIC)) == 0)
    return VaultScopeMatch::Indeterminate;
  if (std::memcmp(blob.data(), BLOB_MAGIC, sizeof(BLOB_MAGIC)) != 0)
    return VaultScopeMatch::Unrelated;
  if (blob.size() < HEADER_SIZE)
    return VaultScopeMatch::Indeterminate;
  const auto tag = vault_scope_tag(key, scope, blob.data() + sizeof(BLOB_MAGIC));
  return std::equal(tag.begin(), tag.end(), blob.begin() + TAG_OFFSET) ? VaultScopeMatch::Matching
                                                                       : VaultScopeMatch::Unrelated;
}

std::vector<uint8_t> Vault::seal(const std::array<uint8_t, 48>& vault_key,
                                 VaultScope scope,
                                 const VaultContent& content) {
  if (!content.writer)
    throw std::invalid_argument("vault snapshot requires a writer checkpoint");
  if (sodium_init() < 0)
    throw std::runtime_error("Vault::seal: sodium_init failed");
  std::vector<uint8_t> vkbytes(vault_key.begin(), vault_key.end());
  ScopeWipe _vk(vkbytes);
  auto key = sha256(vkbytes);
  ScopeWipe _k(key);
  std::vector<uint8_t> blob(BLOB_MAGIC, BLOB_MAGIC + sizeof(BLOB_MAGIC));
  uint8_t nonce[NONCE_SIZE];
  randombytes_buf(nonce, sizeof nonce);
  blob.insert(blob.end(), nonce, nonce + sizeof nonce);
  const auto tag = vault_scope_tag(vault_key, scope, nonce);
  blob.insert(blob.end(), tag.begin(), tag.end());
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

std::optional<VaultContent> Vault::open(const std::array<uint8_t, 48>& vault_key,
                                        VaultScope scope,
                                        const std::vector<uint8_t>& blob) {
  if (sodium_init() < 0)
    return std::nullopt;
  if (blob.size() < HEADER_SIZE + crypto_aead_xchacha20poly1305_ietf_ABYTES ||
      scope_match(vault_key, scope, blob) != VaultScopeMatch::Matching)
    return std::nullopt;
  std::vector<uint8_t> vkbytes(vault_key.begin(), vault_key.end());
  ScopeWipe _vk(vkbytes);
  auto key = sha256(vkbytes);
  ScopeWipe _k(key);
  const uint8_t* nonce = blob.data() + sizeof(BLOB_MAGIC);
  const uint8_t* ct = blob.data() + HEADER_SIZE;
  const size_t ctlen = blob.size() - HEADER_SIZE;
  std::vector<uint8_t> pt(ctlen);
  ScopeWipe _pt(pt);
  unsigned long long ptlen = 0;
  if (crypto_aead_xchacha20poly1305_ietf_decrypt(pt.data(),
                                                 &ptlen,
                                                 nullptr,
                                                 ct,
                                                 ctlen,
                                                 blob.data(),
                                                 HEADER_SIZE,
                                                 nonce,
                                                 key.data()) != 0)
    return std::nullopt;
  pt.resize(ptlen);
  return parse_content(pt, true);
}

std::vector<MergeConflict> Vault::merge(VaultContent& into,
                                        const VaultContent& incoming,
                                        std::vector<RangeConflict>* out_range_conflicts) {
  auto observations = into.recovery_leaves;
  merge_recovery_leaves(observations, incoming.recovery_leaves);
  for (const auto& [path, binding] : incoming.bindings)
    record_recovery_path(observations, path);
  for (const auto& [path, binding] : into.bindings)
    record_recovery_path(observations, path);
  for (const auto& path : incoming.pending_allocs)
    if (!path.valid() || path.leaf != 0)
      throw std::invalid_argument("invalid pending address allocation");
  if (!incoming.freezes.valid())
    throw std::invalid_argument("invalid frozen wallet branch or address");
  auto ranges = into.ranges;
  std::vector<RangeConflict> rconf;
  for (const auto& in_r : incoming.ranges) {
    if (!in_r.valid())
      throw std::invalid_argument("invalid leaf range claim");
    bool held = false;
    for (const auto& x : ranges)
      if (x.change == in_r.change && x.device_id == in_r.device_id && x.range.lo == in_r.range.lo &&
          x.range.hi == in_r.range.hi) {
        held = true;
        break;
      }
    if (held)
      continue;
    for (const auto& ex : ranges)
      if (ranges_conflict(ex, in_r))
        rconf.push_back(RangeConflict{in_r.change, ex.device_id, in_r.device_id, ex.range, in_r.range});
    ranges.push_back(in_r);
  }
  BindingMerge merged;
  try {
    merged = stage_binding_records(into.bindings, incoming.bindings);
  } catch (VaultReplayConflict& error) {
    error.freezes.owners.insert(incoming.freezes.owners.begin(), incoming.freezes.owners.end());
    error.freezes.branches.insert(incoming.freezes.branches.begin(), incoming.freezes.branches.end());
    for (const auto& conflict : rconf)
      error.freezes.branches.insert(conflict.change);
    error.recovery_leaves = std::move(observations);
    throw;
  }
  if (!rconf.empty() && !out_range_conflicts)
    throw UnhandledRangeConflict();
  merged.apply_to(into.bindings);
  into.ranges = std::move(ranges);
  into.recovery_leaves = std::move(observations);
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

  if (out_range_conflicts)
    out_range_conflicts->insert(out_range_conflicts->end(), rconf.begin(), rconf.end());
  into.freezes.branches.insert(incoming.freezes.branches.begin(), incoming.freezes.branches.end());
  into.freezes.owners.insert(incoming.freezes.owners.begin(), incoming.freezes.owners.end());
  for (const auto& conflict : merged.conflicts)
    into.freezes.owners.emplace(conflict.path.change, conflict.path.index);
  for (const auto& conflict : rconf)
    into.freezes.branches.insert(conflict.change);
  return std::move(merged.conflicts);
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
