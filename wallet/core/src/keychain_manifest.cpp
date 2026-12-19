// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Binary codec for the keychain manifest: network, account, active index, leaf range and owner roots.
// Layout is magic, version, network byte, account, active index, range bounds, root count, the roots
// (branch, index and 48-byte owner each), then a SHA-256 checksum over everything before it.
// Decoding rejects a bad magic, version, checksum, unknown network byte, length overrun or trailing
// bytes, so a corrupt manifest never silently selects a network.

#include "specie/wallet/keychain_manifest.h"

#include "specie/wallet/address.h"
#include "specie/wallet/sha256.h"

#include <cstring>
#include <set>

namespace specie::wallet {

namespace {

constexpr uint8_t MAGIC[8] = {'u', 'c', 'm', 'a', 'n', 'i', 'f', '1'};
constexpr uint8_t VER = 2;
constexpr size_t HDR = 8 + 1 + 1 + 4 + 4 + 8 + 8 + 4;
constexpr size_t ROOT_LEN = 1 + 4 + 48;
constexpr size_t CK_LEN = 32;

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

uint8_t net_to_u8(Network n) {
  switch (n) {
  case Network::Mainnet:
    return 0;
  case Network::Testnet:
    return 1;
  default:
    return 2;
  }
}
std::optional<Network> u8_to_net(uint8_t b) {
  switch (b) {
  case 0:
    return Network::Mainnet;
  case 1:
    return Network::Testnet;
  case 2:
    return Network::Regtest;
  default:
    return std::nullopt;
  }
}

}

// Encodes a manifest with a trailing SHA-256 checksum.
std::vector<uint8_t> serialize_manifest(const KeychainManifest& m) {
  std::vector<uint8_t> v;
  v.reserve(HDR + m.roots.size() * ROOT_LEN + CK_LEN);
  v.insert(v.end(), MAGIC, MAGIC + 8);
  v.push_back(VER);
  v.push_back(net_to_u8(m.net));
  put_u32(v, m.account);
  put_u32(v, m.active_index);
  put_u64(v, m.range_lo);
  put_u64(v, m.range_hi);
  put_u32(v, uint32_t(m.roots.size()));
  for (const auto& r : m.roots) {
    v.push_back(r.change);
    put_u32(v, r.index);
    v.insert(v.end(), r.owner.begin(), r.owner.end());
  }
  const auto ck = sha256(v);
  v.insert(v.end(), ck.begin(), ck.end());
  return v;
}

// Decodes a manifest, returning nullopt on any malformed or tampered input.
std::optional<KeychainManifest> deserialize_manifest(const std::vector<uint8_t>& v) {
  if (v.size() < HDR + CK_LEN)
    return std::nullopt;
  if (std::memcmp(v.data(), MAGIC, 8) != 0)
    return std::nullopt;
  if (v[8] != VER)
    return std::nullopt;
  const auto ck = sha256(std::vector<uint8_t>(v.begin(), v.end() - CK_LEN));
  if (std::memcmp(ck.data(), v.data() + v.size() - CK_LEN, CK_LEN) != 0)
    return std::nullopt;

  KeychainManifest m;
  const uint8_t* p = v.data() + 9;
  auto net = u8_to_net(*p);
  p += 1;
  if (!net)
    return std::nullopt;
  m.net = *net;
  m.account = get_u32(p);
  p += 4;
  m.active_index = get_u32(p);
  p += 4;
  m.range_lo = get_u64(p);
  p += 8;
  m.range_hi = get_u64(p);
  p += 8;
  const uint32_t n = get_u32(p);
  p += 4;

  const uint8_t* const end = v.data() + v.size() - CK_LEN;
  if (size_t(end - p) != uint64_t(n) * ROOT_LEN)
    return std::nullopt;
  std::set<std::pair<uint8_t, uint32_t>> paths;
  for (uint32_t i = 0; i < n; ++i) {
    ManifestRoot r;
    r.change = *p++;
    r.index = get_u32(p);
    if (r.change > 1 || !paths.emplace(r.change, r.index).second)
      return std::nullopt;
    p += 4;
    std::memcpy(r.owner.data(), p, 48);
    p += 48;
    if (!canonical_word(r.owner))
      return std::nullopt;
    m.roots.push_back(r);
  }
  if (p != end)
    return std::nullopt;
  return m;
}

}
