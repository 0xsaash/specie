// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Bech32m address encoding and strict decoding for wallet owner roots.
// An address is the human-readable prefix for the network (spc, tspc, rspc) followed by the 48-byte
// owner root as 77 five-bit groups and a Bech32m checksum.
// The decoder is strict: lowercase only, exact length, zero trailing pad bits, and every 32-bit
// limb of the owner root below the field modulus.

#include "specie/wallet/address.h"

#include <cstdint>
#include <stdexcept>
#include <vector>

namespace specie::wallet {

namespace {

const char* CHARSET = "qpzry9x8gf2tvdw0s3jn54khce6mua7l";
constexpr uint32_t BECH32M_CONST = 0x2bc8'30a3;
constexpr uint32_t P = 0x7F00'0001;

uint32_t polymod(const std::vector<uint8_t>& values) {
  const uint32_t gen[5] = {0x3b6a'57b2, 0x2650'8e6d, 0x1ea1'19fa, 0x3d42'33dd, 0x2a14'62b3};
  uint32_t chk = 1;
  for (uint8_t v : values) {
    uint32_t top = chk >> 25;
    chk = ((chk & 0x1ff'ffff) << 5) ^ uint32_t(v);
    for (int i = 0; i < 5; i++)
      if ((top >> i) & 1)
        chk ^= gen[i];
  }
  return chk;
}

std::vector<uint8_t> hrp_expand(const std::string& hrp) {
  std::vector<uint8_t> v;
  for (char c : hrp)
    v.push_back(uint8_t(c) >> 5);
  v.push_back(0);
  for (char c : hrp)
    v.push_back(uint8_t(c) & 31);
  return v;
}

// Decoding (pad=false) is strict: it rejects out-of-range values, a leftover group of at least
// `from` bits, and any non-zero trailing pad bits.
std::optional<std::vector<uint8_t>> convertbits(const std::vector<uint8_t>& data, int from, int to, bool pad) {
  uint32_t acc = 0;
  int bits = 0;
  std::vector<uint8_t> ret;
  uint32_t maxv = (uint32_t(1) << to) - 1;
  uint32_t max_from = (uint32_t(1) << from) - 1;
  for (uint8_t value : data) {
    if ((value & max_from) != value)
      return std::nullopt;
    acc = (acc << from) | value;
    bits += from;
    while (bits >= to) {
      bits -= to;
      ret.push_back(uint8_t((acc >> bits) & maxv));
    }
  }
  if (pad) {
    if (bits > 0)
      ret.push_back(uint8_t((acc << (to - bits)) & maxv));
  } else if (bits >= from || ((acc << (to - bits)) & maxv) != 0) {
    return std::nullopt;
  }
  return ret;
}

}

// The node's wire decoder refuses a non-canonical word, so every word the wallet signs over
// (bridge chain id and destination included) is checked here before a one-time leaf is bound.
// Returns true if every 32-bit limb of the 48-byte word is below the field modulus.
bool canonical_word(const OwnerRoot& w) {
  for (int i = 0; i < 12; i++) {
    uint32_t limb = uint32_t(w[i * 4]) | (uint32_t(w[i * 4 + 1]) << 8) | (uint32_t(w[i * 4 + 2]) << 16) |
                    (uint32_t(w[i * 4 + 3]) << 24);
    if (limb >= P)
      return false;
  }
  return true;
}

const char* hrp_for(Network net) {
  switch (net) {
  case Network::Mainnet:
    return "spc";
  case Network::Testnet:
    return "tspc";
  case Network::Regtest:
    return "rspc";
  }
  return "spc";
}

std::string bech32m_encode(const std::string& hrp, const std::vector<uint8_t>& data5) {
  std::vector<uint8_t> values = hrp_expand(hrp);
  values.insert(values.end(), data5.begin(), data5.end());
  for (int i = 0; i < 6; i++)
    values.push_back(0);
  uint32_t pm = polymod(values) ^ BECH32M_CONST;

  std::string out = hrp + "1";
  for (uint8_t d : data5) {
    if (d >= 32)
      throw std::invalid_argument("bech32m_encode: data value out of 5-bit range (0..31)");
    out += CHARSET[d];
  }
  for (int i = 0; i < 6; i++)
    out += CHARSET[(pm >> (5 * (5 - i))) & 31];
  return out;
}

std::string encode_address(Network net, const OwnerRoot& owner) {
  std::vector<uint8_t> data8(owner.begin(), owner.end());
  return bech32m_encode(hrp_for(net), *convertbits(data8, 8, 5, true));
}

std::optional<OwnerRoot> decode_address(Network net, const std::string& addr) {
  std::string hrp = hrp_for(net);
  for (char c : addr)
    if (c >= 'A' && c <= 'Z')
      return std::nullopt;
  if (addr.size() < hrp.size() + 1 || addr.compare(0, hrp.size(), hrp) != 0 || addr[hrp.size()] != '1')
    return std::nullopt;

  std::string datapart = addr.substr(hrp.size() + 1);
  std::vector<uint8_t> data5;
  for (char c : datapart) {
    const char* p = nullptr;
    for (const char* q = CHARSET; *q; ++q)
      if (*q == c) {
        p = q;
        break;
      }
    if (!p)
      return std::nullopt;
    data5.push_back(uint8_t(p - CHARSET));
  }
  if (data5.size() < 6)
    return std::nullopt;

  std::vector<uint8_t> values = hrp_expand(hrp);
  values.insert(values.end(), data5.begin(), data5.end());
  if (polymod(values) != BECH32M_CONST)
    return std::nullopt;

  std::vector<uint8_t> payload5(data5.begin(), data5.end() - 6);
  if (payload5.size() != 77)
    return std::nullopt;
  auto bytes_opt = convertbits(payload5, 5, 8, false);
  if (!bytes_opt || bytes_opt->size() != 48)
    return std::nullopt;
  const std::vector<uint8_t>& bytes = *bytes_opt;

  OwnerRoot owner{};
  for (int i = 0; i < 48; i++)
    owner[i] = bytes[i];
  if (!canonical_word(owner))
    return std::nullopt;
  return owner;
}

}
