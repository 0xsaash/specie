// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the bech32m address codec.
// Checks parity with the committed address vectors and round-trip encoding, and that the decoder
// rejects non-canonical words, a wrong human-readable prefix, a bad checksum, and mixed case.

#include <array>
#include <string>
#include <vector>

#include "test_util.h"
#include "specie/wallet/address.h"

using namespace specie::wallet;

namespace {
constexpr const char* CHARSET = "qpzry9x8gf2tvdw0s3jn54khce6mua7l";
std::vector<uint8_t> data5_of(const std::string& addr) {
  auto pos = addr.find('1');
  std::vector<uint8_t> g;
  for (size_t i = pos + 1; i + 6 < addr.size(); i++) {
    const char* q = CHARSET;
    for (; *q; ++q)
      if (*q == addr[i])
        break;
    g.push_back(uint8_t(q - CHARSET));
  }
  return g;
}
}

int main() {
  OwnerRoot o7{};
  o7[0] = 7;
  CHECK(encode_address(Network::Mainnet, o7) ==
        "spc1quqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqgqzvju");
  CHECK(encode_address(Network::Testnet, o7) ==
        "tspc1quqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqcqu5pe");
  CHECK(encode_address(Network::Regtest, o7) ==
        "rspc1quqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqvdkc0j");

  OwnerRoot w{};
  for (int i = 0; i < 48; i++)
    w[i] = uint8_t((i * 7 + 1) & 0x7F);
  std::string a = encode_address(Network::Mainnet, w);
  auto dec = decode_address(Network::Mainnet, a);
  CHECK(dec.has_value());
  CHECK(*dec == w);

  CHECK(decode_address(Network::Regtest,
                       "rspc1quqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqvdkc0j") ==
        o7);

  OwnerRoot nc{};
  nc[0] = 0x01;
  nc[1] = 0x00;
  nc[2] = 0x00;
  nc[3] = 0x7F;
  std::string nc_addr = encode_address(Network::Mainnet, nc);
  CHECK(!decode_address(Network::Mainnet, nc_addr).has_value());

  CHECK(!decode_address(Network::Regtest, a).has_value());

  std::string bad = a;
  bad.back() = (bad.back() == 'q') ? 'p' : 'q';
  CHECK(!decode_address(Network::Mainnet, bad).has_value());

  std::string mixed = a;
  for (auto& ch : mixed)
    if (ch >= 'a' && ch <= 'z') {
      ch = char(ch - 'a' + 'A');
      break;
    }
  CHECK(!decode_address(Network::Mainnet, mixed).has_value());

  const std::string kat_addr =
      "spc1xajgq2zm89aq6hncdakdrvgxd0kvgsmq5xtdkzt52yaxy728semt006uy3lezg2q6yvuqe2lw6w5j8n49kq";
  auto kd = decode_address(Network::Mainnet, kat_addr);
  CHECK_MSG(kd.has_value(), "worked-example KAT address decodes (strict decoder accepts the frozen address)");
  CHECK_MSG(kd && encode_address(Network::Mainnet, *kd) == kat_addr, "KAT address round-trips (encode(decode)==addr)");

  std::vector<uint8_t> g = data5_of(kat_addr);
  CHECK_MSG(g.size() == 77, "a 48-byte owner is exactly 77 five-bit groups");
  std::vector<uint8_t> pad = g;
  pad.back() ^= 1;
  CHECK_MSG(!decode_address(Network::Mainnet, bech32m_encode("spc", pad)).has_value(),
            "non-zero pad rejected (checksum-valid)");
  std::vector<uint8_t> longer = g;
  longer.push_back(0);
  CHECK_MSG(!decode_address(Network::Mainnet, bech32m_encode("spc", longer)).has_value(),
            "78-group payload rejected (checksum-valid)");
  std::vector<uint8_t> shorter = g;
  shorter.pop_back();
  CHECK_MSG(!decode_address(Network::Mainnet, bech32m_encode("spc", shorter)).has_value(),
            "76-group payload rejected (checksum-valid)");

  {
    bool threw = false;
    try {
      bech32m_encode("spc", std::vector<uint8_t>{0, 1, 32});
    } catch (...) {
      threw = true;
    }
    CHECK_MSG(threw, "bech32m_encode throws on a data value >= 32 (was: out-of-bounds CHARSET read)");
    bool ok = true;
    try {
      bech32m_encode("spc", std::vector<uint8_t>{0, 1, 31});
    } catch (...) {
      ok = false;
    }
    CHECK_MSG(ok, "bech32m_encode accepts in-range 5-bit values (control)");
  }

  TU_DONE();
}
