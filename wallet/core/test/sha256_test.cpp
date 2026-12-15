// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Known-answer tests for the wallet SHA-256, which backs the store checksum and the mock hash.
// Vectors are the FIPS 180-4 examples: empty input, "abc", the two-block message, and one million 'a'
// (the last covers multi-block padding).

#include <array>
#include <cstdint>
#include <string>

#include "test_util.h"
#include "specie/wallet/sha256.h"

using specie::wallet::sha256;

static std::string hex(const std::array<uint8_t, 32>& h) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (auto b : h) {
    s += d[b >> 4];
    s += d[b & 15];
  }
  return s;
}

int main() {
  CHECK(hex(sha256(reinterpret_cast<const uint8_t*>(""), 0)) ==
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
  CHECK(hex(sha256(reinterpret_cast<const uint8_t*>("abc"), 3)) ==
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
  std::string msg = "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
  CHECK(hex(sha256(reinterpret_cast<const uint8_t*>(msg.data()), msg.size())) ==
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
  std::string big(1000000, 'a');
  CHECK(hex(sha256(reinterpret_cast<const uint8_t*>(big.data()), big.size())) ==
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
  TU_DONE();
}
