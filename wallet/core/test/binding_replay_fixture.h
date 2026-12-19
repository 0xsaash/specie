// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#ifndef SPECIE_WALLET_TEST_BINDING_REPLAY_FIXTURE_H
#define SPECIE_WALLET_TEST_BINDING_REPLAY_FIXTURE_H

#include "specie/wallet/binding.h"
#include "specie/wallet/abi.h"
namespace specie::wallet::test {
inline Seed seed_for(const Path& p) {
  std::array<uint8_t, 64> bip39{};
  bip39[0] = 0x42;
  Seed s{};
  specie_derive_seed(bip39.data(), 0, p.change, p.index, s.data());
  return s;
}

inline Seed seed_for_other(const Path& p) {
  std::array<uint8_t, 64> bip39{};
  bip39[0] = 0x99;
  Seed s{};
  specie_derive_seed(bip39.data(), 0, p.change, p.index, s.data());
  return s;
}

inline Msg mkdig(uint8_t b) {
  Msg m{};
  m[0] = b;
  m[1] = 0x11;
  return m;
}

inline ReplayBlob mkreplay(uint64_t fee) {
  ReplayBlob r;
  r.version = 1;
  r.fee_max = fee;
  r.network_id = 3;
  r.fork_id = 0x0605;
  r.expiry_height = 1000000;
  Hash c{};
  c[0] = 0xCC;
  r.inputs.push_back(c);
  TxOut a;
  a.amount = 1000;
  a.owner[0] = 0xAA;
  a.salt[0] = 0xBB;
  TxOut b;
  b.owner[0] = 0xDD;
  b.salt[0] = 0xEE;
  r.outputs = {a, b};
  return r;
}
}
#endif
