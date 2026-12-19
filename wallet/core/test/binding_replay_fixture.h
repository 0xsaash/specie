// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#ifndef SPECIE_WALLET_TEST_BINDING_REPLAY_FIXTURE_H
#define SPECIE_WALLET_TEST_BINDING_REPLAY_FIXTURE_H

#include "specie/wallet/binding.h"
namespace specie::wallet::test {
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
