// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Source of output salts.
//
// Spontaneous outputs must use a freshly randomized salt: a repeated (amount, owner, salt)
// collides on-chain as a duplicate commitment and the transaction is rejected. The source is
// abstract so tests can inject a deterministic but still distinct sequence.

#ifndef SPECIE_WALLET_SALT_SOURCE_H
#define SPECIE_WALLET_SALT_SOURCE_H

#include "specie/wallet/coin.h"

namespace specie::wallet {

// Interface producing output salts.
class SaltSource {
public:
  virtual ~SaltSource() = default;
  // Returns the next salt as a canonical Word (each limb below 0x7F000001).
  virtual Salt next() = 0;
};

// Production source reading /dev/urandom, reduced into canonical limb range.
class UrandomSalt : public SaltSource {
public:
  Salt next() override;
};

}

#endif
