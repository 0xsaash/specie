// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Native signing adapter for an immutable wallet-core reservation.
#include "wallet_recovery_native.hpp"
#include "specie/wallet/leaf_cursor.h"
#include "specie/wallet/secure_wipe.h"
#include <consensus/wallet_abi.hpp>
#include <consensus/wots_wallet.hpp>
#include <consensus/xmss_w24.hpp>

namespace specie::wallet {
std::vector<uint8_t> native_recovery_signature(const ReservedRecoveryLeaf& reservation) {
  if (reservation.leaf_ < DISASTER_LEAF_BEGIN || reservation.leaf_ >= LEAF_CAPACITY)
    throw std::invalid_argument("recovery signing index outside disaster band");
  specie_wots::W12 sk_seed{};
  specie_xmss::KpSeed kp{};
  ScopeWipe wipe_seed(sk_seed);
  ScopeWipe wipe_kp(kp);
  specie_wots::wallet::expand_seed_xmss(reservation.seed_, sk_seed, kp);
  return specie_xmss::serialize(specie_xmss::sign_wire(sk_seed,
                                                       kp,
                                                       reservation.leaf_,
                                                       specie_wallet_abi::word_from_bytes(reservation.digest_.data())));
}
}
