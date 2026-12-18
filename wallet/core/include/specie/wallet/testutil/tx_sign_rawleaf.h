// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test and fixture only: raw leaf-0 transaction signing, kept out of the production wallet library.
// The header-only helper lives under testutil/ so no production translation unit links it.
// Use a fresh fixture seed for each message. Production signing goes through BindOnceSigner.

#ifndef SPECIE_WALLET_TESTUTIL_TX_SIGN_RAWLEAF_H
#define SPECIE_WALLET_TESTUTIL_TX_SIGN_RAWLEAF_H

#include "specie/wallet/abi.h"
#include "specie/wallet/key_manager.h"
#include "specie/wallet/tx_sign.h"

namespace specie::wallet {

inline std::vector<uint8_t> wots_sign(const Seed& seed, const Msg& msg) {
  // The key is one-time: callers must use a fresh address/seed per signature,
  // since signing two messages under one key discloses it.
  std::vector<uint8_t> sig(SPECIE_SIG_BYTES);
  size_t sig_len = sig.size();
  int32_t rc = specie_sig_sign(seed.data(), msg.data(), sig.data(), &sig_len);
  if (rc != SPECIE_SIG_VALID)
    throw std::runtime_error("wots_sign: ABI sign failed (rc=" + std::to_string(rc) + ")");
  OwnerRoot owner{};
  if (specie_sig_keygen(seed.data(), owner.data()) != SPECIE_SIG_VALID)
    throw std::runtime_error("wots_sign: cannot derive verification root");
  verify_signed_leaf(owner, msg, 0, sig, sig_len);
  return sig;
}

inline std::vector<uint8_t> unsafe_sign_leaf0(KeyManager& km, const OwnerRoot& owner, const Msg& msg) {
  const auto loc = km.locate_owner(owner);
  if (!loc)
    throw std::runtime_error("unknown fixture owner");
  return wots_sign(km.derive_path_seed(loc->first, loc->second), msg);
}

// Signs every input at leaf 0 over dig(tx); unsafe for any key that signs twice.
inline SignedTx sign_tx_rawleaf(const Tx& tx, KeyManager& km, const TxDigester& digest) {
  Msg dig = digest(tx);
  SignedTx st;
  st.tx = tx;
  st.txid = dig;
  st.sigs.reserve(tx.inputs.size());
  for (const auto& in : tx.inputs)
    st.sigs.push_back(unsafe_sign_leaf0(km, in.coin.owner, dig));
  return st;
}

}

#endif
