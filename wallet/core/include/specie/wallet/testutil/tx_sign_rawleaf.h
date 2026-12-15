// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test and fixture only: raw leaf-0 transaction signing, kept out of the production wallet library.
// The header-only helper lives under testutil/ so no production translation unit links it.
// sign_tx_rawleaf signs each input's owner at leaf 0 with no cursor and no bind-once record, via
// KeyManager::unsafe_sign_leaf0. Signing two different digests under one owner reuses leaf 0 and
// discloses the one-time key, so use it only for a single deterministic spend (fixtures, KATs) or
// a never-reused address. Production signing MUST go through sign_tx() with a BindOnceSigner.

#ifndef SPECIE_WALLET_TESTUTIL_TX_SIGN_RAWLEAF_H
#define SPECIE_WALLET_TESTUTIL_TX_SIGN_RAWLEAF_H

#include "specie/wallet/key_manager.h"
#include "specie/wallet/tx_sign.h"

namespace specie::wallet {

// Signs every input at leaf 0 over dig(tx); unsafe for any key that signs twice.
inline SignedTx sign_tx_rawleaf(const Tx& tx, KeyManager& km, const TxDigester& digest) {
  Msg dig = digest(tx);
  SignedTx st;
  st.tx = tx;
  st.txid = dig;
  st.sigs.reserve(tx.inputs.size());
  for (const auto& in : tx.inputs)
    st.sigs.push_back(km.unsafe_sign_leaf0(in.coin.owner, dig));
  return st;
}

}

#endif
