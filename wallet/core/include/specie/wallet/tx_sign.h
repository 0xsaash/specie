// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Signs an unsigned Tx: computes dig(tx) through an injected digester, then signs each input with
// the holder's one-time key (one signature per input). dig(tx) is the consensus digest, a
// commitment fold rather than a hash of the wire bytes, so the wallet never assembles it: the
// daemon injects the node's txid function and tests inject a mock. Signatures cover the same
// digest the node verifies. Signing goes through the bind-once signer; the raw leaf-0 path lives
// only in testutil/tx_sign_rawleaf.h.

#ifndef SPECIE_WALLET_TX_SIGN_H
#define SPECIE_WALLET_TX_SIGN_H

#include <cstdint>
#include <functional>
#include <vector>

#include "specie/wallet/binding.h"
#include "specie/wallet/key_manager.h"
#include "specie/wallet/tx.h"

namespace specie::wallet {

// A Tx with one signature per input (in input order) and its txid, which equals dig(tx).
struct SignedTx {
  Tx tx;
  std::vector<std::vector<uint8_t>> sigs;
  Hash txid;
};

// Computes the consensus digest dig(tx) of a transaction.
using TxDigester = std::function<Hash(const Tx&)>;

struct SigningReservation {
  std::optional<PaymentRequest> request;
  // Runs after all input reservations commit and before the first signature.
  std::function<void()> on_reserved;
  std::optional<DelegatedLimits> delegation{};
  // Makes wallet change discoverable after budget approval and before the durable reservation.
  std::function<void()> prepare_change{};
};

// Signs each input over dig(tx) through the bind-once signer; throws on unknown owner or null signer.
SignedTx sign_tx(const Tx& tx,
                 KeyManager& km,
                 const TxDigester& digest,
                 BindOnceSigner* signer,
                 // allow_reserve is true only for a sweep, which may consume the tree's reserve leaves;
                 // ordinary sends are refused there to avoid exhausting the address.
                 bool allow_reserve = false,
                 const SigningReservation& reservation = {});

}

#endif
