// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Deterministic stand-in for dig(tx) in standalone wallet-core tests, which cannot link the
// node's consensus digest.
// It is not the consensus digest (specie::tx::Txid, used by the daemon). It only needs to be
// deterministic and distinct per transaction so the index and sign flow is exercised.

#ifndef SPECIE_WALLET_MOCK_TX_DIGEST_H
#define SPECIE_WALLET_MOCK_TX_DIGEST_H

#include "specie/wallet/tx.h"

namespace specie::wallet::mock {

// Returns a deterministic, per-transaction-distinct mock digest of the transaction.
Hash digest_tx(const Tx& tx);

}

#endif
