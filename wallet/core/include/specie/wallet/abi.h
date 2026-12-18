// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wallet-side companion to the ABI header `specie_wallet.h`: size and return-code constants only;
// it declares no functions.
//
// Signer model: an owner is an XMSS root over 2^16 one-time WOTS+ leaves. Each spend signs at a
// fresh leaf, whose WOTS key must never sign twice; the wire signature carries that leaf and its
// auth path. The address (the XMSS root) is reusable, so the wallet tracks a per-address leaf cursor.
//
// `specie_engine_lookup` is node-only: it reads a local engine state dir, and wallet core never
// calls it at runtime (coins come from the node's JSON-RPC). The mock implements it for ABI shape.

#ifndef SPECIE_WALLET_ABI_H
#define SPECIE_WALLET_ABI_H

#include "specie/wallet/specie_wallet.h"

#define SPECIE_OWNER_BYTES 48
#define SPECIE_SEED_BYTES 48
#define SPECIE_KP_SEED_BYTES 20
#define SPECIE_MSG_BYTES 48
#define SPECIE_BIP39_SEED_BYTES 64

#define SPECIE_WOTS_SIG_WORDS 133
// spec: def:sig
// Wire signature size (spec def:sig): 6404-B WOTS leaf, 16 auth nodes, leaf index, tree id.
#define SPECIE_SIG_BYTES 7192
// Size of the one-time WOTS leaf that forms the prefix of the wire signature.
#define SPECIE_WOTS_LEAF_BYTES 6404
#define SPECIE_SIG_LEAF_OFFSET (SPECIE_WOTS_LEAF_BYTES + 16 * SPECIE_OWNER_BYTES)

enum {
  // ABI return code: success or valid signature (>=1).
  SPECIE_SIG_VALID = 1,
  // ABI return code: well-formed request refused or signature invalid.
  SPECIE_SIG_INVALID = 0,
  // ABI return code: null argument or output buffer too small (*out_len gets required size).
  SPECIE_SIG_EINVAL = -1,
};

#endif
