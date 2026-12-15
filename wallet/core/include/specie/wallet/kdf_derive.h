// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// kdf_derive.h: deterministic wallet derivations outside the seed/owner path: the own-output salt,
// the bridge-out nonce and the sender-side recipient salt.
// Each is h2(h2(field(seed), [DOM, 0^11]), [leaf, ...]) over an address seed and is keyed by the
// leaf (`sec:binding`): one XMSS address is reused across many leaves, so the leaf supplies freshness.
// Outputs are pinned byte-for-byte by conformance/wallet_kats.json and checked three ways
// (native Rust, C++, KAT). Spec: docs/spec/specie-wallet-spec.tex, sections KDF, Output salts and
// Bridge-out nonce.

#ifndef SPECIE_WALLET_KDF_DERIVE_H
#define SPECIE_WALLET_KDF_DERIVE_H

#include <cstdint>

#include "specie/wallet/coin.h"
#include "specie/wallet/signer.h"

namespace specie::wallet {

// Domain tag for the own-output commitment salt.
constexpr uint32_t DOM_SALT = 0x57534c30u;
// Domain tag for the bridge-out nonce.
constexpr uint32_t DOM_BNCE = 0x424e4345u;
// Domain tag for the sender-side recipient salt.
constexpr uint32_t DOM_RSALT = 0x52534c30u;

// spec: sec:binding

// Own-output salt for the leaf that will sign; deterministic so a rebuilt tx is byte-identical.
Hash derive_output_salt(const Seed& address_seed, uint32_t leaf);

// The leaf is load-bearing: without it two locks from one reused address share a nonce and
// collapse into one claimable mint.
// Bridge-out nonce from the first input's address seed and leaf; must be unique per lock.
Hash derive_bridge_nonce(const Seed& address_seed_0, uint32_t leaf);

// Sender-side salt for the recipient output at an absolute output index.
Hash derive_recipient_salt(const Seed& address_seed_0, uint32_t leaf_0, uint32_t output_index);

}

#endif
