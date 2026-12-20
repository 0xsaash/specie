# Wallet core

The C++ library behind the wallet daemon (`wallet/walletd/`): keys and addresses, one-time
signing, coin tracking, transaction building and recovery. It implements the
[wallet specification](../../docs/spec/specie-wallet-spec.pdf).

## Build and test

The library builds on its own, without the node:

```sh
cmake -S wallet/core -B wallet/core/build
cmake --build wallet/core/build -j
ctest --test-dir wallet/core/build --output-on-failure
```

Standalone, the cryptographic ABI is served by a deterministic mock (`mock/mock_abi.cpp`), so the
unit tests run without the native signer. The mock is not consensus-valid. In the full build the
node's native signer and hash implementation back the same ABI.

## Components

| Area | Files | Purpose |
|---|---|---|
| Crypto ABI | `include/specie/wallet/specie_wallet.h`, `abi.h` | C interface to the signer, key generation and hashes |
| Seed and keys | `bip39`, `kdf_derive`, `key_manager`, `keychain_manifest` | BIP39 seed, deterministic address roots, salt and nonce derivations, key generation and rotation, the public watch-only manifest |
| One-time signing | `xmss_tree`, `leaf_cursor`, `binding`, `delegated_budget`, `highwater`, `vault` | Leaf allocation, the bind-once signer (below), durable delegated spending caps, and authenticated passive backups |
| Storage | `atomic_file`, `at_rest`, `wallet_mac`, `secure_wipe` | Crash-safe file writes, passphrase encryption (Argon2id, XChaCha20-Poly1305), keyed integrity of safety-critical files |
| Chain view | `chain_client.h`, `coin_tracker` | Node RPC interface; discovers owned coins, spends, maturity and balances |
| Transactions | `tx_builder`, `fee_model`, `tx_sign`, `consolidation`, `sweep`, `salt_source` | Coin selection, fees, change, signing over the node's transaction digest, consolidation of many coins, the one-shot sweep of a reused address |
| Addresses | `address` | bech32m encoding with the `spc`, `tspc` and `rspc` prefixes |
| Recovery | `recovery`, `recovery_scan`, `recovery_journal`, `recovery_leaves`, `recovery_sign` | Chain-body discovery, disaster-band leaf reservations, exact replay and operator-confirmed recovery sweeps |
| Constants | `consts.h` | Mirrors `conformance/consensus_constants.json`; `consts_test` checks that they match |

## Never signing a leaf twice

An address is an XMSS tree of one-time WOTS+ keys (leaves). Signing two different messages with one
leaf reveals that leaf's key, so a leaf must be used at most once.

The rule is that no signature leaves the library before the use of its leaf is durable. `XmssTree::sign_at`
signs in memory, then durably writes the advanced cursor and the bind-once record (the leaf and the
digest it signed), and only then returns the signature. A crash in between loses both the signature
and the cursor advance, so after a restart the leaf is still unused. The worst case is a wasted leaf,
never a reused one.

On startup the next leaf is the highest of three values: the tree's cursor, the keyed high-water mark,
and the highest bound leaf plus one. A stale or rolled-back tree file therefore cannot offer a leaf
that was already used, and a corrupt high-water file is treated as tampering, not as missing.

## Tests

`wallet/core/test/` holds 29 tests. Those that guard against leaf reuse and delegated budget limits:

- `binding_test`: bind-once behaviour, and crashes between the binding and tree writes;
- `delegated_budget_test`: fee-inclusive per-payment and rolling-window spending caps;
- `highwater_test`: the keyed high-water mark, including a corrupt file;
- `key_manager_test`: write ordering when adopting recovered keys;
- `leaf_cursor_test`, `vault_test`, `recovery_sign_test`: band policy, passive backups, conflict freezes, and disaster-band signing.

`e2e_test` runs key generation, receiving, building, signing and re-syncing against the mock chain.
Tests against a live node are under `wallet/walletd/test/`. The daemon's JSON-RPC is driven from a
shell by `specie-wallet-cli` (built with walletd): `specie-wallet-cli help` lists methods;
passphrases and mnemonics are prompted and are refused as command-line arguments.
