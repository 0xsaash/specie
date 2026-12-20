# Unlock, create, import and export leave unwiped copies of the mnemonic, its entropy and the at-rest passphrase in freed heap, so they survive wallet lock

**Severity**: Info
**Impact**: Each unlock, `createwallet`, `importmnemonic` and `exportmnemonic` leaves cleartext recovery-phrase words, the full BIP39 entropy (equivalent to the master seed) and the at-rest passphrase in freed, unlocked heap. `wallet_lock` cannot reach those copies, so a "locked" walletd still holds them until the allocator reuses the memory. Swap, hibernation and crash artifacts can capture them.
**Validation Status**: Plausible
**Location**: `wallet/core/src/bip39.cpp:45-52` (`split_words`), `:88-108` (`bip39_from_entropy`), `:111-147` (`bip39_to_entropy`), `:149-151` (`bip39_validate`), `:154-162` (`bip39_canonicalize`); `wallet/walletd/src/wallet_unlock.cpp:42-60` (`seed_from_blob`); `wallet/walletd/src/wallet_rpc_setup.cpp:139-169` (`createwallet`), `:315-337` (`exportmnemonic`); `node/src/bitcoin_shell/httpserver.cpp:482, 529` and `httpserver.h:191, 211` (`m_body`, `ReadBody`); `node/src/bitcoin_shell/httprpc.cpp:229-247` (`HTTPReq_JSONRPC`)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#secret-key-material-never-leaves-the-wallet-process-except-as-specified` (items "Unlocking, sealing and authentication keys get secret-grade handling" and "Secrets cleared from memory after use")
**Violates security property:** `security-properties.md#secret-key-material-never-leaves-the-wallet-process-except-as-specified/secrets-cleared-from-memory-after-use` (also `#.../unlocking-sealing-and-authentication-keys-get-secret-grade-handling` for the passphrase copies)
**In scope of audit?** Yes, with the threat-model caveat: direct memory reads are excluded, so the realistic channel is swap, hibernation or crash artifacts. This extends `tree-secrets-in-unlocked-unwiped-memory-reach-swap-and-dumps`, which covers tree secrets (`sk_seed`, `kp`, serialized state). This issue covers a disjoint set: mnemonic words, mnemonic entropy and the at-rest passphrase, all on paths that otherwise use `ScopeWipe` and look wiped.

## Description
The wallet visibly wipes the top-level secrets on these paths: `seed_from_blob` wipes its `mn` copy, `wallet_unlock` wipes the decrypted blob, `importmnemonic` wraps `mnemonic` and `passphrase` in `ScopeWipe`, `bip39_to_seed` wipes its NFKD copies, and `wallet_lock` resets the key manager and zeroes `vault_key`. The helpers they call, and the RPC plumbing around them, make further copies that are never wiped:

1. **`bip39_validate` / `bip39_to_entropy`** (`bip39.cpp:111-151`) run on every unlock (`seed_from_blob` → `bip39_validate(mn)`), every import and every export. They build `words` (a `std::vector<std::string>` of every recovery word, via `split_words`'s `istringstream`, which holds its own copy of the phrase), `bits` (entropy plus checksum) and `entropy` (the full 128/256-bit BIP39 entropy, from which the mnemonic and the seed follow). All of these are destroyed without wiping. `bip39_validate` throws the returned `entropy` vector away unwiped.
2. **`bip39_canonicalize`** (`:154-162`), used by `importmnemonic`, grows `out` with `+=` (every reallocation frees an unwiped partial phrase) and drops the `split_words` vector unwiped.
3. **`bip39_from_entropy`** (`:88-108`), used by `createwallet` via `bip39_generate`, copies the entropy into `data` (never wiped) and grows the phrase string with `+=`.
4. **`seed_from_blob`** (`wallet_unlock.cpp:42-60`) returns `std::optional<Bip39Seed>` built from a local `Bip39Seed seed`. That local (the master seed) is left on the stack unwiped.
5. **`createwallet`** (`wallet_rpc_setup.cpp:139-169`) copies the passphrase into `const std::string passphrase` and builds `std::string mnemonic`. Neither is wiped. **`exportmnemonic`** (`:315-337`) leaves its `mnemonic` string unwiped.
6. **RPC plumbing.** The vendored HTTP server accumulates the request body in `m_body` with `+=` (`httpserver.cpp:482, 529`), and `ReadBody()` returns a copy (`httpserver.h:191`). `HTTPReq_JSONRPC` parses it into a `UniValue request` (`httprpc.cpp:229-232`), and `JSONRPCRequest::params` holds another copy. Replies for `createwallet` / `exportmnemonic` are serialized with `reply.write()`. None of these buffers is wiped, so every `walletunlock`, `createwallet`, `importmnemonic`, `exportmnemonic`, `retirehandoff`, `activatehandoff` and `vaultsetlocation` leaves the passphrase (and the mnemonic where present) in freed heap.

None of these allocations is `mlock`ed. `wallet_lock` (`wallet_unlock.cpp:254-264`) only reaches the objects it owns, so after lock the process can still contain the phrase, its entropy and the passphrase in freed memory.

## Attack Scenario and Steps
1. The operator unlocks the wallet (or reveals the phrase in Settings), then locks it, or the idle lock fires.
2. The host later swaps those freed pages, hibernates, or walletd crashes under a pipe-mode core handler that `RLIMIT_CORE=0` does not suppress.
3. An attacker who obtains the swap device, the hibernation image or the stored core dump scans it for 12/24 consecutive BIP39 wordlist words, or for the passphrase next to the JSON key `"passphrase"`, and recovers the wallet.

**Attack Requirements and Assumptions:**
- Needs a secret-bearing system artifact. Live process-memory reads are out of the threat model.
- No special timing is needed: these copies are made on routine unlocks.

## Impact on Users
The lock state the sub-property promises ("a locked wallet holds no usable cleartext secret") does not hold for the passphrase and mnemonic. The exposure depends on swap, hibernation and crash-dump handling outside the wallet's control.

## Technical Details / Code Analysis
`wallet/core/src/bip39.cpp:111-151`:
```cpp
std::optional<std::vector<uint8_t>> bip39_to_entropy(const std::string& mnemonic) {
  const auto words = split_words(mnemonic);          // every word, unwiped
  ...
  std::vector<uint8_t> bits((totalBits + 7) / 8, 0);  // entropy || checksum, unwiped
  ...
  std::vector<uint8_t> entropy(ENT / 8, 0);           // full BIP39 entropy
  ...
  return entropy;
}
bool bip39_validate(const std::string& mnemonic) {
  return bip39_to_entropy(mnemonic).has_value();      // entropy discarded unwiped
}
```
`wallet/walletd/src/wallet_unlock.cpp:42-60`: `Bip39Seed seed{}; ... if (bip39_validate(mn)) { seed = bip39_to_seed(mn); ... return seed; }`. The local `seed` is never wiped.

`wallet/walletd/src/wallet_rpc_setup.cpp:139, 144, 164` (createwallet) and `:321, 335` (exportmnemonic): `std::string` copies with no `ScopeWipe`, unlike `importmnemonic` at `:260-263`.

`node/src/bitcoin_shell/httpserver.h:191`: `std::string ReadBody() const { return m_body; }`. The body and its copies are destroyed normally.

## Reproduction
None (no build tools here). To confirm: in a debug build, unlock with a passphrase containing a unique 32-byte marker and a mnemonic, call `walletlock`, then `gcore` the process (or run under ASan with `ASAN_OPTIONS=malloc_fill_byte` off and scan the heap) and grep the dump for the marker and for the first three recovery words in sequence. A focused unit test: run `bip39_validate` under a custom allocator that records freed blocks, and assert that no freed block contains the entropy bytes.

## Recommendations
Give the BIP39 helpers wiped storage (`ScopeWipe` on `words`, `bits`, `entropy` and `data`; reserve `out` to its final size or wipe before growth). Avoid `istringstream` in `split_words`. Wipe `createwallet`'s and `exportmnemonic`'s local strings as `importmnemonic` already does. Wipe the local seed in `seed_from_blob`. For the RPC path, wipe `m_body`, the `ReadBody` copy, the parsed `request` strings (as `wallet_cli.cpp` already does with `WipeJsonStrings`) and the serialized reply for secret-bearing methods, or route those methods through a dedicated handler that does.

## Validation Information
