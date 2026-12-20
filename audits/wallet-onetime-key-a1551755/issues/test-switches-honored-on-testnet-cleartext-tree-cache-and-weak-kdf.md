# Test switches are stripped only on mainnet: on testnet SPECIE_TEST_TREE_CACHE writes cleartext XMSS state and loads unverified state, and FAST_KDF seals under a weak preset the decoder accepts forever

**Severity**: Low
**Impact**: With either environment variable set on testnet, walletd writes `sk_seed`-bearing XMSS state in cleartext to an arbitrary directory and loads unauthenticated tree state from it, or seals `seed.enc` under the INTERACTIVE Argon2id preset. Address derivation does not include the network, so a mnemonic used on testnet has the same secret trees as on mainnet.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/main.cpp:294-302`; `wallet/core/src/xmss_tree.cpp:59-102` (`XmssTree::XmssTree`, `owner_root_for_seed`); `wallet/core/src/at_rest.cpp:28-44, 135-138` (`write_kdf_cost`, `at_rest_open`); `node/consensus/wots_wallet.hpp:92-109` (`derive_address_seed`)
**Found by agent:** sub-property-auditor, batch = security-properties.md "Secret key material never exists in cleartext at rest" (B)
**Violates security property:** `security-properties.md#secret-key-material-never-exists-in-cleartext-at-rest/test-and-demo-switches-are-unreachable-in-production` and `#.../passphrase-based-at-rest-encryption-is-adequate/at-rest-kdf-parameters-have-an-enforced-floor`
**In scope of audit?** Yes. The property paragraph puts in scope "test-only code that can reach a production build ... including ... the fast at-rest KDF switch (`SPECIE_AT_REST_FAST_KDF`) and the test XMSS tree cache (`SPECIE_TEST_TREE_CACHE`)". The switches are compiled into the release `specie-walletd`.

## Description
`main.cpp` unsets both variables only when `net == Mainnet`. Testnet (and regtest) honour them in the shipped binary. The wallet's own demo-seed policy treats testnet as a real network: `demo_seed_boot_forbidden` and `unlock_seed_wallet` refuse the public demo seed on any non-regtest network. The two policies are inconsistent.

1. **Tree cache.** `XmssTree::XmssTree` writes `save()` (the full BDS state, including `sk_seed`) unencrypted to `$SPECIE_TEST_TREE_CACHE/<prefix>-<sha256(address_seed)>.bds`. On later keygens it loads any file in that directory whose name ends with `-<sha256(address_seed)>.bds` and whose cursor is 0. It never checks that the loaded state's root or secret matches `address_seed`, so whoever can write to the directory chooses the tree, and therefore the address. `owner_root_for_seed` (used by recovery and discovery) goes through the same path.
2. **Fast KDF.** `at_rest_seal` uses `crypto_pwhash_OPSLIMIT/MEMLIMIT_INTERACTIVE` when the variable is set. `at_rest_open` accepts any stored cost down to `crypto_pwhash_OPSLIMIT_MIN`/`MEMLIMIT_MIN` (1 pass, 8 KiB), with no production floor. A `seed.enc` sealed weakly therefore stays weakly sealed even after the variable is removed. No passphrase change RPC exists to re-seal it.
3. **No network in derivation.** `derive_address_seed(bip39, account, change, index)` has no network input, so testnet and mainnet trees for one mnemonic are identical. The installation record refuses a second network for the same OS account, but not on another account or machine.

## Attack Scenario and Steps
1. A user (or an operator following the test scripts, e.g. `wallet/scripts/payment_status_verify.sh`, which exports `SPECIE_AT_REST_FAST_KDF=1`, or the CMake test environment that sets both variables) runs `specie-walletd --chain=test` with `SPECIE_TEST_TREE_CACHE=/tmp/specie-cache` in the environment.
2. walletd writes cleartext tree state for every address it folds into `/tmp/specie-cache`. If that directory existed beforehand (created by another user, or shared), its mode is not walletd's 0700. Another local user can read `sk_seed` and sign for those addresses: on testnet, and on mainnet if the same mnemonic is used there. That user can also plant a cursor-0 state for a tree it controls under the same file name, and walletd then hands out the attacker's address as the user's receive address.
3. Separately, a `seed.enc` sealed under the INTERACTIVE preset on testnet keeps that preset for life. Anyone who obtains a copy of the datadir (e.g. a datadir backup) can brute-force the passphrase about 16x faster in time and with 1/16 the memory of the SENSITIVE preset.

**Attack Requirements and Assumptions:**
- The variable is set in walletd's environment on a non-mainnet network. The adversary cannot set it directly; it comes from test tooling or operator habit.
- For (2), the cache directory must be readable or writable by the attacker (shared or pre-created path).
- Cross-network impact needs the same mnemonic on testnet elsewhere, and the policy's own framing treats testnet as able to hold value.

## Impact on Users
Cleartext `sk_seed` at rest and substitution of an attacker-controlled tree, both behind a test switch the release binary still honours on a network the project itself calls real. The weak-KDF blob is accepted indefinitely because the decoder has no floor.

## Technical Details / Code Analysis
`wallet/walletd/src/main.cpp:294-302`:
```cpp
if (net == specie::wallet::Network::Mainnet && std::getenv("SPECIE_TEST_TREE_CACHE")) { ::unsetenv(...); ... }
if (net == specie::wallet::Network::Mainnet && std::getenv("SPECIE_AT_REST_FAST_KDF")) { ::unsetenv(...); ... }
```
`wallet/core/src/xmss_tree.cpp:59-90`: load by file-name suffix with only `specie_xmss_cursor(p) == 0` checked, then `atomic_write(tree_cache_path(dir, tree_seed, st), st)` with `st = save()`, the cleartext state.

`wallet/core/src/at_rest.cpp:135-138`:
```cpp
if (ops < crypto_pwhash_OPSLIMIT_MIN || ops > MAX_OPS) return std::nullopt;
if (mem < crypto_pwhash_MEMLIMIT_MIN || mem > MAX_MEM) return std::nullopt;
```
`wallet/walletd/src/seed_boot_policy.hpp:75-84` and `wallet_unlock.cpp:92-101`: the demo seed is refused on every non-regtest network.

## Reproduction
None (no toolchain). To confirm: run `SPECIE_TEST_TREE_CACHE=/tmp/tc specie-walletd --chain=test --await-setup`, call `createwallet`, then `ls -l /tmp/tc` and parse a `.bds` file with `specie_xmss_state_load`: it loads without a key. For the KDF, run with `SPECIE_AT_REST_FAST_KDF=1 --chain=test`, then read bytes 9..24 of `seed.enc` (ops, mem), then unlock later without the variable: it is accepted.

## Recommendations
- Compile both switches out of release builds (`#ifdef SPECIE_TESTING`), or refuse them on every network except regtest, matching the demo-seed policy.
- Make the tree cache verify `root == keygen(seed)` (or fold and compare) before use, create its directory 0700, and refuse pre-existing directories not owned by the user.
- Enforce a decode floor (`ops >= OPSLIMIT_MODERATE`, `mem >= MEMLIMIT_MODERATE` or the SENSITIVE preset) for `seed.enc` outside regtest. Re-seal at the production preset on the next successful unlock.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
