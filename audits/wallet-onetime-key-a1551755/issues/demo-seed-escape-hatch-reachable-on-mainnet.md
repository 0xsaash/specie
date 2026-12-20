# The compiled-in public demo seed can still sign on mainnet through `--i-know-this-is-insecure`

**Severity**: Info
**Impact**: One command-line flag turns the release `specie-walletd` into a mainnet signing wallet over the public demo seed. Every such instance shares the same trees, so their leaves are reused across installations and anyone can sweep funds sent there. The other two test switches (`SPECIE_AT_REST_FAST_KDF`, `SPECIE_TEST_TREE_CACHE`) have no mainnet override, so this one is inconsistent with them.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/main.cpp:101-106, 180-181, 364-373, 424-472`; `wallet/walletd/src/seed_boot_policy.hpp:19-28`; `wallet/walletd/src/wallet_unlock.cpp:91-101`
**Found by agent:** sub-property-auditor, batch = security-properties.md "Test and demo switches are unreachable in production" (D)
**Violates security property:** `security-properties.md#secret-key-material-never-exists-in-cleartext-at-rest/test-and-demo-switches-are-unreachable-in-production`
**In scope of audit?** Yes. The property paragraph puts "the compiled-in demo seed" in scope as test-only code that reaches a production build.

## Description
`main()` fills the in-memory seed with the public demo seed (`0x42 || 0^63`) before it parses any option. Two gates refuse that seed on non-regtest networks:
- `demo_seed_boot_forbidden(seed_from_cli, is_regtest, allow_insecure, seed_enc_exists, await_setup)` at boot, and
- `unlock_seed_wallet`'s `is_demo_seed(...) && net != Regtest && !w.allow_insecure_seed` at unlock.

Both are bypassed by `--i-know-this-is-insecure` on every network, mainnet included. `--seed-hex` is refused off regtest (`main.cpp:224-230`). So on mainnet the "legacy" boot branch (`main.cpp:424-472`) can only ever run with the demo seed, and the flag's only effect there is to allow that. The tests assert this on purpose (`walletd_behavioral_harness.cpp:327-336`: "demo seed.enc on MAINNET + --i-know-this-is-insecure -> ALLOWED (escape hatch)").

The two environment-variable switches are handled differently: on mainnet they are stripped unconditionally (`main.cpp:294-302`), with no override. The sub-property says all three "cannot be enabled or reached on networks holding real value", and this one can.

## Attack Scenario and Steps
1. An operator copies a regtest or test invocation that includes `--i-know-this-is-insecure` (the flag exists only to make the demo seed work off regtest) and runs it with `--chain=main` without `--await-setup`. Or, as the code comment in `wallet_unlock.cpp` anticipates, the operator reuses a regtest `--passphrase` datadir whose `seed.enc` seals the demo seed, and adds the flag to clear the refusal.
2. walletd boots an unlocked mainnet signing wallet from the demo seed and hands out its receive address.
3. Any party, including every other walletd started the same way, derives the same trees. Two such instances sign different transactions with leaf 0 of address (0,0), so the one-time key is reused. Anyone can also simply sweep the coins.

**Attack Requirements and Assumptions:**
- Needs an explicit, loudly named command-line flag. The adversary cannot set it. This is a configuration footgun reachable in the release build, not a remote attack.
- The help text says "TESTING ONLY", and boot logs warnings.

## Impact on Users
Funds sent to a mainnet wallet booted this way are lost to anyone who wants them, and the wallet's one-time-key guarantee is void because the key is shared. The impact is the same as the other two switches, which the code already treats as never acceptable on mainnet.

## Technical Details / Code Analysis
`wallet/walletd/src/seed_boot_policy.hpp:19-28`:
```cpp
inline bool demo_seed_boot_forbidden(bool seed_from_cli, bool is_regtest, bool allow_insecure,
                                     bool seed_enc_exists, bool await_setup) {
  const bool using_demo_seed = !seed_from_cli && !seed_enc_exists && !await_setup;
  return using_demo_seed && !is_regtest && !allow_insecure;
}
```
`wallet/walletd/src/wallet_unlock.cpp:92-93`:
```cpp
  if (specie::walletd::is_demo_seed(seed.data(), seed.size()) && w.net != specie::wallet::Network::Regtest &&
      !w.allow_insecure_seed) {
```
`wallet/walletd/src/main.cpp:425-426` (legacy branch) uses the same condition. None of the three checks looks at `Network::Mainnet`. By contrast, `main.cpp:294-302` unsets the KDF and tree-cache switches whenever `net == Mainnet`.

## Reproduction
None (no toolchain). The existing test `walletd_behavioral_harness.cpp` case `h1_ins` already shows the mainnet unlock is allowed. End to end: `specie-walletd --chain=main --datadir=/tmp/x --i-know-this-is-insecure`, then `specie-wallet-cli getnewaddress`. It returns the address derived from `0x42||0^63`.

## Recommendations
Refuse the demo seed on mainnet unconditionally, the same way the environment switches are handled: make `allow_insecure` effective only on testnet, or compile the demo seed and the flag out of release builds. Keep the escape hatch for testnet if it is needed.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
