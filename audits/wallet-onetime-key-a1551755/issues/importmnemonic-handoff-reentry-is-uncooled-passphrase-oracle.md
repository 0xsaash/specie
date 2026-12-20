# `importmnemonic prepare_handoff=true` checks the passphrase of a prepared receiver outside the cooldown and tells right from wrong

**Severity**: Low
**Impact**: Someone holding the operator cookie of a prepared handoff receiver can guess the at-rest passphrase at full Argon2id speed, about 70 times the rate the cooldown allows. Once activated, the receiver keeps that passphrase, and `exportmnemonic` then hands over the mnemonic.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_rpc_setup.cpp:173-194` (`prepare_receiver`), `:253-283` (`importmnemonic` handler); `wallet/walletd/src/handoff_activation.cpp:26-36` (`require_empty_handoff_receiver`); cooldown helpers in `wallet/walletd/src/wallet_unlock.cpp:288-308`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#walletd-local-api-authentication-and-authorization/lock-unlock-and-idle-lock-state/passphrase-guessing-is-rate-limited`
**Violates security property:** `security-properties.md#walletd-local-api-authentication-and-authorization/lock-unlock-and-idle-lock-state/passphrase-guessing-is-rate-limited` (a durable attempt cooldown applies to every method that checks the passphrase). This also bears on custody-key confidentiality in the main property.
**In scope of audit?** Yes

## Description

walletd limits passphrase guessing with a shared counter. Each method that checks the at-rest passphrase calls `throw_if_passphrase_cooldown(w)` first, then `note_passphrase_miss(w)` on failure, or `note_passphrase_ok(w)` on success. After the third miss, each further miss imposes a wait of up to 300 s. The callers are `walletunlock`, `exportmnemonic`, `vaultsetlocation` (custom directory), `retirehandoff` and `activatehandoff` (through `authenticate_transfer`), and the disaster-recovery `importmnemonic` path (`check_directory`).

The handoff-receiver re-entry path of `importmnemonic` also checks the sealed passphrase, but it never touches the counter. On a receiver that has been prepared and not yet activated, `prepare_receiver` opens `seed.enc` with the caller's passphrase. A wrong passphrase and a right one produce different errors, and the mnemonic the caller supplies does not have to be the wallet's. Any valid BIP39 phrase will do. The result is an unthrottled oracle for the at-rest passphrase.

A prior run (`runs/sub-properties/2026-12-20-1359.md`, item 4) dismissed this path because it "already require[s] the mnemonic". It does not. The phrase is compared only after the passphrase has been checked, and the comparison returns its own distinct error.

## Attack Scenario and Steps

Setup: an operator prepares a receiving installation for a planned handoff (`importmnemonic <phrase> <passphrase> prepare_handoff=true`). The daemon keeps running, awaiting the activation package. That can take hours or days. `seed.enc` is sealed with tag `H`, `keys/` holds only `device.ticket`, and the datadir is otherwise in its creation state.

1. The attacker holds the receiver's operator cookie, for example through one of the front-end or proxy paths already filed (`dev-proxy-session-token-readable-by-any-local-process.md`, `tauri-walletd-rpc-forwards-every-method-without-allowlist-or-capability-acl.md`, `vite-preview-inherits-unguarded-operator-cookie-proxy.md`). It does not have the passphrase and cannot read the datadir.
2. The attacker generates any valid BIP39 mnemonic `M'`.
3. For each candidate passphrase `P` it calls `importmnemonic M' P false false true`:
   - Wrong `P`: `at_rest_read` fails, and the reply is `HANDOFF_DESTINATION_IN_USE: cannot authenticate the existing seed` (line 182).
   - Right `P`: the blob opens with tag `H`, `seed_from_blob` succeeds, and the reply is `HANDOFF_DESTINATION_IN_USE: the existing seed differs` (line 193).
   No state changes either way, because the throw comes before `prepare_wallet_handoff`. The cooldown counter is never touched, so `walletunlock` and `activatehandoff` keep their full attempt budget.
4. After the operator activates the receiver, `seed.enc` stays sealed under the same passphrase (walletd has no change-passphrase RPC). The attacker, still holding an operator credential for that daemon, calls `exportmnemonic P` and receives the mnemonic. While the wallet is unlocked it can also sign, and after any lock it can call `walletunlock P`.

**Attack Requirements and Assumptions:**
- Access: the operator credential of the receiving daemon, through the local API only. That is the "API access without the passphrase" adversary the cooldown exists for. Observer and delegated credentials cannot call `importmnemonic`.
- Window: only while the receiver is prepared and not yet activated. `require_empty_handoff_receiver` fails once activation writes state.
- Cost: one Argon2id `SENSITIVE` evaluation per guess (`wallet/core/src/at_rest.cpp:41-42`; 1 GiB, a few seconds), serialized by the global wallet mutex. That allows roughly 10^4 to 3·10^4 guesses a day. The cooldown caps steady-state guessing at one per 300 s, about 288 a day. The daemon accepts any non-empty passphrase (`vet_new_passphrase` only warns below 8 characters), so weak passphrases fall within reach.

## Impact on Users

A user who protects the wallet with a weak or moderate passphrase, and whose operator cookie leaks through a front-end path, loses the protection the cooldown was meant to give during the handoff window. Recovering the passphrase leads to the mnemonic, which discloses every address seed and tree secret. That is a custody-key confidentiality failure. The preconditions (a leaked operator cookie and a pending receiver) are narrow, hence Low.

## Technical Details / Code Analysis

`wallet/walletd/src/wallet_rpc_setup.cpp:279-283`. The `importmnemonic` handler routes `prepare_handoff=true` to `prepare_receiver` without calling any cooldown helper:

```cpp
        if (handoff) {
          if (overwrite || sole_device)
            throw JSONRPCError(RPC_INVALID_PARAMETER, "handoff preparation excludes overwrite and sole_device");
          return prepare_receiver(w, mnemonic, passphrase);
        }
```

`wallet/walletd/src/wallet_rpc_setup.cpp:173-194`:

```cpp
static UniValue prepare_receiver(WalletContext& w, const std::string& phrase, const std::string& passphrase) {
  require_empty_handoff_receiver(w);
  const auto installation = w.signing_installation();
  auto seed = bip39_to_seed(phrase);
  ScopeWipe wipe_seed(seed);
  const bool sealed = has_state_file(w.seed_path);
  if (sealed) {
    auto blob = at_rest_read(w.seed_path, passphrase);
    if (!blob)
      throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_DESTINATION_IN_USE: cannot authenticate the existing seed");
    ScopeWipe wipe_blob(*blob);
    if (blob->empty() || blob->front() != 'H')
      throw JSONRPCError(RPC_WALLET_ERROR,
                         "HANDOFF_DESTINATION_IN_USE: this seed was not sealed by handoff preparation");
    blob->front() = 'M';
    auto existing = seed_from_blob(*blob, nullptr);
    if (!existing)
      throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_DESTINATION_IN_USE: invalid existing seed");
    ScopeWipe wipe_existing(*existing);
    if (*existing != seed)
      throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_DESTINATION_IN_USE: the existing seed differs");
  }
```

Compare the sibling on the same receiver, `authenticate_transfer` (`wallet/walletd/src/wallet_rpc_transfer.cpp:17-25`), which `activatehandoff` uses:

```cpp
Bip39Seed authenticate_transfer(WalletContext& w, const std::string& passphrase, bool receiver) {
  throw_if_passphrase_cooldown(w);
  auto blob = at_rest_read(w.seed_path, passphrase);
  if (!blob) {
    note_passphrase_miss(w);
    throw JSONRPCError(RPC_WALLET_PASSPHRASE_INCORRECT, "cannot authenticate the sealed wallet");
  }
  ScopeWipe wipe_blob(*blob);
  note_passphrase_ok(w);
```

The precondition is satisfied on a prepared receiver. `require_empty_handoff_receiver` (`handoff_activation.cpp:26-36`) only requires that `keys/` contain nothing but `device.ticket` and that the datadir be in creation state. `seed.enc` lives in the datadir root (`main.cpp:310`), not in `keys/`. The sealed branch of `prepare_receiver` exists precisely so that the same call can be repeated on a prepared receiver. `importmnemonic` requires `w.km` to be unset (line 256), which holds on a receiver awaiting activation.

The ordinary-restore path in `wallet_restore.cpp:125-140` also calls `at_rest_read` without the cooldown. Static reading did not show an observable difference there between a right and a wrong passphrase when the phrase is not the wallet's: `sealed_match` is `false` or `nullopt`, and both lead to the same `IMPORT_OVERWRITE_NOT_ARMED`/`SECOND_DEVICE_UNCONFIRMED` refusal. It should still go through the counter for uniformity.

## Reproduction

None (no build toolchain in this container). To confirm on a regtest build: prepare a receiver with `importmnemonic <phraseA> "correct horse" false false true`. Then call `importmnemonic <any other valid phrase> "wrong" false false true` five times in a row. Each call returns immediately with `cannot authenticate the existing seed`, and none returns the cooldown message. Next, call with `"correct horse"` and observe `the existing seed differs`. Finally, call `activatehandoff` with a wrong passphrase and observe that the cooldown counter starts at zero.

## Recommendations

Wrap the `at_rest_read` in `prepare_receiver`, and in `restore_from_mnemonic`, in the same `throw_if_passphrase_cooldown` / `note_passphrase_miss` / `note_passphrase_ok` sequence the other paths use. Better still, move the counter into one helper, `check_sealed_passphrase(w, passphrase)`, that every caller must use, so that no new path can bypass it. Return one indistinguishable error for "wrong passphrase" and "different seed" on re-preparation.

## Validation Information
[This section is to be filled in only by the issue-validator agent]
