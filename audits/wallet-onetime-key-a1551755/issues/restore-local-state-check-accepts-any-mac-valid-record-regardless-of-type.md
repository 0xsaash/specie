# Restore's local-state check counts any MAC-valid blob at any wallet path as "verified", without checking record type or network, and the same MAC key is published as tags in the backup folder

**Severity**: Info
**Impact**: Hint-quality fragility, with no reachable exploit under the adversary model. `importmnemonic`'s decision that a data directory "already belongs to this phrase" (which skips the sole-device confirmation and the restore-pending marker) rests on a check that ignores what kind of record it authenticated. The only thing separating the record kinds of the single wallet MAC key is in-body magic, and this reader does not look at it.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_restore.cpp:35-89` (`local_restore_state`, `check_record`), `:123-160` (`restore_from_mnemonic`: `prior_wallet_exists`, conflict test, `resume_device`, `need_sole`), `:188-196` (restore-pending marker skipped when `resume_device`); `wallet/core/src/wallet_mac.cpp:22-60` (single MAC domain); `wallet/walletd/src/wallet_vault_store.cpp:72-84` (`replica_prefix`, which publishes a MAC tag in a backup-folder filename); `wallet/walletd/src/installation_storage.cpp:61-66` (`installation_record_path`, a MAC tag used as a filename)
**Found by agent:** sub-property-auditor, batch = `security-properties.md` "Integrity and provenance of on-disk signing state" › "File authentication binds type, scope and role" (line 228)
**Violates security property:** `security-properties.md#integrity-and-provenance-of-on-disk-signing-state/file-authentication-binds-type-scope-and-role`
**In scope of audit?** Yes. Restore and the second-device confirmation are in scope, and the adversary may supply an altered snapshot and create files in shared locations.

## Description

All seed-keyed wallet records (highwater, tree files, keychain, bindings.dat, history.dat, used/invoice sets, the restore, fresh, fence and vault markers, ranges.dat, installation records, handoff authority and request) are MAC'd with one key: `sha256("SPCHWMAC" || seed_for(0,0,0))` for the active account (`wallet_mac.cpp:22-46`). Kinds are told apart only by an 8-byte magic at the start of the body. Network-scoped markers add a network byte (`read_network_marker`, `wallet_state_files.cpp:51-62`). Every loader I checked verifies the MAC and then the magic, and where relevant the fingerprint, network, (change, index) AAD or the exact expected body: `highwater_deserialize`, `KeyManager::read_tree`/`open_keychain`, `BindOnceSigner::load`, `binding_store_seed_matches`, `load_outbound`, `marker_frame_read`, `read_record`, `read_installation_record`, `RecoveryJournal::read`, `verify_handoff_authority` and `handoff_request`.

The exception is `local_restore_state` in `wallet_restore.cpp`. For 12 fixed paths (ranges.dat, highwater, used, invoices, origin.fresh, recovered.marker, fence, vault.synced, vault.fresh, backup-pending, created.pending, history.dat), plus `keys/keychain` and every `keys/tree*`, it sets `state.verified = true` whenever `wallet_mac_verify_strip` succeeds. It never compares the magic to the kind expected at that path, never checks the network byte of network markers, and does not need the body to parse:

```cpp
// wallet/walletd/src/wallet_restore.cpp:49-66
auto check_record = [&](const sfs::path& path) {
  ...
  } else if (wallet_mac_verify_strip(record, seed_for)) {
    state.verified = true;
  } else {
    state.failed = true;
  }
};
```

`state.verified` is then authority for the restore:

```cpp
// wallet/walletd/src/wallet_restore.cpp:151-160
const bool installed_device =
    ticket || has_state_file(range_store_path(w)) || (!keys.empty() && has_state_file((keys / "device_id").string()));
const bool resume_device = state.verified && installed_device && !pending_import;
...
const bool need_sole = !resume_device && !sole_device;
```

When `resume_device` is true, the `SECOND_DEVICE_UNCONFIRMED` gate is skipped and the restore-pending marker is not written (`:188-196`), so the later restore-tier handling treats the directory as a continuing device and not as a restore.

The same MAC key is also used to make tags that are published outside the private data directory:
- `replica_prefix` (`wallet_vault_store.cpp:73-77`) computes `MAC(k, "SPCVFILE" || net)` and puts its hex in the filename of every vault replica in the configured backup folder. The operator guide recommends a synced folder for this. Anyone who can list that folder gets a valid `(body, tag)` pair, and the 41-byte file `"SPCVFILE" || net || tag` passes `wallet_mac_verify_strip` under the wallet key.
- `installation_record_path` (`installation_storage.cpp:61-66`) does the same with `MAC(k_account0, "SPCINDX1")`. For account 0 that key is the wallet key.

No loader that checks its magic accepts either body, so these tags are harmless everywhere except `check_record`, which accepts them.

## Attack Scenario and Steps

1. The attacker reads the victim's synced backup-folder listing and computes the bytes `"SPCVFILE" || 0x01 || <tag from filename>`.
2. The attacker gets those bytes to the path `history.dat` (or any of the 14 checked paths) of a data directory the victim will restore into, plus an empty `keys/device_id`. This is the step the adversary model does not grant: the attacker cannot write the victim's private files. It is possible only through an attacker-supplied "altered snapshot" of the data directory.
3. The victim runs `importmnemonic` there. `state.verified` is true and `installed_device` is true, so the restore runs as a resumed device. It is not asked to confirm sole ownership and no restore-pending marker is written.

A *stale genuine* snapshot of the victim's own data directory gives the attacker the same `state.verified` with records of the right type. So the type confusion adds capability only for an attacker who can read the backup folder but has never had a genuine record. That is why this is Info.

**Attack Requirements and Assumptions:**
- The attacker can read backup-folder filenames, which are not encrypted, and can deliver files into the restore target directory. The second part is outside the stated model except through the altered-snapshot clause.

## Impact on Users

None demonstrated. The finding records that one authority decision on the restore path depends on "some record authenticated", not "the record expected here authenticated". It also records that the generic MAC key serves both as a record authenticator and as a public filename tag. One more reader that drops its magic check, or one new record kind whose expected body equals a published message, would turn this into a forgery.

## Technical Details / Code Analysis

See the excerpts above. `wallet_mac.h` describes the MAC as covering "magic || fingerprint || payload". Only the readers enforce the magic, and `check_record` is the reader that does not. Compare `binding_store_seed_matches` (`binding_store.cpp:53-68`), which the same function uses for `bindings.dat` and which does check `MAGIC` before the MAC.

This shares its root cause (one MAC key, kind separation by convention only) with `issues/plausible/handoff-activation-authority-shares-generic-wallet-mac-key.md`. That issue concerns the handoff authority reader, which checks the exact body. This one concerns a different reader that checks no type at all, and the public-tag oracle.

## Reproduction

None. A unit test would confirm it. Write a fresh data directory containing only `keys/device_id` and a `history.dat` whose content is `"SPCVFILE" || uint8(net) || MAC` (computed with `wallet_mac_append` over the 9-byte body for the phrase's account key). Call `restore_from_mnemonic(..., overwrite=false, sole_device=false)`. It should succeed, without `SECOND_DEVICE_UNCONFIRMED` and without creating `recovered.marker.pending`. With a random `history.dat` it should fail with `RESTORE_STATE_CONFLICT` or `SECOND_DEVICE_UNCONFIRMED`.

## Recommendations

In `check_record`, pass the expected magic for each path and require it, and the network byte for network markers. Better, reuse each file's real loader. Derive per-kind MAC keys (`sha256(kind || seed)`) so that a tag for one kind can never verify as another. Do not publish raw MAC tags under the record key: derive filename selectors from a separate key, as the vault scope tag already does with `crypto_generichash`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
