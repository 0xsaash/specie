# A selected backup folder's default `vault.bin` is never checked, so the documented legacy `SPCVAULF` block and the live-writer scope check do not exist

**Severity**: Info
**Impact**: An older-release (`SPCVAULF`) or other live writer's default `vault.bin` in the chosen backup folder is silently ignored instead of blocking or being merged. The bindings it holds therefore never reach the conflict check. Today this is a doc-code divergence and a loss of defense in depth, not a demonstrated leaf reuse.
**Validation Status**: Plausible
**Location**: `wallet/core/src/vault.cpp:306-318` (`Vault::scope_match`), `:355-362` (`Vault::open`); `wallet/walletd/src/wallet_vault_store.cpp:91-102` (`read_own_vault`), `:150-174` (`seal_vault_merged`), `:203-220` (`select_vault_directory`), `:222-243` (`autosave_vault`); `wallet/walletd/src/wallet_signer_setup.cpp:244` (reload path); `wallet/docs/file-formats.md:98-107`
**Found by agent:** sub-property-auditor, batch = security-properties.md lines 202-208 (D: Legacy and unscoped records cannot establish authority)
**Violates security property:** `security-properties.md#upgrade-and-format-migration-preserve-signing-state/legacy-and-unscoped-records-cannot-establish-authority` (verification gap; the lost evidence bears on `#encrypted-vault-and-backup-integrity/backup-location-management-preserves-records`)
**In scope of audit?** Yes

## Description

`wallet/docs/file-formats.md:98-107` (extracted as a spec statement at `spec-statements.md:1109`) says:

> A directory may also contain a live writer's default `vault.bin`. The wallet checks it on selection, save and reload. The container's scope tag ... A matching tag selects a candidate whose ciphertext must authenticate before any records are merged. An older unscoped `SPCVAULF` default blocks the operation because its account and network cannot be established.

The code has the primitive for this. `Vault::scope_match` returns `Matching`, `Unrelated` or `Indeterminate`, and it returns `Indeterminate` for the legacy unscoped magic `SPCVAULF`. But `scope_match` has exactly one caller, `Vault::open`, which collapses everything that is not `Matching` into `nullopt`. No walletd code ever opens `<selected folder>/vault.bin`:

- `select_vault_directory` calls `seal_vault_merged(w, writer_replica(w, dir), true)`. That reads only this writer's own replica in the new folder and the currently configured `w.vault_path`.
- `autosave_vault` and the reload in `build_bind_signer` (`wallet_signer_setup.cpp:244`) read only `w.vault_path`, which is the writer's own replica (`vault-<scope>-<writer>.bin`) when a folder is selected.
- A grep for `vault.bin` in `wallet/walletd/src` finds only the data directory's own default path (`main.cpp:354`, `wallet_restore.cpp:217`, `wallet_signer_setup.cpp:216/244`, the handoff and disaster receivers). No path joins the selected folder with `vault.bin`.

So `VaultScopeMatch::Indeterminate` is dead code. The documented outcome ("blocks the operation") is replaced by "ignored":

- A legacy `SPCVAULF` default in the folder grants nothing, so the sub-property's literal claim (non-authoritative) holds. But the refusal the documentation promises is missing. If that file is the live vault of an installation still running an older release that shares this folder, its bindings are dropped from conflict detection without any signal.
- A current-format, matching default `vault.bin` belonging to another live writer is not merged either. That writer's bindings never reach the double-sign check, the freeze logic or range-overlap detection on this installation.

## Attack Scenario and Steps

No attack has been demonstrated. Exposure arises in this deployment:
1. Installation A keeps its data directory, and so its default `vault.bin`, inside a synced folder F, either an older release writing `SPCVAULF` or a current one.
2. Installation B, holding the same seed through a user mistake (second device or old restore), selects F as its backup folder. Per the documentation, B should block (legacy) or merge A's records (current).
3. Instead, B writes its own `vault-<scope>-<B>.bin` and never reads A's `vault.bin`. A, with no folder selected, reads only its own `vault.bin`. Neither ever sees the other's bindings, so the vault-merge double-sign alarm, which the design relies on to catch a second active signer, cannot fire.

**Attack Requirements and Assumptions:**
- Two installations of one seed, which other gates (installation records, copy detection, sole-device confirmation) are meant to prevent, plus a shared folder. This is a missing second line of defense, not a direct path to reuse.

## Impact on Users

Loss of a documented detection layer. If another flaw lets two installations of one seed sign (see the filed copy and network-filesystem issues), this shared-folder arrangement removes the alarm that would otherwise freeze the affected owners. A user who upgrades from a release that wrote `SPCVAULF` defaults gets no error telling them that folder state was not consulted.

## Technical Details / Code Analysis

`wallet/core/src/vault.cpp:306-318`:
```cpp
VaultScopeMatch Vault::scope_match(const Seed& key, VaultScope scope, const std::vector<uint8_t>& blob) {
  if (blob.size() < sizeof(BLOB_MAGIC))
    return VaultScopeMatch::Unrelated;
  if (std::memcmp(blob.data(), UNSCOPED_MAGIC, sizeof(UNSCOPED_MAGIC)) == 0)
    return VaultScopeMatch::Indeterminate;
  ...
```
`wallet/core/src/vault.cpp:360-362` is the only consumer:
```cpp
  if (blob.size() < HEADER_SIZE + crypto_aead_xchacha20poly1305_ietf_ABYTES ||
      scope_match(vault_key, scope, blob) != VaultScopeMatch::Matching)
    return std::nullopt;
```
`wallet/walletd/src/wallet_vault_store.cpp:150-157` shows that the merge sources are only the target path and the current path:
```cpp
static std::vector<uint8_t> seal_vault_merged(WalletContext& w, const std::string& path, bool selecting = false) {
  std::vector<VaultContent> sources;
  if (auto target = read_own_vault(w, path))
    sources.push_back(std::move(*target));
  ...
  if (selecting && path != w.vault_path && w.vault_replica_expected) {
    auto source = read_own_vault(w, w.vault_path);
```

## Reproduction

None yet. Suggested test: create a folder F that contains (a) a file `vault.bin` starting with `SPCVAULF`, and (b) in a second run, a `vault.bin` sealed by another writer of the same seed and scope that holds a binding conflicting with a local one. Call `vaultsetlocation F`, then `send`. Expected per the documentation: (a) the operation is refused, and (b) a double-sign alarm and freeze. Predicted from the code: both succeed silently.

## Recommendations

Either implement the documented check, or remove the claim and the dead `Indeterminate` branch. To implement it: on selection, save and reload, read `<folder>/vault.bin` if present; refuse on `Indeterminate`; on `Matching`, AEAD-open it and union-merge it (bindings, freezes, ranges) as a passive peer replica; ignore it on `Unrelated`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
