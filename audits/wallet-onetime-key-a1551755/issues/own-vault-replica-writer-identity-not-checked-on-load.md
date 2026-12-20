# The own vault replica is loaded without checking its authenticated writer, so another writer's snapshot at the own path is treated as "own"

**Severity**: Info
**Impact**: Any authentic same-scope snapshot placed at this installation's replica path is accepted as its own backup at unlock, before every spend and on every autosave. That includes another writer's snapshot or a retired predecessor's. It satisfies the "configured vault is present" gates and is merged as if it were this writer's record. No leaf reuse follows today, because the merge is a union over the authoritative local `bindings.dat`. The writer scoping that the handoff path enforces is missing on every other path.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_vault_store.cpp:91-102` (`read_own_vault`), `:132-147` (`load_own_vault`), `:149-158` (`refresh_signing_replicas`), `:160-183` (`seal_vault_merged`), `:199-202` (`vault_is_own_replica`, never called); `wallet/walletd/src/wallet_signer_setup.cpp:247-319` (`build_bind_signer`); compare `wallet/walletd/src/handoff_state.cpp:173-180`
**Found by agent:** sub-property-auditor, batch = security-properties.md "Encrypted vault and backup integrity" children (item D)
**Violates security property:** `security-properties.md#encrypted-vault-and-backup-integrity/vault-authentication-and-scope-binding` (the "scoped to ... writer, so containers from another ... writer ... are rejected" clause)
**In scope of audit?** Yes

## Description

A sealed vault container is authenticated under the vault key and bound to (seed fingerprint, network, account) by a keyed scope tag in the AEAD associated data (`vault.cpp:293-318, 355-385`). The writer identity is not part of the scope. It sits inside the authenticated plaintext (`VaultWriter`, `vault.cpp:83-90`, `132-146`). Any installation of the same seed, account and network produces containers that pass `Vault::open` for every other such installation.

Within one scope, the only thing that separates "this writer's replica" from "another writer's replica" is the file name (`writer_replica_for`, `wallet_vault_store.cpp:79-84`). `read_own_vault` opens whatever file is at that path and returns its content without comparing `content->writer->device_id` to `w.device_id`:

```cpp
// wallet/walletd/src/wallet_vault_store.cpp:91-102
std::optional<VaultContent> read_own_vault(const WalletContext& w, const sfs::path& own) {
  ...
  auto content = Vault::open(w.vault_key, w.vault_scope(), bytes);
  if (!content)
    throw std::runtime_error("signing-range vault is unreadable or unauthenticated: " + own.string());
  return content;
}
```

A helper that does the check exists but nothing calls it:

```cpp
// wallet/walletd/src/wallet_vault_store.cpp:199-202
bool vault_is_own_replica(const WalletContext& w, const std::vector<uint8_t>& blob) {
  const auto content = Vault::open(w.vault_key, w.vault_scope(), blob);
  return content && content->writer && content->writer->device_id == w.device_id;
}
```

The handoff source path is the only caller that enforces writer identity on the own replica:

```cpp
// wallet/walletd/src/handoff_state.cpp:173-178
      const auto own = read_own_vault(w, w.vault_path);
      ...
      if (!copy.writer || copy.writer->device_id != w.device_id)
        throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_SHARED: found a backup from another writer");
```

Unlock (`build_bind_signer` → `read_own_vault` → `load_own_vault`), the pre-spend refresh (`refresh_signing_replicas`) and autosave (`seal_vault_merged`) all accept a foreign-writer snapshot as "own". In particular:
- `build_bind_signer` (`wallet_signer_setup.cpp:311-313`) refuses a previously claimed wallet whose own replica is missing. A foreign-writer snapshot at that path satisfies the check.
- `refresh_signing_replicas` (`:149-158`) throws "configured signing-range vault is missing" only when the file is absent. Any same-scope snapshot satisfies it.
- `load_own_vault` calls `remember_writer(w, disk)` (`:144`), which records the foreign writer's sequence in `ranges.dat`. Later, `HANDOFF_SOURCE_SHARED` (`handoff_state.cpp:165-168`) permanently refuses handoff.

## Attack Scenario and Steps

No leaf-reuse attack was found:
1. The user keeps the vault in a shared or cloud backup folder (`vaultsetlocation`). The folder host, or a sync conflict, replaces `vault-<scope>-<hash(A)>.bin` with writer B's authentic replica (B is a second installation of the same seed, or a retired handoff predecessor).
2. Installation A unlocks or spends. `read_own_vault` accepts B's snapshot as A's own. `load_own_vault` unions B's bindings, freezes and recovery leaves into A's signer, which is harmless. It also unions B's range claims into `w.ranges`. If B holds any claim, that conflicts with A's whole-tree claim and freezes the branch (availability only). It records B's sequence.
3. A's autosave reseals the merged state under A's writer and overwrites the file.

Because the local `bindings.dat` is authoritative and the merge is a union, no binding, freeze or recovery leaf is lost. The consequences are availability (branch freezes, permanently refused handoff) and the loss of the "own backup is present and is ours" signal. Some sibling properties lean on that signal: the missing-vault gate and writer-sequence monotonicity.

**Attack Requirements and Assumptions:**
- Write access to the configured backup folder (the threat model's "stale or altered backup" adversary), plus an authentic same-scope snapshot from another writer of the same seed.
- No knowledge of the vault key is needed. The attacker only moves an existing authentic file.

## Impact on Users

None for one-time-key safety today. The finding is a fragility and a divergence between sibling paths. The writer identity, which the spec says each snapshot authenticates (`#ws-snapshot-writer-auth-sequence`), is checked on handoff and nowhere else. Any future logic that trusts `read_own_vault` to return this writer's snapshot would be wrong. Examples are sequence-based rollback detection, or treating the own replica's ranges as this writer's authority.

## Technical Details / Code Analysis

See the excerpts above. The writer ID on disk is not always the installation ID. After a Tier-2 reclaim, the file name is keyed by `installation_device->id` (`writer_replica`, `wallet_vault_store.cpp:86-89`), but the snapshots carry `w.device_id = identity.range_owner` (`wallet_signer_setup.cpp:294`). A correct check must therefore compare against `w.device_id` after it is final, which is what `vault_is_own_replica` and the handoff path do.

## Reproduction

None (static). Suggested test: create two installations A and B of one seed with vault directories in the same folder. Copy B's `vault-…-<hash(B)>.bin` over A's `vault-…-<hash(A)>.bin`, then unlock A. Today unlock succeeds and `ranges.dat` records B's writer sequence. With a writer check, unlock should report that the own backup belongs to another writer.

## Recommendations

In `read_own_vault` (or its callers other than the passive `import_vault`), require `content->writer && content->writer->device_id == w.device_id` once `w.device_id` is settled. Call `vault_is_own_replica` or remove it. Treat a foreign-writer snapshot at the own path like a missing own replica: refuse it and keep the file for a passive `vaultimport`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
