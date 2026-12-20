# The vault writer's scan checkpoint is never checked, the writer sequence gates no decision and restarts at 1 after a reclaim, and Tier-1 rests on a separate marker (verification gap, no current attack)

**Severity**: Info
**Impact**: No leaf reuse today. The documented guard "recovery authorization requires a newer sequence from another writer and a verified scan checkpoint" has no implementation. The only recovery authority that exists, Tier 1 via `vault.synced`, carries none of that evidence and is unreachable today only because no production code writes the marker.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_vault_store.cpp:23-70, 132-147, 246-303` (`remember_writer`, `seal_writer_snapshot`, `load_own_vault`, `import_vault`); `wallet/walletd/src/wallet_signer_setup.cpp:250-313` (reclaim keeps the predecessor writer id); `wallet/walletd/src/wallet_recovery_markers.cpp:30-34, 108-119, 373-409` (`restore_tier`, `store_vault_checkpoint`, `load_vault_synced`); `wallet/walletd/src/wallet_coins.cpp:54-59` (`coin_vault_cleared`); `wallet/walletd/src/wallet_scan.cpp:122-123`; `wallet/walletd/src/handoff_state.cpp:165-181`; `wallet/core/src/vault.cpp:80-145`
**Found by agent:** sub-property-auditor, batch = security-properties.md line 95 (Writer checkpoint and sequence monotonicity)
**Violates security property:** `security-properties.md#encrypted-vault-and-backup-integrity/writer-checkpoint-and-sequence-monotonicity`
**In scope of audit?** Yes

## Description

The wallet spec (`#ws-snapshot-writer-auth-sequence`) says: "Each backup snapshot authenticates its writer identity, a strictly increasing sequence reserved durably before export, and the writer's last scanned block height and hash." `wallet/docs/file-formats.md` (`#ff-writer-stamped-scoped-only`) adds: "Recovery authorization requires a newer sequence from another writer and a verified scan checkpoint."

Reading the code against these statements shows four things.

1. **The scan checkpoint is written but never read.** `seal_writer_snapshot` stamps `scanned_height`/`scanned_hash` from the tracker (`wallet_vault_store.cpp:59-65`), and `parse_content` checks only that the pair is well formed (`vault.cpp:133-144`). No caller in `wallet/walletd/src` or `wallet/core/src` compares a snapshot's checkpoint with the chain or with local state (checked with grep for `scanned_height`/`scanned_hash`). Nothing "verifies" the checkpoint.

2. **The writer sequence gates no acceptance decision.** `remember_writer` only raises the stored per-writer maximum (`wallet_vault_store.cpp:28-38`). `load_own_vault` and `import_vault` merge every authentic snapshot by union, whatever its sequence. The sequence is read in only three places: snapshot creation (`last + 1`), the `previously_claimed` test (`wallet_signer_setup.cpp:223`), and the handoff-source checks `vault_sequences.size() == 1` and own copy "not ahead" (`handoff_state.cpp:165-181`). No path rejects, or withholds authority from, a snapshot because its sequence is stale or not "newer from another writer".

3. **The sequence is not strictly increasing per writer identity across a reclaim.** On a sole-device reclaim into a fresh data directory on the same installation, `register_wallet_device` returns `owner = <old primary id>`. `build_bind_signer` keeps it as `identity.range_owner`, and `w.device_id` becomes the old writer id (`wallet_signer_setup.cpp:272-294`). `keys/ranges.dat` is absent, so `vault_sequences` is empty. With no own vault, the first `seal_writer_snapshot` issues `last_sequence(old id) + 1 = 1`. The lost device may already have published snapshots with sequences 1..N under the same authenticated writer id. Two different snapshots can now carry the same (writer, sequence) pair.

4. **Tier-1 "recovery authorization" is a separate seed-keyed marker.** `restore_tier` returns 1 whenever `vault_synced` is true (`wallet_recovery_markers.cpp:30-34`). `vault_synced` comes only from an authentic `vault.synced` marker (`load_vault_synced`, lines 373-409), whose payload is a height. It records no writer, sequence or checkpoint. Tier 1 skips the Tier-2 stride (`wallet_scan.cpp:122`), clears restore quarantine and the `RECOVERY_RISK` warning for any coin at an address without a local binding (`coin_vault_cleared`, `wallet_coins.cpp:54-59`), and lifts the Tier-2 settle condition in `single_device_topology`. In this tree, `store_vault_checkpoint`/`persist_vault_synced` have no production caller. Only test harnesses call them (`walletd_binding_test.cpp:579`, `walletd_behavioral_harness.cpp:354,378`). `vaultimport` never sets `tier1_armed`.

So the sub-property holds today, but only because Tier 1 cannot be reached, not because the sequence/checkpoint rule is enforced. If any future path wrote `vault.synced`, for example to "enable Tier 1 after importing a backup" as the `RECOVERY_WARNING` text still suggests ("Importing your binding vault (Tier-1) clears coins whose keys provably never signed"), it would grant recovery authority with none of the documented evidence. That is exactly the case `restore-trust-model.md` rules out: "A recent block hash and an unseen writer sequence cannot establish that the backup includes the last payment."

## Attack Scenario and Steps

No current attack. Each gap could be confirmed by these checks:
1. Checkpoint unverified: import a vault whose writer checkpoint names a block hash not on the node's chain. Expected: it merges and nothing refuses or flags it.
2. Sequence restart: on regtest, create wallet S in D1, run `vaultexport` three times (sequences 1..3), lose D1, then run `importmnemonic sole_device=true` into a fresh D2 on the same `installation_dir`. Expected: the first snapshot written by D2 carries `writer.device_id == <D1 writer id>` and `sequence == 1`.
3. Tier-1 marker: grep shows no non-test writer of `vault.synced`. A test that plants an authentic `vault.synced` (with `persist_vault_synced`) in a restored wallet would show the stride skipped and `coin_vault_cleared` true for unbound addresses.

**Attack Requirements and Assumptions:**
- Tier 1 cannot be reached without a `vault.synced` MAC'd under the seed, which production never writes. An attacker cannot forge one.

## Impact on Users

None today. The documentation describes a safeguard that does not exist. The UI and warning text still advertise Tier 1 ("Importing your binding vault (Tier-1) clears coins …") while the code never grants it. The reader that would grant it trusts a marker scoped only to the seed and network. These are latent hazards for the next change to the restore path.

## Technical Details / Code Analysis

`wallet/walletd/src/wallet_vault_store.cpp:45-69`. The checkpoint is stamped, and the sequence is reserved before sealing (this part holds):
```cpp
  const auto last = last_sequence(w, w.device_id);
  ...
  VaultWriter writer{w.device_id, last + 1};
  if (w.tracker && w.tracker->last_scanned() >= 0) { ... writer.scanned_height = height; writer.scanned_hash = *hash; }
  content.writer = writer;
  // Reserve the sequence durably before any bytes can leave this device.
  remember_writer(w, content);
  return Vault::seal(w.vault_key, w.vault_scope(), content);
```

`wallet/walletd/src/wallet_vault_store.cpp:293-294`. Import records the incoming writer's sequence but never compares it:
```cpp
  if (!from_retired_source || !res.conflicts.empty())
    remember_writer(w, *incoming);
```

`wallet/walletd/src/wallet_signer_setup.cpp:272-294`. Reclaim keeps the predecessor's writer id:
```cpp
      auto check_owner = [&](const std::vector<RangeRecord>& records) {
        for (const auto& r : records) {
          if (identity.range_owner.empty())
            identity.range_owner = r.device_id;
          ...
    w.device_id = identity.range_owner.empty() ? identity.id : identity.range_owner;
```
(`identity.range_owner` arrives non-empty from `register_wallet_device` as the old primary id, `installation.cpp:271-277`.)

`wallet/walletd/src/wallet_coins.cpp:54-59`. What Tier 1 would clear:
```cpp
bool coin_vault_cleared(const WalletContext& w, const Coin& c) {
  if (!w.vault_synced || !w.signer || !w.km)
    return false;
  auto p = w.km->locate_owner(c.owner);
  return p && !w.signer->is_address_used(p->first, p->second);
}
```

## Reproduction

None (no build tools in this environment). The tests in "Attack Scenario and Steps" would confirm each point.

## Recommendations

- Remove the Tier-1 reader (`load_vault_synced` setting `vault_synced = true`) and the dead `store_vault_checkpoint`/`persist_vault_synced`, or, if Tier 1 is wanted, make it require the documented evidence: a snapshot from another writer with a sequence above every locally recorded one and a checkpoint verified on the active chain. Bind the marker to that snapshot.
- Either verify the writer checkpoint on import, at least as "on our chain and not above our tip", or document it as informational. Align `file-formats.md` and the `RECOVERY_WARNING` text with what the code does.
- On reclaim, carry the predecessor's sequence forward from any replica that can be read, or start the reused writer id at a sequence that cannot collide (for example a random high base or a new epoch field), so (writer, sequence) stays unique.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
