# Handoff retirement is recorded only in the installation record, so an older copy of that one file re-enables the retired source

**Severity**: Low
**Impact**: After a planned handoff A→B, putting back an older authentic copy of A's installation record (for example from a home-directory backup) makes A an active primary signer again, starting at the same cursors that B inherited. Two active signers then begin on the same next leaf of every address. For a retired recovery source, both installations report verified `RESUME` coverage and draw fresh Band-3 leaves independently.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/installation.cpp:50-69` (`ExclusiveSource::retire`), `wallet/walletd/src/installation_storage.cpp:130-152` (`active_network_record`), `wallet/walletd/src/installation_recovery.cpp:147-170` (`open_disaster_recovery`), `wallet/walletd/src/handoff_retirement.cpp:61-84` (`retire_handoff`), `wallet/walletd/src/wallet_signer_setup.cpp:161-373` (`build_bind_signer`; checks no datadir-local retirement evidence)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 80 (Planned handoff moves signing authority without overlap)
**Violates security property:** `security-properties.md#planned-handoff-moves-signing-authority-without-overlap/retire-before-export` (also `#single-active-ordinary-signer-per-seed/ownership-and-installation-records-are-immutable-or-monotone`, `#disaster-recovery-evacuation-never-reuses-a-leaf/recovery-coverage-is-continuous/recovery-handoff-between-recovery-installations`, and `#restore-rollback-and-recovery-from-lost-state/rollback-resistance-of-local-signing-state`, which lists the installation record by name)
**In scope of audit?** Yes

## Description

Retirement writes exactly one durable fact: the source's installation record (`~/.specie-wallet-installation/<seed-index>`) is rewritten to state `Retired` (`ExclusiveSource::retire`, `installation.cpp:64-68`). Nothing in the source data directory changes. Its `bindings.dat`, `ranges.dat`, `vault.bin`, `keys/device.ticket` and tree files are left as they were when the snapshot was staged, apart from `keys/handoff.stage`, which also exists for a source that staged but never retired.

At every later unlock, the only retirement check is the record state:
- ordinary source: `active_network_record` throws `HANDOFF_SOURCE_RETIRED` when `record.data[1] == Retired` (`installation_storage.cpp:145-146`);
- recovery source: `open_disaster_recovery` throws on `Retired` (`installation_recovery.cpp:156-157`).

The record is authenticated by a seed-keyed MAC but has no anti-rollback counter. An older authentic copy of the record (`Assigned`, `Reclaimed`, `Activated`, `RecoveryOnly` or `ActivatedRecovery`) passes `read_installation_record` and `network_record`. The rest of the identity still matches: the installation salt in `record.data[2..18)` changes only on reclaim, so `placement(...)` and the ticket's placement and primary-id checks in `register_wallet_device` / `primary_at` still succeed. The source is primary again.

The spec says retirement must hold across restarts (paper `#bx-prop-handoff`: "both SignMonotonic and SignEvac refuse once retired (persisted across restarts by (A2))"). The audit's property list says restoring an older authentic copy of any single signing file, the installation record included, must not lower the effective next leaf. Retirement status is a signing-relevant bit held in one file, with no second, independently stored copy to take the maximum against.

The recovery journal head (`recovery-<id>.head`) lives in the same installation directory. It protects against rollback of the *data directory*: a head-hash mismatch gives `RECOVERY_JOURNAL_UNVERIFIED`. It does not protect against rollback of the *record* alone. When only the record file is older, the head and `bindings.dat` still agree, and `recovery_use()` returns `Resume`.

## Attack Scenario and Steps

Ordinary source:
1. A (primary, cursor `c` on address X) performs `stagehandoff` → `retirehandoff` → B `activatehandoff`. B's floors for X are at least `c`, and B signs its next payment at leaf `c`.
2. A's OS home directory, which holds `~/.specie-wallet-installation`, is restored from a backup made before the handoff. A's wallet data directory is on another volume, or was not part of the restore, so it keeps its placement (path, `st_dev`, `st_ino`).
3. `walletunlock` on A: the record reads `Assigned`, the ticket and placement match, and A is primary. `build_bind_signer` succeeds with A's whole-tree ranges and vault.
4. A signs a payment from X. `next_leaf_for` returns `max(c, chain-observed floor + 1, …)`. If B's spend at leaf `c` is unconfirmed (mempool only) or withheld, A signs leaf `c` over a different digest. The one-time key at (X, c) has now signed two messages.

Recovery source:
1. Recovery installation R (`RecoveryOnly`, journal coverage verified) hands off to R'. R's record becomes `Retired`.
2. Only R's record file is restored to its earlier `RecoveryOnly` copy. The head and the data directory are current.
3. R opens. `recovery_use()` = `Resume`, because the head hash matches `bindings.dat` and the coverage matches. R' is also `Resume`. Both draw fresh Band-3 leaves uniformly from the same remaining set, which breaks the "only the exact retirement transfers coverage" rule. Collisions are probabilistic.

Variant through the data directory (same root cause): copy A's retired data directory to a new installation and run `importmnemonic sole_device=true`. Reclaim keeps the writer ID and ranges (`wallet_signer_setup.cpp:251-293`) and pays no attention to `keys/handoff.stage`. Retirement is not visible from the data directory, so this case relies entirely on the user's `sole_device` assertion.

**Attack Requirements and Assumptions:**
- Needs a rollback of the installation-record file without matching changes to the data directory placement. The adversary model includes "restore of an older backup or snapshot (rollback)" and user mistakes such as restoring an old backup. The installation directory is private (0700), so an unprivileged co-tenant cannot do this. It is a user or backup-tool action.
- Leaf reuse also needs both installations to sign on one address before each sees the other's confirmed spend. B starts exactly at A's cursor, so the first payment from a shared address on each side is enough.
- The design notes that rollback of the *whole* OS account defeats copy detection (`restore-trust-model.md`). This scenario is narrower: one file in one directory.

## Impact on Users

Two active ordinary signers start at the same next leaf. Any payment from an address that both use, made before the other's spend confirms, discloses that one-time key, and funds remaining at that address can be stolen. For recovery handoffs, the guarantee of verified resumption is lost.

## Technical Details / Code Analysis

`wallet/walletd/src/installation.cpp:64-68`: retirement writes only the record.
```cpp
  record.data.resize(identity_header);
  record.data[1] = Retired;
  record.data.insert(record.data.end(), destination.begin(), destination.end());
  record.data.insert(record.data.end(), transfer_id.begin(), transfer_id.end());
  record.save(seed_for);
```

`wallet/walletd/src/installation_storage.cpp:145-146`: the only unlock-time retirement check.
```cpp
  if (record.data[1] == Retired)
    throw std::runtime_error("HANDOFF_SOURCE_RETIRED: the source has permanently transferred signing authority");
```

`wallet/walletd/src/installation_record.cpp:196-232`: the record has a MAC but no version or monotonic counter, and an older authentic encoding is accepted.

`wallet/walletd/src/handoff_retirement.cpp:61-84`: `retire_handoff` calls `lease.retire(...)`, then `wallet_lock(w)`, and returns the package. Nothing is written into the source's `keys_dir` or `bindings.dat` to mark it retired.

## Reproduction

None (static). Suggested test: regtest functional test. Run handoff A→B. Save a copy of A's installation record file before `retirehandoff`, and copy it back afterwards. `walletunlock` A and `send` from an address B has just spent from (unconfirmed). Check whether A's signed leaf equals B's.

## Recommendations

Make retirement visible from two independent stores and take the stricter value. For example, before or with the record commit, also write a seed-MAC'd `retired` marker (destination and transfer ID) into the source data directory, and into the recovery journal head for recovery sources. Refuse signing if either store says retired. Reclaim should also refuse, or require explicit acknowledgment, when the data directory carries a retirement marker or a staged handoff. Optionally, add a monotonic epoch to the record that is mirrored into the data directory, so a rollback of either side is detected.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
