# A retired handoff source whose receiver is lost, or a recovery installation whose journal is lost, can only be evacuated from a different OS account, and nothing says so

**Severity**: Info
**Impact**: In two interrupted-protocol states, every in-place path on the affected host and OS account refuses permanently. The funds can still be recovered, but only by running a disaster-recovery installation under a different OS account or on another host. Neither the operator documentation nor any error message points to that exit, so an operator following the documented flows sees only refusals. This is a gap in a documented exit, not a fund loss.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/installation_storage.cpp:131-150` (`active_network_record`), `wallet/walletd/src/installation_recovery.cpp:39-47,95-145,147-170` (`destination_of`, `prepare_disaster_recovery`, `open_disaster_recovery`), `wallet/walletd/src/installation.cpp:50-69` (`ExclusiveSource::retire`), `wallet/walletd/src/installation_directory.cpp:9-14` (`installation_directory`), `wallet/core/src/recovery_journal.cpp:83-135` (`read`, `reconcile`, `verify`), `wallet/core/src/recovery_sign.cpp:77-85` (`recovery_use`), `wallet/docs/operator-guide.md:62-67`, `wallet/docs/restore-trust-model.md:276-280,410-414`
**Found by agent:** sub-property-auditor, batch = security-properties.md lines 143–146 (labels A and B: "Freezes and quarantines have an exit", "Interrupted handoff or recovery leaves a recovery path")
**Violates security property:** `security-properties.md#no-operation-strands-funds-the-user-controls/interrupted-handoff-or-recovery-leaves-a-recovery-path` (also `#.../freezes-and-quarantines-have-an-exit`, which requires a *defined* release path for every hold)
**In scope of audit?** Yes. This is a hint-quality verification gap: the exit exists in code, but it is undefined in the operator documentation and in the wallet's errors.

## Description
The installation record is stored per seed under the OS account's home directory (`installation_directory()` returns `$HOME/.specie-wallet-installation`). Its state machine has terminal states, and the code refuses every transition out of them on that OS account:

1. **Retired source, receiver lost.** After `retirehandoff`, the source's record is `Retired` and pinned to one destination ID and transfer ID (`ExclusiveSource::retire`). Suppose the prepared receiver is then destroyed before `activatehandoff`. The paper calls this case out (`#bx-handoff-liveness-limits`, `specie-banded-xmss.tex` §4.1): "If B is destroyed after step 2, A stays retired... the operator treats this as a first total loss and evacuates through Band 3 on a fresh installation." On the source's own OS account, every path refuses:
   - ordinary unlock and Tier-2 sole-device reclaim go through `active_network_record`, which throws `HANDOFF_SOURCE_RETIRED` (`installation_storage.cpp:145-146`);
   - `retirehandoff` only redelivers the package to the same lost destination (`retired_handoff_source` requires the pinned `destination + transfer_id`);
   - `importmnemonic recovery_destination=...` calls `prepare_disaster_recovery`. That function latches `RecoveryOnly` only from `Unclaimed`; otherwise `destination_of` throws `RECOVERY_INSTALLATION_REQUIRED: this installation is not in disaster recovery` (`installation_recovery.cpp:40-41,119-124`).
   The only working exit is a recovery installation under another OS account or host, whose `installation_directory()` has no record for this seed.

2. **Recovery installation whose journal is lost or unusable.** The journal head lives in the installation directory and the journal (`bindings.dat`) in the wallet directory. If the journal no longer matches the head, `RecoveryJournal::reconcile` throws `RECOVERY_JOURNAL_UNVERIFIED` when the signer is built. If the head is missing, `recovery_use()` returns `Unverified`, which `sign_recovery_leaf` and `RecoveryOperator::confirmed` refuse, `REPEAT` included. A new wallet directory for the same account on the same OS account is refused with `RECOVERY_INSTALLATION_MISMATCH: prepare a separate wallet directory for each account` (`installation_recovery.cpp:125-129`), because the record already holds that account. Re-using the old directory path re-reads the existing head and fails again. Only a different OS account or host can open a fresh recovery installation, which then classifies the seed's prior Band-3 evidence as `BlindRepeat` and permits `REPEAT`.

In both states the spec's safety choice (trade liveness for safety, refuse fresh draws) is implemented correctly, and the funds remain recoverable through a permitted path. What is missing is any statement of that path:
- `operator-guide.md` has no row for "receiver lost after retirement". Its "disaster sweep was interrupted" row says "If the latest journal was lost, `FIRST` and `RESUME` are refused; ... confirm `REPEAT`", which reads as if `REPEAT` were available on the same installation. It is not.
- `restore-trust-model.md` says "If delivery is interrupted, repeat the same retirement request to retrieve it", which does not help when the receiver itself is gone. It also says a missing journal "permits only exact replay of recorded batches", with no next step.
- The refusals (`HANDOFF_SOURCE_RETIRED`, `RECOVERY_INSTALLATION_REQUIRED`, `RECOVERY_INSTALLATION_MISMATCH`, `RECOVERY_JOURNAL_UNVERIFIED`) do not mention a separate OS account or host.

An operator who believes no exit exists may resort to deleting `~/.specie-wallet-installation/<seed-index>` to "unstick" the host. That erases the retirement and recovery-history evidence the design depends on: it re-opens Tier-2 reclaim on a seed whose receiver may have activated, and it loses blind-repeat status.

## Attack Scenario and Steps
No adversary is needed beyond an ordinary crash or loss. The adversary model includes "a crash or power loss at any point".
1. The operator runs a planned handoff A→B and calls `retirehandoff` on A. A's record becomes `Retired`.
2. B's disk fails before `activatehandoff` (or B's directory is wiped).
3. On A's OS account, `walletunlock` fails with `HANDOFF_SOURCE_RETIRED`, `importmnemonic sole_device=true` fails the same way, and `importmnemonic recovery_destination=<fresh>` fails with `RECOVERY_INSTALLATION_REQUIRED`.
4. The documentation gives no further step. The funds sit at the seed's addresses until the operator works out, unaided, that a different OS account or host is required.

The second case is analogous: a recovery-only installation loses `bindings.dat`, or its head, mid-evacuation.

**Attack Requirements and Assumptions:**
- No attacker. This is an operational state reachable by a crash or disk loss at a specific step.
- The funds are not lost. Recovery from another OS account or host works, subject to the separately filed blockers (`conflict-freezes-block-disaster-evacuation`, `planted-twin-group-over-max-inputs-blocks-sweep-and-evacuation`, `node-reported-mempool-band3-leaves-permanently-consume-disaster-band`).

## Impact on Users
Delayed recovery and operator confusion in an emergency. The main risk is indirect: an operator who finds no documented exit may delete installation records to make progress, which removes the evidence that prevents a second active signer or a mislabelled `RESUME`.

## Technical Details / Code Analysis
`wallet/walletd/src/installation_storage.cpp:143-146`:
```cpp
  if (record.data[1] == RecoveryOnly)
    throw std::runtime_error("RECOVERY_ONLY: ordinary signing is disabled for this seed on this installation");
  if (record.data[1] == Retired)
    throw std::runtime_error("HANDOFF_SOURCE_RETIRED: the source has permanently transferred signing authority");
```
`wallet/walletd/src/installation_recovery.cpp:119-129` (only `Unclaimed` can become `RecoveryOnly`; an existing account entry blocks a second recovery directory):
```cpp
  if (record.data[1] == Unclaimed && fresh && !ticket) {
    record.data[1] = RecoveryOnly;
    record.data.insert(record.data.end(), destination.begin(), destination.end());
  }
  if (destination_of(record) != destination)
    throw std::runtime_error("RECOVERY_DESTINATION_MISMATCH: this seed already has a fixed recovery destination");
  if (!record.accounts.contains(scope)) {
    if (!fresh || ticket || std::any_of(record.accounts.begin(), record.accounts.end(), [&](const auto& entry) {
          return entry.first == account || entry.second == scope.second;
        }))
      throw std::runtime_error("RECOVERY_INSTALLATION_MISMATCH: prepare a separate wallet directory for each account");
```
`wallet/core/src/recovery_sign.cpp:77-80` (a missing head makes the installation `Unverified`, which no confirmation can override):
```cpp
RecoveryUse BindOnceSigner::recovery_use() const {
  std::lock_guard lock(mu_);
  if (!recovery_destination_ || !recovery_journal_ || storage_failed_ || freezes_pending_)
    return RecoveryUse::Unverified;
```
`wallet/walletd/src/installation_directory.cpp:9-14` scopes all of this to the effective user's home directory, so a different OS account starts from `Unclaimed`.

The same pinning means a recovery installation whose fixed destination wallet is lost mid-evacuation cannot re-pin on that OS account (`RECOVERY_DESTINATION_MISMATCH`). Its exit is also a different OS account, likewise undocumented.

## Reproduction
None (no build environment). Suggested regtest test:
1. Run `prepare_handoff` on B, then `stagehandoff` and `retirehandoff` on A. Delete B's data directory.
2. On A's OS account, assert that `walletunlock`, `importmnemonic sole_device=true` and `importmnemonic recovery_destination=<fresh>` all fail.
3. Under a second OS account (a different `HOME`), run `importmnemonic recovery_destination=<fresh>`, `previewrecoverysweep` and `signrecoverysweep` with `FIRST`, and assert that the evacuation succeeds.
4. Repeat for a recovery installation after deleting its `bindings.dat` or `recovery-<id>.head`: assert `REPEAT` is refused in place and accepted from a second OS account.

## Recommendations
- Document the exits in `operator-guide.md` and `restore-trust-model.md`: "receiver lost after retirement" and "recovery journal or destination lost". Both are a disaster-recovery installation under a separate OS account or host (with `REPEAT` where prior Band-3 evidence exists).
- Include that next step in the `HANDOFF_SOURCE_RETIRED`, `RECOVERY_INSTALLATION_REQUIRED`, `RECOVERY_INSTALLATION_MISMATCH` and `RECOVERY_JOURNAL_UNVERIFIED` messages.
- Warn explicitly against deleting installation records as a workaround.
- Optionally, allow a `Retired` record on the same OS account to transition to a fresh `RecoveryOnly` identity under explicit operator confirmation. It would keep the retirement evidence and treat the case as a first loss, as the paper specifies.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
