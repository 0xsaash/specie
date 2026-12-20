# Sole-device reclaim retires the old installation only by re-salting the installation record, so an older copy of that one file re-activates the "lost" signer

**Severity**: Low
**Impact**: After a Tier-2 reclaim, putting back an older authentic copy of `~/.specie-wallet-installation/<record>` makes the pre-reclaim data directory the primary signer again, if it still exists at its original path. That directory then signs from its own stale cursors and the chain floor. Any leaf the reclaiming installation signed but that has not confirmed (pending in the mempool, expired, or withheld) can be signed again for a different digest, which discloses the key.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/installation.cpp:291-317` (`finish_wallet_reclaim`), `wallet/walletd/src/installation.cpp:211-289` (`register_wallet_device`), `wallet/walletd/src/installation_storage.cpp:68-120` (`network_record`, `placement`), `wallet/walletd/src/wallet_signer_setup.cpp:161-373` (`build_bind_signer`), `wallet/walletd/src/wallet_vault_store.cpp:79-89` (`writer_replica_for`, per-installation replica name)
**Found by agent:** sub-property-auditor, batch = security-properties.md "Restore, rollback and recovery from lost state" / label A ("Rollback resistance of local signing state")
**Violates security property:** `security-properties.md#restore-rollback-and-recovery-from-lost-state/rollback-resistance-of-local-signing-state` (the installation record is named in that sub-property; also `#single-active-ordinary-signer-per-seed`)
**In scope of audit?** Yes. Restoring an older backup or snapshot is in scope, as is a second installation of the same wallet.

## Description
This has the same root cause as the already-filed `handoff-retirement-recorded-only-in-installation-record`: an authority change is stored only in a seed-MAC'd record that has no rollback protection. Here the authority change is a reclaim, not a handoff. The fix proposed in the handoff issue (also writing a "retired" marker into the source data directory) cannot work here, because the retired installation is by definition the one the user could not reach.

`finish_wallet_reclaim` retires every old device ticket by changing the installation salt that `placement()` hashes. The code comment says so: "Change the salt to retire every old ticket, including pre-scan backups at this very path." It then writes the new salt, the reclaimer's ticket ID as primary, state `Reclaimed` and the preserved range owner into the record. No other store records that a reclaim happened:
- the old data directory is unreachable and is not modified;
- the reclaimer's data directory holds only its own new ticket;
- the vault writer ID is deliberately preserved (`range_owner`), so vault contents cannot tell the two installations apart;
- the record has no counter or epoch.

An older authentic copy of the record (state `Assigned`, old salt, old primary ID) passes `read_installation_record` and `network_record`. With that copy in place:
- The old data directory P1, if it still exists at its original path with its original inode, computes `placement(P1, old salt)`. This equals the placement in its ticket, and its ticket ID equals the old primary, so `register_wallet_device` returns `is_primary = true`. `build_bind_signer` accepts it and P1 signs.
- The reclaiming directory P2 no longer matches. At its next unlock its ticket is overwritten with a non-bootstrap ticket and it gets `DEVICE_TRANSFER_REQUIRED`. If P2's daemon is still running, it holds a shared `SigningLease`, and signing never re-reads the record (`require_account` is only called on handoff paths). In that case both P1 and P2 sign at the same time.

P1's next leaf is `max(P1 tree cursor, P1 high-water, P1 bindings, chain-observed floor)`. The chain floor covers only P2's confirmed spends. P1 reads only its own vault replica, because replica files are named by installation ID (`writer_replica_for`), so P2's newer bindings never enter P1's union. Suppose P2 has a pending or expired signature at leaf `L` on an address, and its highest confirmed leaf there is `L-1`. P1 then signs `L` for a different digest. P1 can spend a different coin at the same address, so the input-level mempool guard (which applies only to pre-restore coins) does not catch it.

## Attack Scenario and Steps
1. The wallet runs in data directory P1 (for example on an external drive). The drive goes missing. The user creates P2, restores with `importmnemonic sole_device=true`, the recovery scan and stride run, and `finish_wallet_reclaim` re-salts the record.
2. P2 makes payments. At some point an address has a P2 signature at leaf `L` that is not yet confirmed (in the mempool, or expired after a fee spike).
3. The user restores their home directory, or just the `.specie-wallet-installation` directory, from a backup taken before step 1, for example after an OS reinstall. The drive with P1 turns up and is mounted at the same path.
4. The user opens P1. Its ticket matches the restored record, so it is primary. It scans to the tip and spends a coin at that address. Its next leaf is `L`, because the chain floor is `L` and its own cursor is lower.
5. Two signatures now exist under leaf `L` for different digests. Anyone who sees both can forge spends of that address.

**Attack Requirements and Assumptions:**
- An older copy of the installation record must be restored while the pre-reclaim data directory is reachable at its original placement (same canonical path, same `st_dev`/`st_ino`). That is unusual but plausible with removable or network storage and home-directory backups. No attacker action is needed beyond the user's own restore. An attacker with write access to the wallet user's home directory is out of scope.
- P2 must have an unconfirmed signature above its last confirmed leaf on the address that P1 then signs for.

## Impact on Users
Key disclosure for addresses where the reclaiming installation had unconfirmed signatures, followed by theft of those addresses' coins. The user receives no warning: P1 opens normally as the primary signer.

## Technical Details / Code Analysis
```cpp
// wallet/walletd/src/installation.cpp:302-312 (finish_wallet_reclaim)
  // Change the salt to retire every old ticket, including pre-scan backups at
  // this very path. A crash before publishing the registry leaves the old primary in charge.
  record.data.resize(2 + 2 * id_size);
  randombytes_buf(record.data.data() + 2, id_size);
  std::copy(ticket->end() - id_size, ticket->end(), record.data.begin() + 2 + id_size);
  const auto successor = placement(keys.parent_path(), record.data);
  std::copy(successor.begin(), successor.end(), ticket->begin() + 2);
  write_record(keys / "device.ticket", ticket_magic, *ticket, seed_for);
  record.data[1] = Reclaimed;
  record.data.insert(record.data.end(), identity.range_owner.begin(), identity.range_owner.end());
  record.save(seed_for);
```
```cpp
// wallet/walletd/src/installation_storage.cpp:111-119 (placement hashes the record salt)
  const auto location = path.string() + '\0' + std::to_string(st.st_dev) + '/' + std::to_string(st.st_ino);
  Bytes bytes(network.begin() + 2, network.begin() + 2 + id_size);
  bytes.insert(bytes.end(), location.begin(), location.end());
  return sha256(bytes);
```
```cpp
// wallet/walletd/src/installation.cpp:267-268 (primary decision uses only the record and the ticket)
  const bool is_primary = (record.data[1] == Assigned || record.data[1] == Reclaimed || record.data[1] == Activated) &&
                          std::equal(id, ticket->end(), primary);
```
`InstallationRecord::save` writes the record with `atomic_write`, with no sequence number. `read_installation_record` checks only the MAC and the format, so any older authentic record is accepted. `build_bind_signer` checks nothing else in the data directory that would show a reclaim happened elsewhere.

## Reproduction
None (no build environment). Suggested test: create a wallet in P1 and copy the installation record file aside. Reclaim into P2 with `sole_device=true`, sign one transaction from P2 and do not mine it. Copy the saved record back. Unlock P1 and send from the same address. Expect P1 to sign the leaf that P2's unmined transaction used.

## Recommendations
- Give the installation record a monotonic epoch, and mirror the epoch into every data directory the record authorizes (for example a seed-MAC'd `keys/epoch` written by reclaim, handoff and activation before they return). Refuse to sign when a data directory's mirrored epoch is newer than the record. Also refuse, or force a Tier-2 fence, when the record's epoch is older than any epoch recorded in an available vault replica.
- Record the reclaim in the vault writer checkpoint (for example a reclaim generation that P1 cannot have). With a shared backup folder, also have the primary read all replicas for its writer ID, not only the one named after its installation ID, so a newer replica from the reclaimer is merged.
- Document in the operator guide that restoring the installation directory from an old backup can re-activate an installation that was reclaimed or handed off.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
