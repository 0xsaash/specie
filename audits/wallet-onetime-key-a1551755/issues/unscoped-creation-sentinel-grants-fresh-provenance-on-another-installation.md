# The unscoped creation sentinel grants fresh provenance to a copied creation-state data directory on another installation

**Severity**: Low
**Impact**: A data-directory backup or snapshot taken while a new wallet was being created (`seed.enc` plus the `created.pending` sentinel) can be restored onto a second machine. There it opens as a brand-new primary signer with fresh provenance and no recovery scan, while the original installation keeps signing. Both can then pick the same leaf for different digests.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_recovery_markers.cpp:178-228` (`write_marker_under_seed`, `declare_wallet_creation`), `:258-287` (`datadir_in_creation_state`), `:289-305` (`persist_origin_fresh`); `wallet/walletd/src/wallet_unlock.cpp:102, 129, 152-185` (`unlock_seed_wallet` sentinel handling); `wallet/walletd/src/wallet_state_files.cpp:31-39` (`marker_frame_read`); `wallet/walletd/src/installation.cpp:248-268` (`register_wallet_device` bootstrap); `wallet/walletd/src/wallet_rpc_setup.cpp:144-161` (`createwallet`)
**Found by agent:** sub-property-auditor, batch = security-properties.md lines 202-208 (D: Legacy and unscoped records cannot establish authority)
**Violates security property:** `security-properties.md#upgrade-and-format-migration-preserve-signing-state/legacy-and-unscoped-records-cannot-establish-authority` (consequence lands on `#single-active-ordinary-signer-per-seed/copy-protection-of-signing-directories`)
**In scope of audit?** Yes. The adversary model includes supplying "a stale or altered backup or snapshot", and the property lists restore of an older backup or snapshot and second devices.

## Description

The wallet documents that "older unscoped markers cannot establish provenance or authorize a recovery checkpoint" (`wallet/docs/file-formats.md:109-111`). The other provenance markers (`recovered.marker`, `origin.fresh`, `fence.applied`, `vault.synced`, `vault.fresh`) use version-2 frames that also bind the network byte. The creation sentinel `keys/origin.fresh.pending` (magic `SPCCRTD1`) does not. It is written and read with the bare `marker_frame_write` / `marker_frame_read` frame: magic, payload `'1'`, and a MAC under the seed's account keys. Nothing in it binds the installation, the data-directory placement, the host or the network.

That sentinel is the only record that grants fresh provenance at first keygen. `unlock_seed_wallet` treats an authentic sentinel as "created here" when `datadir_in_creation_state` held before the unlock. It then writes `origin.fresh`, deletes the sentinel, and never sets `provenance_unknown`. So no recovery scan is required before ordinary signing.

`datadir_in_creation_state` only checks that a list of history files is absent. A copy of the data directory taken between `declare_wallet_creation` and the first files written by the first unlock passes this check:

- `createwallet` writes the sentinel, seals `seed.enc`, then calls `wallet_unlock` (`wallet_rpc_setup.cpp:148-161`).
- The first unlock folds the first XMSS tree (about 5 s by the daemon's own log line) before it writes the listed files.
- If that first unlock fails, the RPC throws. `seed.enc` and the sentinel then stay together indefinitely until a later `walletunlock` succeeds.

When such a copy is opened on a different installation (another host or OS account, where the installation record is absent), the following happens:

1. `register_wallet_device` sees an Unclaimed record (created on demand by `active_network_record`), no `device.ticket`, no `device_id` and no `ranges.dat`. It sets `bootstrap = true` and records the new ticket as the `Assigned` primary (`installation.cpp:248-268`).
2. `unlock_seed_wallet` finds `fresh_keygen`, a sentinel that verifies under the seed, and a creation-state directory, so `created_here = true` (`wallet_unlock.cpp:155-170`).
3. `persist_origin_fresh` writes `origin.fresh`. `resolve_no_restore_marker` accepts it, so provenance is fresh, Tier 0, with no restore history gap.

The existing issue `sealed-seed-copy-bootstraps-signer-without-sole-device-confirmation` covers a copied `seed.enc` without the sentinel. There `provenance_unknown` still forces a rescan, and that issue proposes using "a valid `created.pending`" as proof that this process created the seed. This finding shows that the sentinel cannot carry that proof: it travels with the copy and is accepted on any installation. With the sentinel present, even the rescan gate is skipped.

## Attack Scenario and Steps

1. The user runs `createwallet` on machine A. A filesystem snapshot or backup (Time Machine, VM snapshot, `rsync` job) of the data directory is taken during the creation window. The window is wider if the first unlock fails and is retried later.
2. A unlocks and signs normally. Its leaves advance, for example to leaf 12, and some recent payments are unconfirmed, withheld or still in the mempool.
3. The snapshot is restored on machine B, for example during a migration, as a "spare" install, or because the user mistakes it for the current state. The user enters the passphrase there.
4. B bootstraps as primary with fresh provenance and whole-tree ranges. Its next leaf is `max(0, highest leaf of A's confirmed spends + 1)`. That leaf is not past A's unconfirmed or withheld bindings.
5. B signs a payment at leaf ℓ, which A already bound to a different digest that is not yet confirmed. Two signatures by one WOTS+ leaf over different messages are now public.

**Attack Requirements and Assumptions:**
- A data-directory copy captured in the creation window (seconds, or longer after a failed first unlock), restored to a different installation. No attacker access to keys is needed. The adversary model includes supplying a stale snapshot, and the property names restoring old backups and second devices as user mistakes the wallet must prevent.
- Both installations sign during an overlapping period. The chain-observed floor bounds the reuse to A's not-yet-confirmed bindings.

## Impact on Users

Leaf reuse on the overlapping, unconfirmed leaves discloses WOTS+ chain values, so coins under that owner can be stolen. The second installation never gets a `DEVICE_TRANSFER_REQUIRED`, provenance-unknown or sole-device prompt. Nothing alerts the user, unless the two vaults happen to be merged later.

## Technical Details / Code Analysis

The sentinel uses the unscoped frame. `wallet/walletd/src/wallet_recovery_markers.cpp:184-200`:
```cpp
    const std::filesystem::path scratch = std::filesystem::temp_directory_path(ec) / ...;
    ...
    auto tmp = specie::wallet::KeyManager::open(scratch.string(), seed, w.account);
    MarkerSeedFor seed_for = [&tmp](const specie::wallet::Path& q) { return tmp.derive_path_seed(q.change, q.index); };
    marker_frame_write(p, magic, std::vector<uint8_t>{'1'}, seed_for);
```
`marker_frame_read` (`wallet_state_files.cpp:31-39`) checks only the MAC and the 8-byte magic. Unlike `read_network_marker`, it checks no network byte. Neither function binds the installation or the placement.

The sentinel alone decides whether provenance is fresh. `wallet/walletd/src/wallet_unlock.cpp:155-170`:
```cpp
    bool created_here = false, planted_sentinel = false, replayed_sentinel = false;
    if (fresh_keygen) {
      std::vector<uint8_t> raw;
      if (specie::wallet::read_file(created_pending_path(w), raw) && !raw.empty()) {
        if (!marker_frame_read(raw, CRTD_MAGIC, marker_seed_for(w)))
          planted_sentinel = true;
        else if (!creation_state_before_unlock)
          replayed_sentinel = true;
        else
          created_here = true;
      }
    }
    if (created_here) {
      persist_origin_fresh(w, true, creation_state_before_unlock);
```
`creation_state_before_unlock` comes from `datadir_in_creation_state` (`wallet_recovery_markers.cpp:258-287`). That function checks the absence of files in this directory only. It does not check the installation record or whether this installation wrote the sentinel.

Bootstrap of a copied directory on a fresh installation (`installation.cpp:248-262`):
```cpp
  if (!ticket || !std::equal(here.begin(), here.end(), ticket->begin() + 2)) {
    // A copied or legacy identity can never bootstrap itself as the sole writer.
    const bool bootstrap = unclaimed && !ticket &&
                           fs::symlink_status(keys / "device_id").type() == fs::file_type::not_found &&
                           fs::symlink_status(keys / "ranges.dat").type() == fs::file_type::not_found;
```
A creation-window copy has none of these files, so it bootstraps.

## Reproduction

None yet (no build toolchain in this environment). Suggested test on the real code path:
1. In `walletd_seed_boot_test` or a new harness, run `createwallet` against datadir D1 with installation directory I1. Copy D1 to D2 after `declare_wallet_creation` and `at_rest_write`, but before `wallet_unlock`. One way: fault-inject an exception at the top of `unlock_seed_wallet` on the first call so that D1 is left in the creation state, then copy.
2. Start a second daemon with `HOME` pointing at a fresh I2 and datadir D2. `walletunlock`.
3. Assert today's behavior: `getinfo` reports no provenance-unknown or restore gate, the installation is primary, and `send` signs at leaf 0 (or at the chain floor), while D1 under I1 also signs. The desired behavior is `provenance_unknown`, or `DEVICE_TRANSFER_REQUIRED` / `Closed` on I2.

## Recommendations

Bind the creation sentinel to the installation that created it. For example, write the installation's record salt and the data-directory `placement()` into the `SPCCRTD` payload (and the network byte, as for the other markers), and accept it as "created here" only if both match the current installation record and directory. Alternatively, record "creation in progress for placement P" in the installation directory itself and require it at first keygen. In either case, a sentinel that verifies but does not match should be treated as `replayed_sentinel`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
