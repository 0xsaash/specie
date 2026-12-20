# Sole-device reclaim checks foreign claims only in predecessor replicas, not in other writers' replicas in the backup folder

**Severity**: Low
**Impact**: A user who runs `importmnemonic sole_device=true` on a copy of a retired or superseded signing directory gets whole-tree ordinary signing authority, even though the configured backup folder holds a replica in which a different, active installation claims the whole tree. Two installations then sign the same leaves, and any unconfirmed signature from one can be followed by a different signature from the other on the same WOTS+ leaf.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_signer_setup.cpp:250-293` (`build_bind_signer`, reclaim branch: predecessor replica selection and `check_owner`), `wallet/walletd/src/wallet_signer_setup.cpp:325-330` (final reclaim check), `wallet/walletd/src/wallet_vault_store.cpp:73-89` (`replica_prefix`, `writer_replica_for`, `writer_replica`), `wallet/walletd/src/wallet_restore.cpp:291-310` (reclaim flow), `wallet/walletd/src/installation.cpp:291-317` (`finish_wallet_reclaim`)
**Found by agent:** sub-property-auditor, batch = security-properties.md lines 73-76 (children of "Single active ordinary signer per seed"), item A
**Violates security property:** `security-properties.md#single-active-ordinary-signer-per-seed/foreign-or-partial-range-claims-never-become-authority` (also `#single-active-ordinary-signer-per-seed/tier-2-sole-device-reclaim-is-gated`, which requires "the absence of active siblings and foreign or partial claims")
**In scope of audit?** Yes

## Description

The wallet spec allows Tier-2 reclaim only "after verifying that no foreign or partial range claims exist" (`#ws-copy-protection`). Rule `wr:restore` path 3 applies it "when no active sibling installation or foreign range claim exists" (`#ws-wr-restore-path3-tier2`). The restore guide promises that "any recorded foreign or partial grants refuse reclaim with `SOLE_DEVICE_CONFLICT`" (`#rt-three-paths-handoff-disaster-sole`).

The reclaim check reads three sources and nothing else:

1. the local `keys/ranges.dat`;
2. this installation's own replica, which is named after the new ticket ID and is normally absent on a reclaim;
3. replicas in the configured backup folder whose writer IDs appear in (1), in `keys/device_id`, or as the record's range owner (the "predecessors").

A configured backup folder is built to hold one replica per writer (`vault-<scope>-<sha256(writer)>.bin`, `#ff-vault-folder-scope-tag`). The reclaim never lists that folder. If another installation of the same seed, network and account keeps its replica there, its whole-tree claim is never read, and reclaim does not refuse. The bindings in that replica are not merged either, so the reclaiming installation does not learn that writer's bound but unconfirmed leaves.

## Attack Scenario and Steps

This is a user mistake the wallet is specified to catch: the user restores an old directory and asserts it is the only signer.

1. Installation A (machine M1, writer ID `A`) uses a synced cloud folder `F` as its vault location. `F/vault-<scope>-sha(A).bin` holds whole-tree claims for `A`.
2. The user performs a planned handoff A → B to machine M2. A is retired in M1's installation record only. On B the user selects the same folder `F` with `vaultsetlocation`, so B writes `F/vault-<scope>-sha(B).bin` with whole-tree claims for `B`, plus B's bindings. B keeps signing.
3. Later, on machine M3 (or a fresh OS account), the user restores an old copy of A's data directory. A file-level backup is enough: it carries `keys/ranges.dat` naming `A` and folder `F`. Opening it reports `DEVICE_TRANSFER_REQUIRED`. Believing this is the only wallet, the user runs `importmnemonic ... sole_device=true`.
4. `register_wallet_device` (Reclaim mode) returns a reclaiming lease. `build_bind_signer` builds `predecessor_ids = {A}` (from the ranges and `device_id`) and reads only `F/vault-<scope>-sha(A).bin`. `check_owner` sees only `A`'s whole-tree claims and sets `range_owner = A`. `ensure_sole_device_ranges` returns true.
5. The Tier-2 scan, fence and `finish_wallet_reclaim` complete. M3 is now a primary signer as writer `A`, while B is still a primary signer as writer `B`.
6. Both sign. Confirmed spends raise the other's chain floor, but a signature that one side releases and that does not confirm (mempool, expiry, withheld) is invisible to the other. The other later signs the same leaf over a different digest, which discloses the WOTS+ key.

**Attack Requirements and Assumptions:**
- The user wrongly confirms `sole_device=true` while another installation is active. This is the "importing the same seed on a second device" mistake that is in scope.
- The other installation writes its replica to the backup folder that the reclaiming directory has configured (for example a shared cloud folder used on both machines).
- No privileged attacker is needed. A network adversary only has to watch for the two signatures, or delay or withhold one transaction so its leaf is reused.

## Impact on Users

Two active ordinary signers for one seed. The wallet had evidence of the conflict in its own configured backup folder and did not use it. A leaf reused across the two signers lets anyone who sees both signatures forge spends from that address.

## Technical Details / Code Analysis

`wallet/walletd/src/wallet_signer_setup.cpp:250-293`. Only predecessor IDs are turned into replica paths:

```cpp
    if (identity.reclaiming) {
      ...
      if (w.vault_directory && !w.vault_directory->empty()) {
        std::set<std::string> predecessor_ids;
        if (!identity.range_owner.empty())
          predecessor_ids.insert(identity.range_owner);
        for (const auto& r : w.ranges)
          predecessor_ids.insert(r.device_id);
        std::vector<uint8_t> old_id;
        if (!idp.empty() && read_file_status(idp, old_id) == ReadStatus::Ok && !old_id.empty())
          predecessor_ids.emplace(old_id.begin(), old_id.end());
        predecessor_ids.erase(identity.id);
        for (const auto& pred_id : predecessor_ids) {
          const auto pred_path = writer_replica_for(w, dir, pred_id);
          if (pred_path != w.vault_path)
            if (auto pred = read_own_vault(w, pred_path))
              predecessor_vaults.push_back(std::move(*pred));
        }
      }
      auto check_owner = [&](const std::vector<RangeRecord>& records) {
        for (const auto& r : records) {
          if (identity.range_owner.empty())
            identity.range_owner = r.device_id;
          if (!whole_tree_claim(r, identity.range_owner))
            throw std::runtime_error(
                "SOLE_DEVICE_CONFLICT: recorded foreign or partial signing grants prevent reclaim");
        }
      };
      check_owner(w.ranges);
      if (own)
        check_owner(own->ranges);
      for (const auto& pred : predecessor_vaults)
        check_owner(pred.ranges);
```

`wallet/walletd/src/wallet_vault_store.cpp:73-89`. Replica names are deterministic per writer, under a seed- and network-keyed prefix, so the folder can be listed for this seed:

```cpp
static std::string replica_prefix(const WalletContext& w) {
  std::vector<uint8_t> tag{'S', 'P', 'C', 'V', 'F', 'I', 'L', 'E', uint8_t(w.net)};
  wallet_mac_append(tag, marker_seed_for(w));
  return "vault-" + HexStr(std::span(tag).last(WALLET_MAC_LEN)) + "-";
}
sfs::path writer_replica_for(const WalletContext& w, const sfs::path& directory, const std::string& writer_id) {
  ...
  return directory / (replica_prefix(w) + HexStr(digest) + ".bin");
}
```

No code path lists the directory for files with `replica_prefix(w)` (the only `directory_iterator` uses in walletd are over `keys/`, `pending/` and the cloud-folder detector). `finish_wallet_reclaim` (`installation.cpp:291-317`) then makes the reclaiming ticket primary on this installation only. It cannot affect B, which runs on another installation.

The later safeguards do not close this gap. The Tier-2 stride and chain-observed floors only cover spends that confirm. B's replica, which holds B's unconfirmed bindings, is never merged.

## Reproduction

None (no build environment in this container). Suggested walletd test: create seed S on datadir D1 with vault folder F and record writer A. Hand off to D2 under a separate installation directory fixture, and select F on D2. Copy D1's pre-handoff contents to D3 under a third installation fixture. Run `importmnemonic sole_device=true` on D3. Expected per spec: `SOLE_DEVICE_CONFLICT`. Predicted actual: success, and D3 can `send`.

## Recommendations

During reclaim, list every file in the configured vault folder that matches `replica_prefix(w)`, authenticate each one under the vault key and scope, and run `check_owner` over all of their range claims, not only the predecessors' replicas. Refuse with `SOLE_DEVICE_CONFLICT` on any writer other than the adopted range owner. Merge their bindings so that known foreign reservations are excluded. Consider also refusing when the adopted owner's own replica shows a writer sequence or scan checkpoint newer than the local `ranges.dat`, since that means it is still alive.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
