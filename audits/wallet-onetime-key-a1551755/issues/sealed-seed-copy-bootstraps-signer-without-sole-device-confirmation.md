# A copied seed.enc on a new installation becomes the primary signer without the sole_device confirmation

**Severity**: Low
**Impact**: Someone who copies only `seed.enc` (the sealed seed) into an empty data directory on a second machine gets a primary, whole-tree ordinary signer after a routine `rescan restore=true`. The wallet never asks for the `sole_device=true` confirmation that `importmnemonic` requires for the same situation, so a second active signer for one seed can be created without the user ever asserting that it is the only device.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/installation.cpp:248-268` (`register_wallet_device` bootstrap), `wallet/walletd/src/wallet_unlock.cpp:62-89,156-186` (`wallet_unlock`, provenance-unknown handling), `wallet/walletd/src/wallet_signer_setup.cpp:94-138` (`ensure_sole_device_ranges`), `wallet/walletd/src/wallet_restore.cpp:153-178` (the confirmation this path skips), `wallet/walletd/src/wallet_rpc_session.cpp:180-181` and `wallet/walletd/src/wallet_scan.cpp:120-211` (rescan enables signing)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 71 (Single active ordinary signer per seed)
**Violates security property:** `security-properties.md#single-active-ordinary-signer-per-seed/copy-protection-of-signing-directories` (also `#single-active-ordinary-signer-per-seed/tier-2-sole-device-reclaim-is-gated`, which requires operator confirmation)
**In scope of audit?** Yes

## Description

The wallet spec (`#ws-copy-protection`) says: "opening an unrecognized copy or an unactivated second installation MUST refuse ordinary signing rather than bootstrapping fresh authority. A sole surviving signer with no active sibling installation MAY perform an explicit Tier-2 reclaim (`sole_device`) only after …". The `importmnemonic` path enforces the explicit step. A restore that is not a same-directory resume needs `sole_device=true`, and is otherwise refused with `SECOND_DEVICE_UNCONFIRMED` (`wallet_restore.cpp:153-178`).

The file path does not have this check. Suppose a data directory on a machine whose OS account has never seen the seed holds only `seed.enc`: no `keys/device.ticket`, no `keys/device_id`, no `keys/ranges.dat`. Then:

1. `walletunlock` → `wallet_unlock` → `unlock_seed_wallet(..., DeviceRegistration::Open)`.
2. `register_wallet_device` creates a new `Unclaimed` installation record (`network_record(..., create=true)`). Because there is no ticket, `device_id` or `ranges.dat`, `bootstrap` is true (`installation.cpp:251-253`). The new ticket is written with the bootstrap flag, and the record becomes `Assigned` with this ticket as primary (`installation.cpp:261-268`). `is_primary` is true.
3. `build_bind_signer` finds nothing that counts as `previously_claimed` (`wallet_signer_setup.cpp:223-224`). `ensure_sole_device_ranges` then records whole-tree ownership for this new writer on both branches, stores it and saves a vault (`wallet_signer_setup.cpp:129-137`).
4. Keys are generated fresh and there is no creation sentinel, so `wallet_unlock` sets `provenance_unknown = true` (`wallet_unlock.cpp:174-186`), and `PreparedSpend` refuses with `RESTORE_PROVENANCE_UNKNOWN` (`wallet_spend.cpp:24`).
5. The documented remedy is `rescan restore=true` (`wallet_rpc_session.cpp:180-181`). `apply_wallet_scan` applies the Tier-2 leaf stride, persists `recovered.marker` and `fence.applied`, and clears `provenance_unknown` (`wallet_scan.cpp:120-211`). Ordinary signing is now enabled. This path asks for no `sole_device` flag, makes no operator confirmation and checks for no active sibling.

The result is a Tier-2 reclaim on a second installation. Its only extra requirement over a fresh wallet is a rescan, which the RPC help calls routine ("Use after restoring from a recovery phrase"). This is the user mistake the `SECOND_DEVICE_UNCONFIRMED` gate exists to stop: "importing the same seed on a second device".

## Attack Scenario and Steps

1. Device A is the active primary signer for seed S on mainnet.
2. The user (or anyone holding a copy of A's `seed.enc` and its passphrase) copies `seed.enc` into an empty `--datadir` on machine B, for example from a "back up seed.enc" habit or a partial directory copy.
3. On B: start walletd, `walletunlock <passphrase>`. The unlock succeeds and creates a primary installation record and whole-tree ranges for a new writer.
4. Spending reports `RESTORE_PROVENANCE_UNKNOWN … requires a recovery scan`. The user runs `rescan true`.
5. B now signs ordinary payments for S from `chain floor + 1024` on every touched address, while A is still active.

**Attack Requirements and Assumptions:**
- Requires the sealed seed and passphrase on a second installation (a second OS user or machine). This is a user mistake within the stated adversary model ("a second installation of the same wallet", "importing the same seed on a second device").
- Leaf reuse after this point is bounded by the Tier-2 stride. B starts each address at the chain floor + 1024. A collides only if both sign at one address before either sees the other's confirmed spends, and A would need about 1024 more leaves at that address first. The design paper notes the stride is safe only if the signer itself enforces a matching bound (`#bx` Reach discussion). So the main loss is the explicit confirmation, and practical reuse probability is low. Hence Low.

## Impact on Users

A second ordinary signer is created without the explicit `sole_device` attestation that the spec and the `importmnemonic` path require. This is exactly the multi-device state the single-signer launch protocol forbids. If both devices stay in use, the Tier-2 stride is the only remaining guard against one-time-key reuse.

## Technical Details / Code Analysis

`wallet/walletd/src/installation.cpp:248-268`:
```cpp
  const bool unclaimed = record.data[1] == Unclaimed;
  if (!ticket || !std::equal(here.begin(), here.end(), ticket->begin() + 2)) {
    // A copied or legacy identity can never bootstrap itself as the sole writer.
    const bool bootstrap = unclaimed && !ticket &&
                           fs::symlink_status(keys / "device_id").type() == fs::file_type::not_found &&
                           fs::symlink_status(keys / "ranges.dat").type() == fs::file_type::not_found;
    ...
  }
  if (unclaimed) {
    record.data[1] = (*ticket)[1] ? Assigned : Closed;
```
The bootstrap test looks only at identity files under `keys/`. It does not distinguish "a seed created here" (`created.pending` / `origin.fresh`) from "a sealed seed that arrived from elsewhere". The second case is detected later (`provenance_unknown`), but it only defers signing until a rescan.

`wallet/walletd/src/wallet_restore.cpp:153-178` (the mnemonic path, for comparison):
```cpp
  const bool installed_device =
      ticket || has_state_file(range_store_path(w)) || (!keys.empty() && has_state_file((keys / "device_id").string()));
  const bool resume_device = state.verified && installed_device && !pending_import;
  ...
  const bool need_sole = !resume_device && !sole_device;
  if (need_overwrite || need_sole) {
    ...  "SECOND_DEVICE_UNCONFIRMED: restoring this phrase will make this device claim the whole signing tree ..."
    return false;
  }
```

`wallet/walletd/src/wallet_unlock.cpp:174-186`: provenance becomes unknown when keys are regenerated without a valid creation record. `wallet/walletd/src/wallet_scan.cpp:120-123,204-211`: a restore scan applies the Tier-2 stride and clears `provenance_unknown`. Nothing on this path checks for a `sole_device`-style confirmation.

## Reproduction

None (no compiler in this container). Suggested test: in a functional test, create wallet A on regtest under OS-user directory `I1`. Copy only `datadir/seed.enc` into a fresh datadir, and run a second walletd with `installation_dir` pointed at `I2` (empty). Call `walletunlock`, then `rescan true`, then `send`. Expected per spec: signing refused until an explicit `sole_device` confirmation. Observed per static reading: the send is signed.

## Recommendations

Treat `provenance_unknown` on a freshly bootstrapped installation as a seed-only restore. Require the same explicit `sole_device` confirmation (for example a `rescan restore=true sole_device=true` argument, or refuse and direct the user to `importmnemonic sole_device=true`) before clearing it. Alternatively, do not set the bootstrap flag when the data directory holds a `seed.enc` that this process did not create (no valid `created.pending`). Then a copied sealed seed opens as `Closed` and gets `DEVICE_TRANSFER_REQUIRED`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
