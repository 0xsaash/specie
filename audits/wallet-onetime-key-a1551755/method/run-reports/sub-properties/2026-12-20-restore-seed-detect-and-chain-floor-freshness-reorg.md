# Sub-property Audit Run: restore seed detection, chain floors, freshness, reorg/expiry classification

**Batch**: `security-properties.md` line 107 (child of "Restore, rollback and recovery from lost state") and lines 109–111 (children of "Chain-data and node trust cannot cause leaf reuse").

**Items audited** (aviation-style readback):
- A (Restore and import detect same-seed and wrong-seed state): **the argument closes.**
  - Every import entrypoint either classifies existing state by seed-keyed MAC, sealed-seed comparison and vault AEAD scope, or requires an empty directory.
  - The only wipe needs "unmatched", plus a missing or mismatched `seed.fp`, plus `overwrite=true`.
  - Every loader fails closed on foreign or unauthenticated state.
  - Residual hazards are already filed (`sealed-seed-copy-bootstraps-signer-without-sole-device-confirmation`, Tier-2 issues) or noted below. No new issue.
- B (Chain-observed leaf floors): **the argument closes at the stated mechanism.** Its two known gaps are already filed:
  - floors come from depth-0, signature-unverified data (`node-fabricated-spend-permanently-raises-leaf-floor`);
  - a newly allocated address is watched without a history rescan (`receive-rotation-gap-hides-address-from-restore-and-reallocation-skips-history-rescan`).
  - The suspected restart loss of the unindexed-spend block does **not** happen. The sign gate forces the tracker to rescan to the node tip first (argument below).
- C (Freshness gating of new bindings): **the argument closes for "tip unavailable" and for gate coverage of every new-binding path.**
  - "Stale" is decided only from data the node supplies, apart from the persisted scan checkpoint. The trust model documents this (`restore-trust-model.md`, "Freshness tip" row).
  - Replay takes no freshness check. No new issue.
- D (Reorg, eviction and expiry classification): **the argument closes at the leaf level.**
  - No classification path removes or rebinds a binding.
  - Inputs are released only when every covering binding's signed expiry is ≤ synced tip − 128, the coin is still live and the owner is not conflicted. This is applied the same way in walletd, the signer reservation check and the recovery signer.
  - Static-invalid early release is not implemented. That is a conservative choice the spec allows (it is a MAY).
  - The settle clock is the node's chain (documented). Early release from a lying node gives a double-spend attempt under a fresh leaf, not leaf reuse. No new issue.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified** (argued in this run; candidates for their own labels):
- Inside A: `A1 Same-seed state is recognised by account-scoped seed-keyed MAC (bindings Match + any MAC-verified record) or by the sealed seed` — holds (`local_restore_state`, `wallet_restore.cpp:35-90, 122-146`).
- Inside A: `A2 Wrong-seed state is never adopted: binding, tree, keychain and high-water loaders fail closed on MAC or fingerprint mismatch, and vault blobs need the seed's vault key plus scope (seed fingerprint, network, account)` — holds.
- Inside A: `A3 Local signing state is deleted only when unmatched, the unauthenticated seed.fp does not match, and overwrite=true; a same-seed default-location vault survives the wipe` — holds (`wallet_restore.cpp:157-159, 200-231`).
- Inside A: `A4 Every import entrypoint performs the check` — holds:
  - `importmnemonic` (RPC and CLI) uses the matrix;
  - disaster restore requires an empty directory;
  - handoff prepare requires an empty receiver or a matching 'H' seed;
  - `vaultimport` checks scope;
  - `createwallet` requires an absent `seed.enc` and generates a new seed;
  - boot sealing refuses a datadir with history.
  - The copied-`seed.enc` bootstrap is already filed.
- Inside A: `A5 Restore into a second datadir on the same OS account while another datadir is the recorded (non-retired) primary` — guarded only by `sole_device=true`, the Tier-2 stride and the `SigningLease` exclusion of a concurrently unlocked daemon. The other datadir's bindings are not consulted. This is spec-permitted Tier-2 behaviour (see Ambiguities). Not filed.
- Inside B: `B1 Range restriction` — holds (`observed_leaf_floor_in`).
- Inside B: `B2 Unindexed spend blocks new bindings, including after restart or rewind` — holds through the composition of `require_wallet_tip_floor` and `WALLET_SYNCING`.
- Inside B: `B3 Floors persisted before signing, never lowered` — holds.
- Inside B: `B4 Floor source is a confirmed, verified spend` — gap (already filed).
- Inside C: `C1 Tip unavailable refuses` — holds.
- Inside C: `C2 Stale tip refuses` — holds only against an honest-but-lagging node (documented node trust).
- Inside C: `C3 Gate coverage of every new-binding path` — holds.
- Inside C: `C4 Replay is ungated by freshness` — holds.
- Inside D: `D1 Release condition and settle window are uniform across release paths` — holds.
- Inside D: `D2 Classification never unbinds` — holds.
- Inside D: `D3 Node error strings and mempool absence never release` — holds.
- Inside D: `D4 Static-invalid early release` — not implemented. This is conservative.

**Context loaded**:
- Docs: `docs/AUDIT-PROCESS.md`, `AUDIT-GUIDE.md`, `AVOIDING-FALSE-POSITIVES.md` (first half), `SECURITY-ISSUE-TEMPLATE.md`, `context/specie/TARGET.md`.
- `security-properties.md`: the property paragraph and lines 95–125.
- `failure-modes.md`:
  - lines 11, 61, 71, 87, 138–162 (floors and high-water);
  - lines 177, 224–260 (restore, import, scope, same-seed classification: 228, 250, 252);
  - lines 266–277 (chain data, node-controlled tip and status, timestamps);
  - lines 3–12 (expiry rebuild).
- `spec-statements.md`: `#ws-anti-rollback-floor`, the next-leaf rule (line 139), the binding operation (151), the signer interface (171), the vault scope (189), `#ws-wr-bind`, `#ws-wr-bind-a/b/c`, the orphan replay and practically-dead rules (337), `wr:restore` (381), scenario 15, `#ff-seed-fp`, the file formats (1021–1085), the restore trust model (1157).
- Wallet spec source: `specie-wallet-spec.tex` lines 420–441 (floor, band reconciliation), 492–493, 531–600 (backup, freshness, copy protection); `W` is defined at line 130 but never used normatively.
- Code:
  - walletd: `wallet_signer_setup.cpp` (full), `wallet_spend.cpp` (full), `wallet_scan.cpp` (full), `wallet_coins.cpp` (lines 90–284) and `.hpp`, `wallet_payments.cpp` (`classify_payment`, `observe_payment`, `outbound_payment_statuses`), `wallet_replay.cpp` (lines 180–328), `wallet_restore.cpp` (full), `wallet_rpc_setup.cpp` (`createwallet`, `prepare_receiver`, `importmnemonic`), `wallet_disaster_restore.cpp` (full), `wallet_unlock.cpp` (lines 120–175), `wallet_rpc_payment.cpp` (`buildtx`, `send`), `wallet_rpc_sweeps.cpp` and `wallet_rpc_bridge.cpp` (tip sources), `wallet_rpc_recovery_preview.cpp` (quote preconditions), `wallet_rpc_recovery_review.cpp` (sign flow), `wallet_rpc_context.cpp` (sync tick), `handoff_replay.cpp` (status use), `installation.cpp` (`reserve_wallet_network`, `register_wallet_device`, `finish_wallet_reclaim`), `wallet_state_files.cpp` (`seed_fp_matches`), `main.cpp` (lines 300–420).
  - core: `binding_sign.cpp` (full), `binding.cpp` (`next_leaf_for`, `has_input_reservation`), `binding_store.cpp` (`store_fingerprint`, `binding_store_seed_matches`, `load`), `coin_tracker.cpp` (full), `leaf_cursor.cpp` (floor and `effective_ranges`), `wallet_mac.cpp`, `vault.cpp` (`seed_fingerprint`, scope tag), `recovery_sign.cpp` (`sign_recovery_leaf` input checks).
- `wallet/docs/restore-trust-model.md` lines 80–125.
- Earlier runs consulted as research only: `2026-12-20-1445.md` (parent-level argument), `restore-rollback-quarantine-discovery-children.md`, `single-signer-range-copy-record-children.md`, `single-signer-tail-and-handoff-receiver.md`. Their conclusions were re-derived, not adopted.

## Argument summary

### A — Restore and import detect same-seed and wrong-seed state

**Claim (strongest reading).** Adversary: user mistake (wrong phrase, wrong account, a second datadir), a stale or foreign backup, or a local attacker who can plant files only where the threat model allows. For every entrypoint that installs a seed into a datadir or merges state into one:
- (i) existing signing state written by the *same* seed (and account) is recognised, and is either kept and enforced or causes a refusal;
- (ii) state written by a *different* seed is never adopted as this seed's bindings, floors or cursors;
- (iii) no path ends with a signer whose cursor starts fresh while same-seed bindings exist that it does not see.

**What the fingerprints and MACs are anchored to.**
- `wallet_mac_key` is SHA-256(`SPCHWMAC` ‖ address-seed(account, 0, 0, 0)) (`wallet_mac.cpp:27-49`). The key therefore depends on the BIP39 seed and the account.
- walletd always derives the BIP39 seed with an empty BIP39 passphrase (`bip39_to_seed(mnemonic)` at every call site). The "different passphrase" case is a different seed.
- The `bindings.dat` fingerprint is SHA-256(`SPCBINDFP` ‖ seed(account, 0, 0, 0)) (`binding_store.cpp:21-28`).
- `seed.fp` and the vault scope fingerprint are SHA-256(`SPCSEEDFP` ‖ 64-byte BIP39 seed). These are account-independent (`vault.cpp:225-230`).
- The vault AEAD key is derived from `bip39[32:64]` (`derive_vault_key`). The scope tag binds fingerprint, network and account (`vault.cpp:293-303`).
- So every recognition check is anchored to the phrase-derived seed, which is the authoritative source. None compares two attacker-supplied values.

**Steps.**
1. **Classification** (`local_restore_state`, `wallet_restore.cpp:35-90`).
   - `binding_store_seed_matches` returns:
     - Match only for MAC-valid with a matching fingerprint;
     - Foreign for MAC-invalid with a non-matching fingerprint;
     - Unreadable for every other combination, including a non-regular file (`binding_store.cpp:53-70`).
   - Unreadable throws `BINDINGS_UNREADABLE` (`:46-47`, `:147-148`).
   - Every other seed-keyed record is MAC-checked under the same account-scoped key: ranges, high-water, used, invoices, the markers, history, the keychain and `tree*` files. Any record that verifies sets `verified`; a present record that fails sets `failed`.
2. **Conflict refusal** (`:142-146`).
   - Verified records with a different sealed seed are refused. So is any failed record alongside verified records or a matching sealed seed. Both give `RESTORE_STATE_CONFLICT`.
   - The sealed seed is compared by decrypting `seed.enc` under the supplied passphrase (`:125-141`). 'R' and 'H' blobs are refused.
3. **Resume versus reclaim** (`:149-160`).
   - Same-seed verified state in an installed, non-pending directory resumes with no wipe (`resume_device`).
   - Anything else needs `sole_device=true`. That maps to `DeviceRegistration::Reclaim` (`:291`), and from there to `provenance_unknown`, `scan_wallet(w, true)`, the Tier-2 stride, and then `finish_wallet_reclaim` (`:296-310`).
4. **Wipe gate** (`:157-159`, `:200-280`).
   - `replace_local_state = unmatched && (sealed_match == false || !seed_fp_matches)`. It also needs `overwrite=true` whenever a prior wallet exists.
   - The default-location `vault.bin` is kept. If it opens under this seed's vault key and scope, the subsequent `build_bind_signer` → `read_own_vault` → `load_own_vault` adopts its bindings (`:218-231`, `wallet_signer_setup.cpp:247, 318-319`). A same-seed vault therefore survives even an armed overwrite.
5. **Fail-closed loaders** (second line of defence for wrong-seed state that was not wiped):
   - `BindOnceSigner::load` throws on Unreadable, MAC failure, fingerprint mismatch or AEAD failure (`binding_store.cpp:423-458`);
   - `highwater_load` throws on MAC failure; `read_tree` and `open_keychain` throw on a foreign seed (code-locations sub-items, re-read for `read_tree`);
   - vault blobs fail AEAD or scope.
   - So unlock with mismatched state locks the wallet instead of starting from empty.
6. **Other entrypoints.**
   - `importmnemonic recovery_destination` → `check_directory` requires a creation-state directory with no keys except the ticket, or a matching 'R' seed (`wallet_disaster_restore.cpp:21-55`). It grants only Band-3 leaves.
   - `prepare_handoff` → `require_empty_handoff_receiver` plus an 'H' seed equality check (`wallet_rpc_setup.cpp:172-196`).
   - `vaultimport` → `import_vault` under the vault key and scope.
   - `createwallet` → refuses when `seed.enc` exists, and generates a new random seed. It cannot collide with existing bindings because the trees differ.
   - Boot-time sealing → `datadir_has_history` refusal (`main.cpp:386-393`).
   - The CLI and the UI call the same RPC.
   - The copied-`seed.enc` bootstrap through `rescan restore=true` is already filed (`sealed-seed-copy-bootstraps-signer-without-sole-device-confirmation`).
7. **Failure-mode cross-check.**
   - Line 228 (scope over attacker-chosen fields): no; the scope is keyed by the vault key.
   - Line 250 (inconsistent fingerprint definitions): there are three definitions (`SPCBINDFP`, `SPCSEEDFP`, `SPCTREEFP`/`SPCKEYFP`). Each check uses its own definition consistently. MAC keys come from one function. Unreadable is never treated as foreign: it throws.
   - Line 252 (fresh cursor beside existing bindings): covered by steps 3–5.
   - Line 256 (interrupted restore): `restore.pending` is written before any change (`:190-199`).

**Residual observations (not filed; see Ambiguities).**
- (a) A restore of the same phrase under a different `--account` reads the existing records as foreign. With `seed.enc` present this is refused (`RESTORE_STATE_CONFLICT`). With `seed.enc` present but unreadable under the supplied passphrase, and `seed.fp` intact, nothing is wiped and unlock fails closed. Only with `seed.enc` and `seed.fp` both absent does `overwrite=true` wipe that account's local state. The restored account's trees are disjoint, so there is no leaf reuse for it. The other account would later need Tier-2.
- (b) Sub-leaf A5 (sibling primary datadir on the same installation): Tier-2 by design.

**Scenarios to confirm statically-derived claims.**
- Fixture with datadir D holding verified same-seed records and no `seed.enc` or `seed.fp`: call `importmnemonic` with `overwrite=true`. Expect resume or reclaim with no wipe, and the bindings preserved.
- Same fixture with `--account=1`: expect `IMPORT_OVERWRITE_NOT_ARMED`. With overwrite, expect the wipe (observation a).
- Plant a foreign-seed `vault.bin`: expect the wipe to write blank ranges and unlock not to adopt the vault.

### B — Chain-observed leaf floors

**Claim.** An adversarial node controls block contents, leaf indices and timing. Then:
- (B1) an observed spend raises the floor of `(change, index)` only to one past the highest observed leaf inside this device's effective ranges;
- (B2) a confirmed spend by a watched owner with a missing or out-of-range leaf index blocks every new binding at that address until a scan establishes the floor;
- (B3) floors are persisted in the MAC'd high-water record before any binding that depends on them, and nothing lowers them.

**Steps.**
1. **Ingestion** (`CoinTracker::process_block`, `coin_tracker.cpp:119-128`). For each input whose node-reported `owner` is watched:
   - a `leaf_index < LEAF_CAPACITY` goes to `observed_leaves_[owner]`;
   - otherwise `unindexed_spends_[height]` gets the owner.
   - `leaf_index` comes from `specie_xmss::deserialize` of the input signature in `RealChainClient::get_block`. A failed deserialize leaves it unset; an index ≥ 2^16 throws in the parse. So "unavailable or invalid" maps to unindexed or to a sync failure, and both block signing.
2. **B1** (`observed_leaf_floor_in`, `leaf_cursor.cpp:14-27`).
   - Per range, it takes the greatest observed leaf below `hi` and counts it only if it is ≥ `lo`. So peer-range leaves above `hi`, and leaves below `lo`, are ignored.
   - Both the persistence path (`collect_observed_leaves`, `wallet_scan.cpp:23-41`) and the live floor provider (`wallet_signer_setup.cpp:361-370`) use `effective_ranges(w.ranges, w.device_id, change)`.
   - Recovery-only installations never raise ordinary floors (`wallet_scan.cpp:36`).
   - Ranges are established (`ensure_sole_device_ranges`) before the first `adopt_tracker_observations` (`:325-331`).
3. **B2.** The floor provider throws on `has_unindexed_spend(owner)` (`:366-367`).
   - It is consulted inside `next_leaf_for` for every candidate range (`binding.cpp:171-172`). `bind_inputs` and `bind_and_sign` call `next_leaf_for` for every input address (`binding_sign.cpp:44, 84`).
   - Plan-time salt prediction also calls it (`wallet_payment_plan.cpp:185`, `wallet_bridge_plan.cpp:59`, `wallet_rpc_sweeps.cpp:73, 200`), and no caller catches the exception.
   - **Restart and rewind.** `unindexed_spends_` lives only in memory. It is cleared by `rewind_scan` (deep reorg, unlock watch-set growth, `rescan_through`) and is empty at daemon start. The block still holds, because:
     - every ordinary sign passes `require_sign_freshness(w, tip)` with `tip` equal to the *tracker's* scanned height (`sync_logged` → `CoinTracker::sync` → `scan_to`);
     - `require_wallet_tip_floor` refuses `tip < highwater.last_scanned_height` (`NODE_REGRESSED`);
     - `WALLET_SYNCING` refuses `highwater.last_scanned_height < node_tip` (`wallet_spend.cpp:43, 60-68`).
     - Together they force tracker tip ≥ node tip. Every block the node serves has therefore been re-ingested, and the unindexed flag re-derived, before any binding.
     - `highwater.last_scanned_height` only increases: it is set in `sync_logged` when `tip >` the old value, and in `apply_wallet_scan` after the `NODE_BEHIND` check.
     - The recovery quote checks unindexed spends on all roots and the mempool, and requires `tracker.last_scanned() == node tip` (`wallet_rpc_recovery_preview.cpp:65-104`). Handoff checks it too (`handoff_state.cpp:97`). The restore scan refuses `unfenced_spent` (`wallet_scan.cpp:106-112`).
     - This closes the prior run's open question (`restore-rollback-quarantine-discovery-children.md`, Out-of-batch): signing right after a restart is refused until the tracker catches up.
4. **B3.**
   - `HighWater::raise` is monotone.
   - `collect_observed_leaves` raises and `checkpoint_highwater` persists through `highwater_store` (MAC'd). The in-memory copy is replaced only after the store succeeds (`wallet_scan.cpp:43-49`).
   - `send`, `bridgelock`, the sweeps and consolidation call `sync_logged` before planning, so an observed floor is persisted before the binding. A store failure propagates out of the RPC.
   - The live floor provider also takes the tracker floor directly, so a floor not yet persisted still bounds the leaf. After signing, the tree persist callback raises high-water to the new cursor (`wallet_signer_setup.cpp:185-191`).
   - Restore fences are persisted (`checkpoint_highwater`) before `adopt_recovered` (`wallet_scan.cpp:193-194`).
   - Disconnect leaves `observed_leaves_` intact (`disconnect_block`), and high-water is never lowered. `CoinTracker::reset()` is called only in the restore wipe, which also deletes high-water and forces a Tier-2 reclaim scan.
5. **Gaps (already filed, cited rather than refiled).**
   - B4: `observed_leaves_` is filled from depth-0, signature-unverified blocks, while the spec says "confirmed spend". Filed as `node-fabricated-spend-permanently-raises-leaf-floor` (Low). With a sole whole-tree range the "device's ranges" include the disaster band, so the same issue covers failure mode 71.
   - A newly allocated receive or change address is watched without a history rescan (`wallet_rpc_receive.cpp:48`, `wallet_spend.cpp:126`), so it has no chain floor and no unindexed block for history the wallet did not know. Filed as `receive-rotation-gap-hides-address-from-restore-and-reallocation-skips-history-rescan`. Growth of the watch set at unlock does trigger `rewind_scan` (`wallet_unlock.cpp:139-146`).

**Test to confirm B2 across a restart.** Mock `ChainClient` serving block h with a watched-owner input and no `leaf_index`. Then:
1. Sign: expect "Missing or invalid leaf_index".
2. Recreate `CoinTracker` (restart), keep `keys/highwater`, and call `send` with a sync budget that stops below h: expect `NODE_REGRESSED`.
3. Complete the sync: expect "Missing or invalid leaf_index" again.

### C — Freshness gating of new bindings

**Claim.** No new binding is created when the chain tip cannot be read, or when the wallet's chain view is behind the node or behind its own checkpoint. Exact replay of an already-bound digest is never blocked by a freshness check. Spec: `bind_and_sign` fails with `StaleFreshness` "when the chain tip is unavailable"; `resign` "performs no freshness check" (`specie-wallet-spec.tex:448, 492-493`). `W` is a defined but unused policy parameter.

**Steps.**
1. **Signer-level gate.** `require_fresh()` throws `StaleFreshness` unless a callback is installed and returns true. An absent callback fails closed (`binding_sign.cpp:21-24`). It is called in both new-binding entry points after leaf selection and before `reserve` (`:50, :90`).
   - walletd's callback returns false when `current_tip < 0`, which covers a node error (`wallet_signer_setup.cpp:346-360`).
   - For a sole whole-tree owner the callback is otherwise always true.
   - The `vault_replica_fresh` window branch is unreachable for ordinary signing: `usable_ranges` is empty unless the owner is a sole whole-tree owner, so `next_leaf_for` throws first.
2. **walletd gate** (`require_sign_freshness`, `wallet_spend.cpp:21-78`). It refuses when:
   - the wallet is recovery-only;
   - provenance is unknown;
   - a restore fence is pending;
   - the node reports not synced (IBD, blocks ≠ headers, peers < `min_peers`);
   - the node chain name is wrong;
   - the tracker tip is below the checkpoint;
   - a chain check is pending or has diverged;
   - the scan checkpoint is below the node tip;
   - the node is pruned above the birthday.
   - `get_block_count` failures throw.
3. **Coverage.** Every ordinary new binding goes through `PreparedSpend::sign` (`wallet_spend.cpp:102-114`). Callers:
   - `send` (`wallet_rpc_payment.cpp:281`)
   - `bridgelock` (`wallet_rpc_bridge.cpp:159`)
   - `sweepowner` and background `sweep_ready_twins` (`wallet_rpc_sweeps.cpp:81`, tick tip `reached`)
   - consolidation (`:209`)
   - All take `tip` from `sync_logged`.
   - Payment-ID retries return the recorded binding before reaching sign.
   - `bumpfee` does not exist.
   - Handoff creates no bindings.
   - Recovery (Band-3) signing does not call `require_fresh`. Its gate is `current_recovery_quote`: synced node, chain checks, `tracker.last_scanned() == node tip`, tip floor, unindexed refusal. It is re-run immediately before `PreparedSpend::recovery` (`wallet_rpc_recovery_review.cpp:84-97`). An unavailable tip throws.
4. **Replay.** `resign` → `regenerate_` has no freshness call. `replay_payments` reconstructs, checks `digest == binding.dig`, and broadcasts.
   - The `rebroadcast` RPC does add a synced-node check. That is not a vault-freshness check, and it never leads to a new leaf.
5. **What "stale" is measured against.**
   - The only inputs the node cannot forge are the persisted `highwater.last_scanned_height` and hash (no regression, chain-check).
   - Everything else is self-reported by the node: the sync flag, header count, peer count and tip.
   - No local wall clock is compared against tip time; `mediantime` is parsed but unused for this.
   - A node that is lying or eclipsed can present a stale tip as fresh. `restore-trust-model.md:89-104` documents this ("Freshness tip … trust the node") as a limitation the wallet cannot close without validation.
   - For a sole signer, chain floors are secondary to local bindings and high-water, so a stale tip alone does not produce leaf reuse.
   - Not filed: documented design, and it is not reachable as leaf reuse without the already-filed rollback or Tier-2 premises.

**Test to confirm.** Mock a chain client whose `get_block_count` throws after planning. Expect `StaleFreshness` or an RPC error, and no change to `bindings.dat`.

### D — Reorg, eviction and expiry classification

**Claim.** After reorg, mempool eviction, fee-ceiling failure or signing-domain change:
- (D1) the inputs of a bound transaction are released for a fresh-leaf spend only when every binding covering them has a non-zero signed expiry `e` with synced tip ≥ `e + 128`, the coin is still live, and the owner is not conflicted;
- (D2) no path removes or rebinds the original `(path → dig)`;
- (D3) node statuses, error strings and mempool absence never release inputs.

**Steps.**
1. **Anchor of `e`.** `ReplayBlob.expiry_height` is the signed field. It is validated at bind, decoded strictly, and reconstruction requires `digest == binding.dig`. Release therefore uses the authoritative signed expiry, not a node-supplied status.
2. **Release paths.** Every release uses `settled_expiry_height(t) = t − 128`:
   - (i) `release_expired_freezes` (`wallet_coins.cpp:169-221`): the maximum expiry over all bindings per input commitment; any zero-expiry binding or conflicted owner makes the coin unprovable; `live_count > 0` is required.
   - (ii) The coin-reservation guard `coin_bound_in_replay` → `has_input_reservation(c, settled(highwater.last_scanned_height))` (`binding.cpp:36-46`), used by `guard_inputs_unused` and `coin_committed`.
   - (iii) The recovery signer's `has_input_reservation(commitment, tip − 128)` (`recovery_sign.cpp:163, 176-177`).
   - The `EXPIRY_RELEASE_MARGIN_BLOCKS` and `RECOVERY_SETTLE_BLOCKS` margins are the same constant (`wallet_coins.hpp:50`).
   - A coin must clear (i) *and* (ii) to be selected. (i) uses the tracker tip, (ii) the persisted checkpoint. When they disagree, the result is conservative, not permissive.
   - The `pending_spends.erase` in `sync_logged` (`wallet_scan.cpp:229-232`) applies only to coins the tracker sees spent. After a reorg un-spends them, they stay in the persisted `used_coins` and remain reserved by the binding.
3. **Static, contingent and expired cases.**
   - Static-invalid early release (spec case (a), a MAY) is not implemented. `classify_replay` maps `tx-structure` and `bad-txns-conservation` to Abandoned, which only prunes the cached wire (`wallet_replay.cpp:188-207, 300-303`); the inputs stay frozen until `e + 128`.
   - Contingent failures (orphaned inputs, eviction, fee above ceiling, domain mismatch) are never released early. Replay refuses domain-not-applicable wires (`check_replay_wire`).
   - Practically-dead release is not implemented, which is conservative.
   - Releasing a contingent transaction at `e + 128` matches case (c), because after `e` every transaction is consensus-expired.
4. **D2.** No erase path for bindings exists in walletd or core. The only removals are `map_.clear()` before load and the restore wipe of `bindings.dat` under the A gates.
   - `classify_payment`, `observe_payment` and `outbound_payment_statuses` produce status data only; `observe_payment` works on a tracker snapshot.
   - The `handoff_replay` status use is restrictive.
   - A re-spend of a released coin draws `next_leaf_for` > every bound leaf (B and binding-gate arguments). So a lying node that advances its reported tip produces two signatures over one *coin* under two *different* leaves (a double-spend race), not leaf reuse. `restore-trust-model.md:100-104` documents that the cool-down clock belongs to the node.
5. **Reorg depth.** A reorg can re-include a transaction only at heights ≤ `e` on the new branch. The 128-block margin plus `live_count(c) > 0` means release needs a reorg deeper than 128 to put a still-valid original back, and the tracker would then see the coin spent.

**Test to confirm (scenario 15).** With the tracker at `e + 127`, the input stays in `used_coins` and `send` gives `COIN_FROZEN`. At `e + 128` it is released and `send` signs at `next_leaf_for` > the bound leaf. The original `(path → dig)` stays in `bindings.dat`.

**Issues filed**: none. Gaps found in B are covered by existing plausible issues, cited:
- `/workspace/audits/wallet-onetime-key/issues/plausible/node-fabricated-spend-permanently-raises-leaf-floor.md` (B4)
- `/workspace/audits/wallet-onetime-key/issues/plausible/receive-rotation-gap-hides-address-from-restore-and-reallocation-skips-history-rescan.md` (B, newly watched addresses)
- `/workspace/audits/wallet-onetime-key/issues/plausible/sealed-seed-copy-bootstraps-signer-without-sole-device-confirmation.md` (A, entrypoint not routed through the import matrix)
- `/workspace/audits/wallet-onetime-key/issues/plausible/tier2-cool-down-shorter-than-mempool-expiry-and-quarantine-not-held.md` and `post-restore-coins-bypass-node-trust-arming.md` (A5 and C node trust)

**Unanchored findings**: none.

**Out-of-batch findings** (in scope of the main property, other sub-properties; not filed):
- A node can make the wallet prune a cached wire by answering a rebroadcast with `tx-structure` or `bad-txns-conservation` (`classify_replay` → Abandoned → `prune_wire`). For a binding with no recorded input slots, `handoff_replay.cpp:135-139` then refuses handoff ("needs its exact replay wire or verified settlement") until the payment settles. This blocks handoff, not signing; it belongs to the handoff-completeness children. Confirm with a mock node returning `tx-structure` on `sendrawtransaction`, then `stagehandoff`.

**Out-of-scope observations**: none new. (A double-spend race after node-advanced expiry release is documented and is not leaf reuse.)

**Missing from targets**: none.

**Items to add to enumeration lists**:
- **To `security-properties.md`** (under line 107): the sub-leaves A1–A5 above, in particular "Restore classification derives record keys from the configured account, so another account's state for the same phrase is recognised as same-seed (refuse) rather than foreign".
- **To `security-properties.md`** (under line 109): "The unindexed-spend block survives restart and rewind because signing requires the tracker to rescan to the node tip".
- **To `failure-modes.md`**:
  - "Restore and import classify existing state with keys derived from the daemon's configured account, so same-phrase state of another account reads as foreign and can be wiped under `overwrite` when `seed.fp` is missing."
  - "Volatile chain-derived blocks (unindexed spends, observed leaves) are not persisted, and the sign gate's tip comes from a source other than the tracker's own scanned height, so a restarted or rewound tracker signs before re-deriving them."
  - "A node error string prunes the only exact-replay artifact of a binding that has no recorded input slots."
- **To `code-locations.md`**:
  - `wallet/walletd/src/wallet_restore.cpp` lines 142-160 (the same-seed and foreign decision matrix: conflict, resume, wipe, overwrite, sole);
  - `wallet/walletd/src/wallet_rpc_setup.cpp` `createwallet` (refusal on existing `seed.enc` only) and `importmnemonic` dispatch;
  - `wallet/walletd/src/wallet_unlock.cpp` lines 139-153 (watch-set growth → `rewind_scan`);
  - `wallet/walletd/src/wallet_scan.cpp` `sync_logged` ordering (`release_expired_freezes` runs before the checkpoint advance);
  - `wallet/core/src/recovery_sign.cpp` lines 163-177 (recovery-signer settle window);
  - `wallet/walletd/src/installation.cpp` `register_wallet_device` line 269 (`reclaim = Reclaim && !is_primary`, with no check of an existing non-retired primary).
- **To `spec-statements.md`**: wallet spec lines 433-441 (band reconciliation: advance with `skip_to`, refuse behind the cursor; `resign` moves no cursor), and line 130 (`W` defined as a policy parameter, with no normative use).

**Ambiguities / uncertainties**:
- **A5.** A restore with `sole_device=true` into a second datadir on the same OS account reclaims primary from a non-retired, merely-stopped primary datadir. That datadir's bindings are never read. Only the stride and the operator's confirmation stand between them. The spec permits Tier-2 reclaim when "no active sibling installation" exists. Whether a stopped-but-registered primary datadir counts as an "active sibling" needs a maintainer reading. Leaf reuse would also need more than 1024 unconfirmed leaves at one address, so I did not file.
- **Observation (a) in A.** The `IMPORT_OVERWRITE_NOT_ARMED` text says the state "could not be matched to this phrase" when it belongs to the same phrase under another account. This is a UX and documentation mismatch. No leaf reuse for the restored account.
- **C.** The property's word "stale" is stronger than the spec, which only names "tip unavailable". I argued the strongest reading and recorded that staleness against a lying node is undetectable by design.
