# Sub-property Audit Run: late-arriving coins, change/receive ownership, destination validation, address provenance

**Batch**: `security-properties.md` lines 136, 138, 139, 140 (children of "No operation strands funds the user controls", line 133). Each leaf is argued directly from the code it names. Everything was settled by static reading; there is no build or network in this container.

Items audited:
- A (Late-arriving coins remain spendable): the argument closes in code for all three cases (retired address → `sweepowner` over the reserve; evacuated seed → `rescan` + RESUME/REPEAT disaster-band batches; next leaf ≥ 49,152 → Band-3 from a recovery-only installation only). Two operator-facing gaps were filed at Info: the reserve exit has no UI or documented procedure, and the recovery wallet invites new receipts at the evacuated seed. Reserve sizing and twin consumption are existing issues.
- B (Change and receive addresses are wallet-owned and discoverable): the argument closes for derivation, ownership and dense discoverability of change. One gap was filed at Info: change is routed into the reserve that its own payment opens, and then blocks default sends. Receive hand-out after retirement is covered by existing `getaddress-and-receive-screen-keep-offering-at-reserve-address` and the new recovery-only Info issue.
- C (Payment destinations are validated before binding): the argument closes for every Specie-address destination. There is one strict decoder (`address.cpp:decode_address`), called at all ten production sites with `w.net`, and there are no other decoders in the UI, Tauri or CLI. Bridge `dest` is an opaque foreign-chain Word with no specified checksum (wording over-reach, see Ambiguities). Filed at Info: `bridgelock` never checks `chain_id` registration (spec SHOULD), so it burns a leaf on an unincludable lock.
- D (Receive and change addresses come from seed derivation): the argument closes. Roots come from keygen over `seed_for` or from a seed-MAC'd keychain. Handoff roots are re-derived. The unauthenticated `watchonly.dat` never reaches an address offered to payers or used for signed change. The UI fixture backend is reachable only when `import.meta.env.DEV` is true and the page is not under Tauri.
Items deferred: none.
Items skipped: none.

**Sub-leaves identified** (argued in this run):
- Inside A: `Coins arriving at a retired (reserve-band) address have a reachable, documented exit`. The code exit (`sweepowner`) holds. Documented and UI exits fail (filed with the B issue).
- Inside A: `Coins arriving at an evacuated seed are discoverable and quotable by the recovery installation`. Holds: `rescan` re-runs `recover_against` + `adopt_recovered` in recovery mode (`wallet_scan.cpp:78-195`), `RECOVERY_DESTINATION_PROBE = 4` plus gap 1, and quoting requires a scan at the tip.
- Inside A: `Recovery input reservations on evacuated commitments release for later equal-commitment coins`. Holds. This closes the unverified variant noted in run `sweeps-fee-ceiling-wire-eol-reserve`: recovery bindings live in `map_` (`recovery_sign.cpp:195-212`), so `release_expired_freezes` sees their expiry and drops the commitment from `used_coins` at expiry + 128 when a live coin exists.
- Inside A: `Coins beyond the end-of-life band on a live primary have a path`. Code: Band-3 only, from a recovery-only installation (per OS account, so in practice another account or host). Spec `wr:exhaust` says such coins are permanently unspendable by design. Error texts (`OWNER_EXHAUSTED` "permanently stranded", `RECOVERY_LEAF_RESERVED`) do not mention the Band-3 option. Noted, not filed (by design plus existing `retired-source-and-lost-recovery-journal-exit-only-from-another-os-account`).
- Inside B: `Change never lands in a reserve opened by the same transaction`. Fails (filed Info).
- Inside B: `No receive address is presented for receipt by a recovery-only installation`. Fails (filed Info).
- Inside C: `Bridge-lock chain id is registered before binding`. Fails (filed Info).
- Inside D: `Fixture/dev transports unreachable in production front ends`. Holds.

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`.
- `security-properties.md` property paragraph and lines 120-160. `failure-modes.md` lines 60-100 (stranded funds, change and decoder and provenance patterns). Spec statements `#ws-address-decoder-validation`, `#ws-watch-only-no-xpub`, `#ws-wr-exhaust`, `#ws-wr-restore-path2-disaster`, `#ws-historical-owner-index`, `#ws-wr-gap-*`, `#bx-sign-evac`, `#bx-evac-leaf-selection`, `#dt-leaf-reuse-and-exhaustion`, `#ff-watch-only-manifest`, `#rt-signing-limits-per-address`, `#rt-recovery-destination-check`, `#rt-recovery-journal-unverified-blind-repeat`, the bridge-lock construction rule (line 277), `#tx-sign-allow-reserve-comment`. Wallet spec §§ band boundaries, planted outputs, `wr:cursor`, `wr:exhaust`, `wr:restore`, bridge-lock construction (lines 590-900).
- Code: `core/src/{address.cpp, key_manager.cpp 95-310, key_manager_store.cpp 140-200, binding_sign.cpp 1-140, binding.cpp 55-75, recovery.cpp 60-140, tx_builder.cpp 45-75}`, `core/include/specie/wallet/{leaf_cursor.h, address.h}`; `walletd/src/{wallet_rpc_receive.cpp (all), wallet_rpc_sweeps.cpp (all), wallet_spend.cpp 95-230, wallet_coins.cpp 120-221, wallet_rpc_recovery_preview.cpp 1-230, wallet_scan.cpp 60-215, wallet_unlock.cpp 215-285, wallet_payment_plan.cpp 125-200, wallet_rpc_payment.cpp (send/buildtx decoding), wallet_rpc_bridge.cpp 20-175, wallet_bridge_plan.cpp 30-80, wallet_rpc_mining.cpp, wallet_rpc_session.cpp 55-75, main.cpp 300-430}`; `ui/src/{app/wallet.ts, rpc/transport.ts, rpc/devTransport.ts, screens/Receive.tsx, screens/Send.tsx (grep), screens/Bridge.tsx (grep)}`, `ui/vite.config.ts`, `ui/package.json`, `ui/src-tauri/{tauri.conf.json, Cargo.toml, src/main.rs (fn list)}`; `node/src/rpc/node_rpc.cpp` `getbridgeregistration`; `wallet/docs/restore-trust-model.md` 330-460.
- Prior material: runs `signed-content-retired-paths-destinations-coin-selection`, `strand-funds-exit-handoff-watchonly-thirdparty`, `sweeps-fee-ceiling-wire-eol-reserve`; issues `getaddress-and-receive-screen-…`, `receive-rotation-gap-…`, `address-reserve-checks-…`, `end-of-life-reserve-fixed-…`, `third-party-twin-groups-…`, `planted-twin-group-over-max-inputs-…`, `retired-source-and-lost-recovery-journal-…`, `demo-seed-escape-hatch-…`, `vite-preview-inherits-…`.

## Argument summary

### A. Late-arriving coins remain spendable

**Claim (strongest reading).** For any coin that lands (i) at an address whose ordinary band is used up (next leaf in [48,128, 49,152)), (ii) at an address whose end-of-life band is also used up (next leaf ≥ 49,152), or (iii) at any address of a seed after Band-3 evacuation began, some permitted path exists that the operator can reach and that the wallet documents: the end-of-life reserve, a recovery-band batch, or a defined operator procedure. Adversary: third-party payers (any amount or count), a lying node within its trust limits, crashes.

**Steps.**
1. *(i) Retired address.* `sweepowner <addr>` (`wallet_rpc_sweeps.cpp:224-278`) decodes the address strictly, syncs, collects unspent coins at the owner at depth ≥ 0 that are not committed, runs `select_sweep` (≤ 32 coins, value > marginal fee, depth ≥ D) and calls `sweep_selected` → `PreparedSpend::sign(OwnerSweep)` → `sign_tx(allow_reserve)`. `bind_inputs` then permits leaves in [48,128, 49,152) only when every output pays `expected_owner({1, sweep_change_index, 0})` and the input is not the target itself (`binding_sign.cpp:74-90`). The target is `peek_change()`, which is `c+1` once `c`'s cursor ≥ 48,128. **Holds in code.** Capacity: 1,024 leaves × 32 coins, eroded by twin groups (existing issues `end-of-life-reserve-fixed-…`, `third-party-twin-groups-…`, `planted-twin-group-over-max-inputs-…`, not re-filed). **Gap (operator reachability):** `sweepowner` appears only in RPC help. No UI action exists (`grep sweepowner ui/src` is empty) and no doc describes it. Ordinary `send` and `consolidate` keep selecting the sweep-only coin and fail. Filed Info (`payment-change-lands-in-its-own-end-of-life-reserve-and-blocks-default-sends`).
2. *(ii) Beyond the reserve.* `require_spend_leaf` throws `DisasterLeafReserved` for every ordinary or sweep path (`binding_sign.cpp:26-31`). The only remaining path is Band-3 through a recovery-only installation (`bind_inputs`/`bind_and_sign` refuse in that role; `sign_recovery_leaf` draws from [49,152, 65,536)). Spec `wr:exhaust` says such coins are "permanently unspendable", so this is by design. The recovery band is reachable only by opening a recovery-only installation, in practice from another OS account (existing Info issue). The `OWNER_EXHAUSTED` text ("permanently stranded") fires only at 65,536 and does not mention Band-3. Noted only.
3. *(iii) After evacuation.* The recovery installation discovers newly touched indices through `rescan` → `recover_against(view, …, GAP_LIMIT, destination)` → `adopt_recovered` (`wallet_scan.cpp:78-195`). The destination probe forces ≥ 4 indices per branch. Quotes require `last_scanned == tip` (`wallet_rpc_recovery_preview.cpp:73-75`), so the docs' instruction "run `rescan` before requesting a new quote" is the defined procedure. New batches draw fresh Band-3 leaves while `!bits.all()` (`:118`). RESUME needs the intact journal; otherwise REPEAT on the console. A later coin whose commitment equals an evacuated one is held by `used_coins` until expiry + 128. Recovery bindings are in `map_`, so `release_expired_freezes` releases it (`wallet_coins.cpp:169-221`, `recovery_sign.cpp:195-212`). **Holds.** **Gap (invitation to late receipts):** on the same installation, `getaddress`, the `walletunlock` response and the desktop Receive screen present the evacuated seed's address for receipt (QR, "You can receive multiple payments"), although `receive_address` refuses with `RECOVERY_ONLY`. Filed Info (`recovery-only-installation-presents-evacuated-seed-address-for-receipt`).

**Failure-mode cross-check.** FM line 74 (late arrivals with no permitted path): code paths exist for all three cases. Reachability and documentation gaps were filed at Info. FM line 69 (fixed reserve): existing. FM line 70 (offered after threshold): existing plus the new recovery-only variant. FM 90-91 (freezes without exit): the recovery commitment freeze has an exit (closed above).

**Confirming tests.** (a) Regtest: retire address `r` (fence its cursor to 48,128), pay `r` from a third party, run `sweepowner r` → success, coin at `c`. (b) Recovery-only installation: finish evacuation, pay a previously untouched index `n+1` (with `n` touched), `rescan`, `previewrecoverysweep n+1` → a quote with a fresh disaster leaf. (c) Pay an evacuated coin's exact (amount, owner, salt) again and assert it becomes quotable after expiry + 128.

### B. Change and receive addresses are wallet-owned and discoverable

**Claim.** Every change output the wallet signs pays a seed-derived change root `(1, idx)` that is not exhausted. A later seed-only restore finds it (dense allocation, gap 1). The wallet never hands out a receive address for new receipts once that address or its seed is retired.

**Steps.**
1. *Derivation.* `peek_change()` = `change_root_for(active_change_index())` = keygen over `seed_for(1, idx)` (`key_manager.cpp:176-207`). Holds.
2. *Commit before binding.* `PreparedSpend::sign` → `commit_change` requires `tx.outputs.back().owner == peek_change().owner`, then `commit_change_address` → `generate_change` → `persist()` (keychain MAC'd, atomic) before `sign_tx` (`wallet_spend.cpp:119-131`). Delegated payments run the same lambda as `prepare_change` inside `bind_inputs` before `reserve`. Sweeps and consolidation pay `peek_change().owner` and pass the same check. Bridge `change_to` is user-supplied (strictly decoded). Holds.
3. *Dense change branch.* `idx+1` is used only when `cursor(1, idx) ≥ 48,128`, which requires `idx` to have signed and therefore received. A committed-but-expired change index stays active until reused, so no hole appears. After restore, `change_active_ = highest touched + 1` (`key_manager.cpp:301`). Holds for honest chains. The cursor-vs-effective-leaf and node-floor variants are existing issues.
4. *Not exhausted.* `active_change_index` checks the tree cursor before signing. **Gap:** for the payment that spends `c` at leaf 48,127, change goes to `c`, which that same signature pushes into its reserve. The wallet's consolidated balance becomes sweep-only, and default `send` (largest-first, unfiltered pool) fails with `AddressSweepOnly` until `sweepowner` is run. Filed Info.
5. *Receive hand-out after retirement.* `getnewaddress`, `rotateaddress` and `createinvoice` go through `receive_address` → `active_receive_address`, which rotates at the reserve after an on-chain receipt and refuses in recovery-only mode. `getaddress` and the unlock, create and import responses bypass both. The at-reserve case is filed already (`getaddress-and-receive-screen-…`). The recovery-only case is new (filed Info, see A3). `exportwatchonly` and `persist_watchonly` export `active_` lazily, so a manifest can name an at-reserve receive address. That has the same root cause as the existing issue and is noted only.

**Failure-mode cross-check.** FM 76 (change at or near reserve or undiscoverable): the boundary case was filed. Discoverability holds, except for existing issues. FM 78 (unauthenticated manifest): see D.

### C. Payment destinations are validated before binding

**Claim.** Every destination string that becomes a signed output owner (send, buildtx/send with invoice, delegated send, sweepowner, bridge `change_to`, recovery preview, review and sign, disaster restore destination, regtest mining) is decoded by a decoder that verifies the bech32m checksum over the active network's HRP, rejects uppercase and foreign HRPs, requires exactly 77 data groups, 48 bytes and zero padding, and rejects non-canonical limbs without reducing. No front end bypasses it.

**Steps.**
1. *One decoder.* `address.cpp:122-165`. `hrp_for(net)`; reject any uppercase; require `addr` to start with `hrp + '1'`; charset lookup; checksum `polymod(hrp_expand(hrp) ‖ data) == BECH32M_CONST`; payload exactly 77; strict `convertbits(…,5,8,false)` rejects leftover ≥ 5 bits or non-zero pad; size 48; `canonical_word` (limbs < `0x7F000001`). Returns `nullopt` on any failure and never reduces. This matches `#ws-address-decoder-validation` item for item.
2. *All call sites pass `w.net`.* `wallet_rpc_payment.cpp:168,240`; `wallet_rpc_sweeps.cpp:251`; `wallet_rpc_receive.cpp:272`; `wallet_rpc_bridge.cpp:126`; `wallet_rpc_recovery_preview.cpp:45-46`; `wallet_rpc_recovery_review.cpp:47`; `wallet_disaster_restore.cpp:108`; `wallet_rpc_mining.cpp:110` (regtest-only). `w.net` comes from strict `--chain` parsing, and `require_wallet_network` ties it to the node. A grep over `wallet/`, `node/consensus`, `node/src/ledger`, the UI (`.ts/.tsx`) and Tauri (`.rs`) finds no other decoder. The UI only `.trim()`s and forwards. The fixture's lax `validAddr` exists only in the DEV transport. `wots_wallet.hpp` encodes and never decodes.
3. *Recovery destination independence* (adjacent): `locate_owner(*to)` refusal plus the recover-time probe. Argued in other runs. Not re-argued.
4. *Bridge.* `dest` and `chain_id` are raw canonical Words. The spec defines no checksummed form for them, so the checksum/HRP clause cannot apply. **Gap:** the spec's SHOULD ("verify that chain_id is registered before signing") is not implemented, although the node offers `getbridgeregistration`. A mistyped chain id burns a leaf and freezes the inputs until expiry. Filed Info (`bridge-lock-binds-leaf-without-checking-chain-registration`).

**Failure-mode cross-check.** FM 79 (lax decoder): holds. FM 80 (encoder default): `hrp_for` fallback unreachable (previous run). Not re-filed.

**Confirming tests.** A differential fuzz of `decode_address` against a reference bech32m implementation, covering mixed case, the `tspc`/`spc` prefix, 76/78 groups, pad bit set, a limb equal to p, and a valid checksum under another HRP.

### D. Receive and change addresses come from seed derivation

**Claim.** Any owner root returned to a payer (`getaddress`, `getnewaddress`, `rotateaddress`, `createinvoice`, unlock, create and import responses, watch-only export) or used as a signed change or sweep target is either keygen output over `seed_for(change, index)` or loaded from a keychain authenticated with a seed-keyed MAC. No unauthenticated cache, fixture or fake backend reachable in a production front end can supply it.

**Steps.**
1. *Keychain.* `open_keychain` refuses on MAC failure (`wallet_mac_verify_strip` keyed by `seed_for`), on a seed-fingerprint mismatch, a foreign account, a non-canonical root or a duplicate index (`key_manager_store.cpp:147-200`). New roots come only from `generate`, `generate_change` and `adopt_recovered` (derived by `recover` via `specie_derive_seed`). Handoff adoption re-derives each root and refuses on mismatch (`key_manager.cpp:144-166`). Rolled-back keychains are still seed-derived (rollback is another property).
2. *watchonly.dat.* It has a SHA-256 checksum only, so it is unauthenticated. `load_watchonly` feeds only `tracker->watch_owner` and `pub_active_root`. Every address-returning RPC requires `require_unlocked`/`require_keys`, so `km` is present. `pub_active_root` is used only as the preview change owner in `plan_tx` when `km` is null, and `PreparedSpend::sign` re-plans or re-checks against `peek_change()`. Holds.
3. *UI.* `selectBackend`: Tauri, then HTTP proxy, then `DevTransport` only if `import.meta.env.DEV`. `vite build` (the Tauri `beforeBuildCommand`) sets DEV false, and under Tauri the real transport is chosen first. With neither, the UI throws "no wallet backend". `DevTransport.isReal = false`, and the UI badges it. No screen imports the fixture directly. The Tauri shell forwards to walletd and fabricates no responses. Holds. The existing `vite-preview-inherits-…` issue concerns the proxy cookie, not address provenance.

**Failure-mode cross-check.** FM 78: holds. FM 103 (mock implementations linked): covered by other runs.

## Issues filed
- `/workspace/audits/wallet-onetime-key/issues/plausible/payment-change-lands-in-its-own-end-of-life-reserve-and-blocks-default-sends.md` (Info; B, A)
- `/workspace/audits/wallet-onetime-key/issues/plausible/recovery-only-installation-presents-evacuated-seed-address-for-receipt.md` (Info; B, A)
- `/workspace/audits/wallet-onetime-key/issues/plausible/bridge-lock-binds-leaf-without-checking-chain-registration.md` (Info; C)

Cited, not re-filed: `getaddress-and-receive-screen-keep-offering-at-reserve-address`, `address-reserve-checks-use-tree-cursor-not-effective-next-leaf`, `end-of-life-reserve-fixed-at-1024-leaves-never-checked-against-live-coin-count`, `third-party-twin-groups-consume-retired-address-end-of-life-reserve`, `planted-twin-group-over-max-inputs-blocks-sweep-and-evacuation`, `receive-rotation-gap-hides-address-from-restore-and-reallocation-skips-history-rescan`, `retired-source-and-lost-recovery-journal-exit-only-from-another-os-account`, `node-fabricated-spend-permanently-raises-leaf-floor`.

## Unanchored findings
None.

## Out-of-batch findings (not filed)
- `exportwatchonly` and `persist_watchonly` record the lazily rotated `active_`, so an external watch-only consumer can be told an at-reserve address is active. This has the same root cause as `getaddress-and-receive-screen-…` (sibling "Address retirement keeps an end-of-life reserve").
- Error texts at exhaustion (`OWNER_EXHAUSTED` "permanently stranded", `RECOVERY_LEAF_RESERVED`) do not point to the Band-3 recovery-only path. That is a documentation gap only.

## Out-of-scope observations
- The node-side mining payout decoding (`node_rpc.cpp`) was not reviewed. Miner and node are out of scope.
- `buildtx` while locked previews change to `pub_active_root`, which is the receive branch's active root, not a change root. This is preview-only and re-planned at `send`.

## Items to add to enumeration lists
- **To `security-properties.md`**:
  - Under B: "Change never lands in an end-of-life reserve opened by the same transaction, and sweep-only coins are excluded from default payment and consolidation selection."
  - Under B or A: "A recovery-only installation never presents the evacuated seed's addresses for receipt on any RPC or UI path."
  - Under C: "Bridge-lock chain id is confirmed registered with the node before binding (spec SHOULD)."
  - Under A: "Every exit for coins at a retired or exhausted address is reachable from each shipped front end and documented."
- **To `failure-modes.md`**:
  - "The change-address rotation check runs on the pre-signing cursor, so a transaction that consumes the last ordinary leaf of its change address returns its change into that address's reserve."
  - "A role-restricted installation (recovery-only, retired) refuses address allocation on one RPC but still displays the address for receipt on another (lookup RPC, unlock response, UI)."
  - "Default coin selection includes coins whose owner can only be swept, so every ordinary spend fails until an operator-only procedure runs."
  - "A bridge lock to an unregistered chain id is bound before the registry is consulted, burning a leaf and freezing its inputs until expiry."
- **To `code-locations.md`**: `wallet/walletd/src/wallet_rpc_receive.cpp` `getaddress` (lines 108-139), as distinct from `receive_address`; `wallet/ui/src/app/wallet.ts` `selectBackend`/`makeTransport`; `wallet/ui/src/rpc/devTransport.ts`; `node/src/rpc/node_rpc.cpp` `getbridgeregistration` (lines 1440-1474) as an unused wallet-relevant node API.
- **To `spec-statements.md`**: `wallet/docs/restore-trust-model.md:355` "The recovery wallet can display its current address. It refuses to issue receiving addresses or invoices…" (if not already extracted beyond `#rt-recovery-destination-check`); wallet spec `specie-wallet-spec.tex:701-702` "Where connected to a node, the wallet SHOULD verify that chain_id is registered before signing" as its own statement.

## Missing from targets
Nothing needed was missing.

## Ambiguities / uncertainties
- C's wording ("every … bridge … destination is decoded with checksum, active-network HRP…") cannot apply to bridge `dest`/`chain_id`, which are opaque foreign-chain Words with no specified checksum. I read C for bridges as "Specie-side change destination strictly decoded, plus the spec's registration SHOULD".
- B's "non-exhausted" is met to the letter at the change boundary (1,025 leaves remain when handed out). I filed on the stronger reading from failure mode line 76 ("at or near its reserve"), at Info.
- A's "defined operator procedure": `sweepowner` is defined in RPC help only. I count the code path as present and the documentation and UI reachability as the gap.
- The recovery-only `getaddress` behaviour matches the documented "can display its current address". The filing concerns the UI and RPC framing, at Info.
