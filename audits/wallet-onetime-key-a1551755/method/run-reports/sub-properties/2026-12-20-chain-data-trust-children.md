# Sub-property Audit Run: chain-data and node-trust children (orphan replay, confirmation gating, restrictive node reads, pinned parameters)

**Batch**: `security-properties.md` lines 112–115, the four unticked children of "Chain-data and node trust cannot cause leaf reuse".

**Items audited** (aviation-style readback):
- A (Orphan replay and practically-dead release): **the argument closes at the leaf level.**
  - No practically-dead release path exists. Every way an input leaves the frozen state was enumerated: only consensus expiry (`e + 128` on the synced tip) releases.
  - A rebuild over bound inputs is refused (`COIN_FROZEN` / `AlreadyBoundToOther`).
  - Replay reconstructs the exact bound digest and only calls `resign`.
  - Residual: replay is operator-triggered only (the `rebroadcast` RPC). There is no automatic replay on orphan detection, which the spec's "MUST replay" asks for. This costs liveness, not leaf safety. Not filed (see Ambiguities).
- B (Confirmation gating of spendable coins): **the argument closes.**
  - Every planner that feeds `PreparedSpend::sign` / `::recovery` applies `Coin::confirmed(tip, D=6)`, with `max(maturity, D)` for coinbase, against the tracker-scanned tip.
  - Floating change is visible only once mined.
  - Placement slots are not in the digest, so a reorg of the coinbase maturation block cannot force a rebuild.
- C (Node responses are interpreted restrictively): **the argument closes.**
  - Every `ChainClient` read was mapped. Failures and missing or mistyped fields throw, or map to `false`/`unknown`/`-1`/`UINT64_MAX`, and every caller refuses on those values.
  - Node error strings and node-labelled txids steer only status display and the cached-wire prune. They never release inputs or unbind.
  - Residual is the documented node-trust model (a node that lies consistently). That is already covered by filed issues and `restore-trust-model.md`.
- D (Consensus parameters are pinned locally): **the argument closes.**
  - Locally pinned: coinbase maturity (from the local `--chain`), the security-fee table, the halving interval, the base-fee growth denominator, the expiry delta, D, the network id and the fork schedule. They match the node's consensus constants for all three networks.
  - The only node-supplied construction input is the tip base fee. It is bounded by `BASE_FEE_MAX` and used only as a fee ceiling.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified** (argued in this run; candidates for their own labels):
- Inside A: `A1 No release on absence or on unburied conflict — the only input-release paths are consensus-expiry based` — holds. All seven mutation sites of `used_coins`, `pending_spends` and the binding reservation were enumerated.
- Inside A: `A2 An orphaned bound transaction is never rebuilt` — holds (`guard_inputs_unused`, `AlreadyBoundToOther` mapping, payment-ID lookup).
- Inside A: `A3 Replay is byte-identical to the bound digest` — holds (`reconstruct_wire` digest equality plus `resign`; cached wire checked for txid equal to file stem, domain applicability, signature validity and expiry).
- Inside A: `A4 Orphan replay happens without operator action` — **does not hold** (manual `rebroadcast` only). Liveness or conformance only; not filed.
- Inside A: `A5 Replay survives re-placement of an input coin after a reorg` — reconstruction requires the stored slot, so it fails if the funding coin is re-placed. The cached wire still exists; the unsigned index is stale. Liveness only; not filed.
- Inside B: `B1 Every signing planner gates on D` — holds. The planners are `plan_tx` (pool and coin control), `unattended_pool` (bridge, consolidation, twin sweep), `select_sweep` (sweepowner, recovery quote) and `sign_recovery_leaf`.
- Inside B: `B2 Coinbase requires max(maturity, D) and a known placement slot` — holds.
- Inside B: `B3 Floating change is unspendable until mined` — holds, because the tracker ingests only block bodies.
- Inside B: `B4 Depth is measured against the wallet's own linked scan, not a node-claimed tip` — holds.
- Inside B: `B5 Unsigned placement means reorg of a shallower placement block never invalidates a signed spend` — holds (`TxidWithDomain` folds commitments only; `AssignPlacement` re-places inputs).
- Inside C: `C1 Per-RPC failure mapping` — holds (table below).
- Inside C: `C2 Partial (deadline- or chunk-limited) scans fail closed` — holds (`WALLET_SYNCING`).
- Inside C: `C3 Mempool reads are all-or-nothing` — holds.
- Inside C: `C4 A missing or invalid leaf index blocks signing` — holds.
- Inside C: `C5 Node error strings and node-labelled txids reach only status and wire-cache decisions` — holds.
- Inside C: `C6 Omitted optional fields default safely` — holds (`time`/`mediantime` are unused; an absent `pruneheight` means unpruned, which matches this node's RPC).
- Inside D: `D1 Coinbase maturity` — holds.
- Inside D: `D2 Fee schedule` — holds.
- Inside D: `D3 Network identity` — holds.
- Inside D: `D4 Fork schedule` — holds.
- Inside D: `D5 The mutable maturity global is written only at startup` — holds.

**Context loaded**:
- Docs: `docs/AUDIT-PROCESS.md` (first half), `AUDIT-GUIDE.md`, `AVOIDING-FALSE-POSITIVES.md` (first section and headings), `SECURITY-ISSUE-TEMPLATE.md`, `context/specie/TARGET.md`.
- `security-properties.md`: the property paragraph, scope, adversary, and lines 95–125.
- `failure-modes.md`:
  - 3–12 (rebuild after expiry);
  - 84–98 (coinbase maturity, coin tracking, confirmation inference);
  - 266–306 (chain data, restrictive reads, node-controlled tip and status, consensus parameters, the reorg, eviction and expiry block, the replay block, coinbase off-by-one).
- `spec-statements.md`:
  - `#ws-wr-bind-a/b/c`, `#ws-wr-bind-orphan-replay-practically-dead`, `#ws-wr-confirm`, `#ws-wr-rbf` (floating change, fee ceiling);
  - the signer interface (line 171), scenario 12, scenario 14;
  - the restore trust-model passages (lines 1157–1170).
- Earlier run used as research only: `2026-12-20-restore-seed-detect-and-chain-floor-freshness-reorg.md` (item D there is the sibling expiry-classification argument; its conclusions were re-derived where used).
- Code (wallet):
  - `walletd/src/real_chain_client.{hpp,cpp}` (full), `core/include/specie/wallet/chain_client.h` (full), `coin.h` (full), `coin_tracker.h` (full), `core/src/coin_tracker.cpp` (full);
  - `walletd/src/wallet_spend.cpp` (full), `wallet_coins.cpp` (full) and `.hpp` (release helpers), `wallet_replay.cpp` (full);
  - `wallet_payment_plan.cpp` (`required_base_fee`, `resolve_selection`, `plan_tx`), `wallet_payments.cpp` (`classify_payment`, `observe_payment`, `outbound_payment_statuses`, `guard_duplicate_invoice`);
  - `wallet_scan.cpp` (`sync_logged`, `require_wallet_tip_floor`, `current_tip`, `wallet_network_issue`), `wallet_rpc_context.cpp` (`wallet_sync_tick`), `wallet_rpc_history.cpp` (`rebroadcast`), `wallet_rpc_sweeps.cpp` (sweep, consolidation, sweepowner pools), `wallet_bridge_plan.cpp` (pool), `wallet_rpc_recovery_preview.cpp` (quote preconditions), `wallet_rpc_receive.cpp` (rotation), `wallet_rpc_balances.cpp` (status);
  - `wallet_restore.cpp` (tail), `wallet_signer_setup.cpp` (freshness and floor providers), `wallet_vault_store.cpp` / `wallet_recovery_markers.cpp` (`current_tip` users), `handoff_replay.cpp` (settled precondition), `wallet_commitment_store.cpp` (`read_set`), `wallet_unlock.cpp` (failure clear), `node_tx.cpp` (full), `main.cpp` (network, maturity and min_peers setup);
  - `core/include/specie/wallet/{consts.h, fee_model.h, recovery_scan.h}`, `core/src/{binding.cpp (has_input_reservation), binding_sign.cpp (validate_replay), binding_merge.cpp, binding_store.cpp (ReplayBlob::deserialize), sweep.cpp (select_sweep), recovery_sign.cpp (input checks)}`.
- Code (node, as the reference for pinned values):
  - `node/src/consensus/consensus_constants.h`, `node/consensus/ledger.hpp` (fee schedule), `node/consensus/ring.hpp`, `node/src/chainstate/chainparams.{hpp,cpp}` (per-network `nCoinbaseMaturity`);
  - `node/src/tx/transaction.cpp` (`TxidWithDomain`, `Txid`), `node/src/chainstate/block_transition.cpp` (`BuildBlockOps`, `AssignPlacement`), `node/src/rpc/node_rpc.cpp` (getblockchaininfo `pruned`), `node/consensus/signing_domain.hpp` (`fork_schedule_of`, `fork_id_at`).

## Argument summary

### A — Orphan replay and practically-dead release

**Claim (strongest reading).** The adversary controls the node: block contents, reorgs, mempool contents, tip and error strings. For any bound transaction T over inputs I:
- (A1) no input in I becomes selectable for a new fresh-leaf spend while T can still confirm. In particular, no input is released because T is absent from the chain or mempool, or because of a conflicting block not yet buried at D. The only early release the spec allows is "practically dead after a specific conflicting block buried ≥ D"; otherwise release waits for the consensus-expiry case (c).
- (A2) T is never rebuilt over I under a bound leaf.
- (A3) re-emission of T is byte-identical to the bound digest.

**Steps.**
1. **Enumerating release sites** (A1). I located every site that can make a once-signed input selectable again. Selection requires the input to clear all of:
   - `w.used_coins` (persisted, MAC'd `used.dat`);
   - `w.pending_spends`;
   - `coin_bound_in_replay` → `BindOnceSigner::has_input_reservation(c, settled_expiry_height(highwater.last_scanned_height))` (`binding.cpp:36-46`);
   - `coin_committed` / `exclude_pending` (`wallet_coins.cpp:94-158`) and `guard_inputs_unused` at sign (`wallet_spend.cpp:93-100`).

   The mutation sites are:
   - (i) `release_expired_freezes` (`wallet_coins.cpp:169-221`). It releases only when the **maximum** signed `expiry_height` over every binding covering the commitment is ≤ `tip − 128`. Any zero expiry, or a conflicted owner, makes the coin unprovable. It also requires `live_count(c) > 0`.
   - (ii) `pending_spends.erase` when the tracker sees the coin spent (`wallet_scan.cpp:229-232`). A spent coin is not selectable, and after a reorg un-spends it, `used_coins` plus the binding reservation still hold it.
   - (iii) `used_coins.clear()` on unlock failure (`wallet_unlock.cpp:190`). The wallet is locked at that point, and `load_used` re-reads the file on the next unlock (`wallet_signer_setup.cpp:164`).
   - (iv) The restore wipe (`wallet_restore.cpp:242`). This is under the restore gates audited elsewhere.
   - (v) `read_set` on an absent `used.dat` returns empty (`wallet_commitment_store.cpp:34-35`). The binding reservation, an independent source, still covers every bound input.
   - (vi) The binding reservation itself only ever ages out by expiry (`has_input_reservation`).
   - (vii) The recovery signer uses the same reservation with `tip − 128` (`recovery_sign.cpp:163,176-177`).

   No site consults mempool presence, chain absence, a conflicting spend or a node status. **Practically-dead release is not implemented**, which is conservative and permitted, since the spec says MAY. A1 therefore holds trivially for the "never on mere absence" clause.
2. **What `e` is anchored to.**
   - `ReplayBlob.expiry_height` is the signed field. `validate_replay` round-trips it at bind (`binding_sign.cpp:13-19`), and replay reconstruction requires `digest(tx) == binding.dig` with `tx.expiry_height = rb.expiry_height` (`wallet_replay.cpp:131-172`).
   - Bindings come only from MAC'd `bindings.dat` or the AEAD vault.
   - The release clock `tip` is the tracker's scanned height (the `sync_logged` return), and the reservation guard uses the persisted, monotone `highwater.last_scanned_height`.
   - Both clocks belong to the node. That is the documented limitation (`restore-trust-model.md`: "the cool-down clock belongs to the node").
   - An early release by a lying node gives a double-spend race under a **fresh** leaf (`next_leaf_for` > every bound leaf), not leaf reuse.
   - A fake-advanced `highwater.last_scanned_height` cannot be exploited against an honest node later: `require_wallet_tip_floor` refuses signing (`NODE_REGRESSED`) until the real chain passes that height. By then `e + 128` has also truly passed.
3. **A2: no rebuild.**
   - `PreparedSpend::sign` → `guard_inputs_unused` throws `COIN_FROZEN` for any input in `used_coins` or reserved by a binding.
   - `bind_and_sign` / `bind_inputs` refuse a bound path with a different digest. walletd maps `AlreadyBoundToOther` to `COIN_FROZEN` with "Use rebroadcast" (`wallet_spend.cpp:153-171`).
   - Payment-ID retries return the recorded binding.
   - No `bumpfee`/RBF entry exists.
4. **A3: identical replay** (`replay_payments`, `wallet_replay.cpp:228-326`).
   - From the journal: `reconstruct_wire` uses the stored version, fee, expiry, network, fork and outputs. It recomputes the floating last output from the inputs, requires `got == binding.dig`, and obtains signatures only via `resign(path)`, which regenerates the bound signature.
   - From the cache: a cached wire must satisfy `check_replay_wire(wire, net, tip+1)`. Its txid must equal the file stem (`applicable`), its signatures must verify, and `tip < expiry`. Otherwise it is not broadcast.
   - `included`/`settled` come from the tracker's active branch. A disconnect removes the created coins and un-spends inputs, so an orphaned T reads as not included.
5. **Node error strings** (`classify_replay`).
   - Outcomes map only to a status string and `prune_wire` (Confirmed, Abandoned). Neither touches `used_coins`, bindings or the reservation.
   - Pruning a cache entry does not remove replay ability for an unlocked wallet, which reconstructs from the binding.
6. **Gaps.**
   - (A4) There is no automatic orphan replay. `rebroadcast` is the only caller of `replay_payments` (`wallet_rpc_history.cpp:302`). The spec says the wallet "MUST replay the identical signed transaction". The code does not violate the leaf property: the inputs stay frozen until `e + 128` and are then re-spent under a fresh leaf.
   - (A5) `resolve_replay_inputs` requires `coin.slot == binding.input_slots[i]` (`wallet_replay.cpp:100-106`). The slot is not in the digest (see B5), and the producer re-places inputs (`AssignPlacement`). So after a reorg that re-mines the funding coin at another slot, reconstruction fails and the cached wire carries a stale, unsigned index. That is liveness only.
   - Not filed: neither is reachable as leaf reuse or stranding.

**Scenarios to confirm.**
- Mock chain: bind T over coin c with expiry e. Disconnect the block that includes T and keep c live. Call `send` selecting c: expect `COIN_FROZEN`. Call `rebroadcast`: expect "resent" with bytes equal to the original wire. Advance to `e + 127`: c is still frozen. At `e + 128`: c is released, and a new `send` signs at `next_leaf_for` > the bound leaf.
- Mock chain whose `sendrawtransaction` returns `tx-structure`: expect status "abandoned", the wire pruned, and `used_coins` unchanged.

### B — Confirmation gating of spendable coins

**Claim.** No signing path signs a spend of a coin, whether ordinary, twin, bridge-release, floating change or coinbase, unless the coin's creating block is at least D = 6 below the wallet's scanned tip. Coinbase additionally needs `max(coinbase_maturity, D)` and a placement slot. Therefore no reorg shallower than D removes an input of a signed spend, and no reorg of a shallower block changes a signed field.

**Steps.**
1. **The predicate.**
   - `Coin::confirmed(tip, d)` is `tip ≥ height && tip − height ≥ need`, with `need = coinbase ? max(g_coinbase_maturity, d) : d` (`coin.h`). It is overflow-safe in depth form.
   - `CONFIRM_DEPTH_D = 6` is pinned (`consts.h:27`). `tip − height ≥ 6` means 7 confirmations, which meets "buried at least D blocks deep".
2. **The tip.** Every planner receives `tip = sync_logged(w)`, which is `CoinTracker::sync`'s scanned height built only from `get_linked_block`-linked blocks.
   - It is never the node's claimed count. A partial scan gives a lower tip, which is conservative.
   - `PreparedSpend::sign` then requires `highwater.last_scanned_height ≥ node tip` (`WALLET_SYNCING`).
   - The recovery quote requires `tracker.last_scanned() == node tip`.
3. **Coverage of signing entry points.** Callers of `PreparedSpend::sign` / `::recovery`:
   - `send`/`buildtx` → `plan_tx`: pool = `tracker->spendable(tip)` (all-twins-confirmed rule, `coin_tracker.cpp:297-312`). Coin control goes through `resolve_selection`, which checks twin readiness, coinbase maturity and `confirmed` per instance (`wallet_payment_plan.cpp:89-98`).
   - `bridgelock` → `plan_bridge_lock` → `unattended_pool` → `spendable`.
   - Consolidation → `unattended_pool`.
   - Background twin sweep → `unattended_pool`, then `select_sweep`.
   - `sweepowner` → `select_sweep`, which skips any group with an unconfirmed member (`sweep.cpp:74`).
   - The recovery review → quote eligibility `confirmed(tip, D)` (`wallet_rpc_recovery_preview.cpp:118`), re-checked inside `sign_recovery_leaf` (`recovery_sign.cpp:169`).
   - No other caller exists (grep of `PreparedSpend::sign|recovery|sign_tx(`).
4. **Coinbase.**
   - The slot is assigned only when the tracker ingests block `created + g_coinbase_maturity` (`coin_tracker.cpp:71-84`). `guard_complete_inputs` / `placement_slot()` refuse slotless inputs.
   - The node inserts matured coinbase coins at `created + nCoinbaseMaturity` (`block_transition.cpp:95-99`), with maturity 128 (main and test) or 8 (regtest) (`chainparams.hpp:57`, `chainparams.cpp:214`). The wallet uses the same values (D1).
   - Signing at `tip = created + 128` targets inclusion at ≥ `created + 129`, so there is no early-by-one.
5. **Floating change.**
   - The last output's digest contribution is `H(DOM_LAST_OUTPUT, owner, salt)`, which omits the amount (`transaction.cpp` `TxidWithDomain`). The amount is fixed at inclusion.
   - The tracker learns coins only from block bodies (`process_block`), never the mempool, and the change coin then faces the same D gate. This satisfies `#ws-wr-rbf`'s "MUST NOT be spent … until confirmed".
6. **Reorg cannot force a rebuild (B5).**
   - Input placement `in.index` is serialized on the wire but is **not** folded into the digest. `TxidWithDomain` folds the struct word, the input and output commitments and the v2 fields.
   - Block producers re-place inputs (`AssignPlacement`).
   - So a reorg of the coinbase maturation block, which is 0 deep at first spendability, or any re-placement, does not invalidate signed bytes.
   - A reorg deeper than D that removes an input puts T in case (b): it stays frozen with no rebuild (A).
7. **Gaps.** None in the gate. Liveness side notes:
   - D is not configurable upward for high values (the spec says SHOULD). Not filed.
   - A lying node can fabricate a 6-deep coin, but that only burns a leaf on an unincludable spend. That is node-trust and not reuse.

**Test to confirm.** Mock chain with a coin at height h:
1. At tracker tip `h + 5`: `send` gives `INSUFFICIENT_FUNDS`, and coin control gives `COIN_NOT_SPENDABLE: waiting for confirmations`.
2. At `h + 6`: the send signs.
3. Coinbase at h with `matured_slots` served at `h + 128`: at tip `h + 127` the coin is refused; at `h + 128` it signs.
4. A coinbase with the matured block omitted (no slot): `INPUT_SLOT_REQUIRED`.

### C — Node responses are interpreted restrictively

**Claim.** For every node read (and the indexer, which walletd never reads — the grep for indexer or electrum in walletd, core and src-tauri is empty), each of these is read as "unknown", and every consumer then refuses or does nothing:
- an unavailable or failed read;
- a truncated or partial read;
- a missing or mistyped field;
- a node-chosen status or string.

Such a value is never read as empty, synced, expired, replaced or released.

**Per-RPC mapping** (`real_chain_client.cpp` → consumers):

| Read | On failure or omission | Consumers and their effect |
|---|---|---|
| `getblockcount` | `getInt` throws; a negative or overflowing height throws | `sync` throws → no release, no checkpoint. `require_sign_freshness` throws. `current_tip` → −1, which leads to: freshness callback false; quarantine guard refuses (`wallet_coins.cpp:223-236`); restore sets `provenance_unknown` (`wallet_restore.cpp:320-331`); vault checkpoint not advanced (`wallet_vault_store.cpp:231-236`). |
| `getblockchaininfo` and `getconnectioncount` (sync) | Any missing field or exception → `false` | `NODE_NOT_SYNCED` refusals (sign, receive rotation, recovery, handoff, disaster restore) |
| `node_status` | `known=false` unless every field is present and typed | `wallet_network_issue` → `NODE_CHAIN_UNKNOWN`/`MISMATCH` refusal. `rebroadcast` refuses. `observe_payment` → "recorded". |
| `pruneheight` | A failed read → `UINT64_MAX` (refuse). Absent → 0. | Absent means unpruned, which matches this node: getblockchaininfo always emits `pruned:false` and never a `pruneheight` (`node_rpc.cpp:1794`). Scanning also fetches every block body, so a pruned node fails the scan anyway. |
| `getblock` | Identity, height, raw length, payload root and tx count are all checked, else it throws | A partial body cannot pass the payload-root check. A failed signature deserialize leaves `leaf_index` unset → `unindexed_spends_` → the floor provider throws (C4). `time`/`mediantime` default to 0 and are unused. |
| `getrawmempool` / `getrawtransaction` | `read_mempool` throws on any missing, duplicate, mismatched or input-less entry | `recovery_mempool` → `MEMPOOL_UNAVAILABLE` refusal. `mempool_ids` → `nullopt` → "pending"/"recorded" (status only). |
| `getblockheader` (base fee) | A missing field or hash mismatch throws; a value above `BASE_FEE_MAX` throws | `BASE_FEE_UNAVAILABLE` refusal before pricing |
| `getcoin` | `live` missing throws | Invoice duplicate guard (refusal direction) and invoice display only |
| `sendrawtransaction` error string | Exception message | `classify_replay` → status and `prune_wire` only. In `PreparedSpend::broadcast` the inputs are already in `used_coins` and the binding, so an error leaves them frozen. |

**Steps beyond the table.**
1. **Partial scans (C2).** `sync` is bounded by `SYNC_CHUNK_BLOCKS` and a deadline and returns a lower height. The sign gate needs checkpoint ≥ node tip, so a partial scan is refused, not treated as complete.
2. **Mid-ingestion exceptions.**
   - `matured_slots.at(coin.vout)` can throw at the top of `process_block`. The only prior mutation is an idempotent slot assignment.
   - The block is retried. A persistent failure wedges sync, which fails closed (`WALLET_SYNCING`).
   - Malformed **outputs** are skipped (`try_commit_of`), but leaf evidence comes from **inputs**, whose malformed openings throw in `get_block`. So no leaf observation can be dropped by the skip policy.
3. **Node-chosen statuses (C5).**
   - Block-transaction txids are taken from the verbose `tx` array (`need_word(ids[i], tx.txid)`), not recomputed from the verified body. They drive `included`/`settled` (replay status, `prune_wire`), `PaymentObservations` ("settled"/"confirming"), `handoff_replay`'s "verified settlement" precondition for slotless bindings, and `distinct_spend_txids_for`.
   - None of these releases inputs, changes bindings or lowers a floor.
   - Recomputing the txid would not stop a lying node, which can embed the real signed T in a fabricated, linked block (headers are not PoW-checked). Noted, not filed.
4. **Node regression.** If the node reports a shorter chain, the tracker disconnects blocks, and `release_expired_freezes` runs with the lower tip, which is conservative. `require_wallet_tip_floor` refuses signing.
5. **Gaps.** Only the documented lying-node model remains: consistent lies about tip, sync and contents. It is covered by `restore-trust-model.md` and the existing issues `node-fabricated-spend-permanently-raises-leaf-floor` and `node-reported-mempool-band3-leaves-permanently-consume-disaster-band`.

**Tests to confirm.** Use these fault injections against `RealChainClient`'s pure helpers (they are exposed for exactly this):
- `node_status_from_info` with `chain` missing → `known=false`.
- `read_mempool` with one lookup returning `{}` → throw.
- `base_fee_from_header` with `basefee = 2^32` → throw.
- `verify_block_identity` with height off by one → throw.

End to end: inject a `getblock` whose input signature bytes do not deserialize. Expect "Missing or invalid leaf_index … Rescan before signing" from `send`.

### D — Consensus parameters are pinned locally

**Claim.** The parameters that construction and release depend on come from constants compiled into the wallet and selected by the operator's local `--chain`, and equal the node's consensus values. The node supplies none of them. Those parameters are:
- coinbase maturity;
- the fee schedule (security-fee table, halving interval, base-fee growth denominator, size constants);
- the expiry delta, D and the release margin;
- the network id;
- the fork schedule.

**Steps.**
1. **D1 coinbase maturity.**
   - `g_coinbase_maturity` is written only in `main.cpp:314-315` (regtest 8, else `COINBASE_MATURITY_BLOCKS` = 128). A grep found no other writer.
   - The node values are main 128, test 128 (default), regtest 8, with the invariant maturity = 2^ringDepth (`chainparams.cpp:118, 214-215`).
   - `recover()` and `recover_against` receive `g_coinbase_maturity` from walletd.
   - The `consts.h:24` comment says "set from the chain at startup". That is misleading: the value comes from the local network flag, not the node.
2. **D2 fee schedule.**
   - The wallet's `SEC_FEE_BPS_BY_EPOCH`, `SEC_FEE_BPS_TERMINAL`, `HALVING_INTERVAL_BLOCKS` and `BASE_FEE_CHANGE_DENOM` equal the node's values in `consensus_constants.h` / `ledger.hpp`.
   - The size constants are `static_assert`-ed against node wire constants (`node_tx.cpp:28-33`).
   - The security-fee ceiling is evaluated at `tip + EXPIRY_DELTA_BLOCKS`, so the halving step before expiry is covered.
   - The node-supplied base fee is bounded by `BASE_FEE_MAX` and tied to the claimed tip hash (`get_base_fee`). It enters only `fee_max`, a ceiling; the floating change absorbs the difference. A lying low value makes T un-includable (case b, frozen). A high value raises only the ceiling.
3. **D3 network identity.**
   - `w.net` comes from `--chain`. `signing_network_id(net)`, the address HRP, `node_chain_name(net)` and the default `min_peers` all derive from it.
   - The node's reported `chain` string is used only as a refusal criterion (`require_wallet_network`).
   - `node_digest` refuses a non-designated network id. Replay uses the stored pair and refuses a domain that does not apply (`check_replay_wire`).
4. **D4 fork schedule.**
   - `specie_core::fork_schedule_of` / `fork_id_at` is a static compiled table (`signing_domain.hpp:59-102`).
   - `node_digest` refuses a fork id not in the build's schedule.
   - Only the height at which it is evaluated (`tip + 1`) comes from the scanned chain.
5. **Gaps.** None in pinning.
   - Liveness only: a wallet build older than a newly scheduled fork signs with a stale fork id, causing a domain mismatch and a freeze.
   - Not pinned: the genesis hash of the node's chain. Network identity of the node is the node-chosen string. This is moot under the lying-node model, where the node can fabricate any chain.

**Check to confirm.** `consts_test` (the JSON drift guard named in `consts.h`) plus a new assertion that `g_coinbase_maturity == chainparams.nCoinbaseMaturity` for each `ChainType`. Grep-level check: no assignment to `g_coinbase_maturity` outside `main.cpp`.

**Issues filed**: none. The gaps found are liveness-only, already filed, or documented node trust. Related existing issues:
- `/workspace/audits/wallet-onetime-key/issues/plausible/node-fabricated-spend-permanently-raises-leaf-floor.md` (C, unverified block contents)
- `/workspace/audits/wallet-onetime-key/issues/plausible/node-reported-mempool-band3-leaves-permanently-consume-disaster-band.md` (C, mempool `leaf_index` field is node-reported)
- `/workspace/audits/wallet-onetime-key/issues/plausible/tier2-cool-down-shorter-than-mempool-expiry-and-quarantine-not-held.md` (node-clocked cool-down)

**Unanchored findings**: none.

**Out-of-scope observations** (not filed; they do not violate the main property):
- **One block of base-fee growth.** `fee_ceiling_for` reserves only one block of base-fee growth (`fee_model.h:89-96`), while expiry is `tip + 2016`. `#ws-wr-rbf` asks for growth up to `expiry_height` to be accounted for. After a few blocks of base-fee growth the signed T becomes contingently invalid (fee ceiling), and its inputs freeze until `e + 128`. That is liveness and leaf burn, not reuse. It is relevant to the sibling "Signed transaction content is fixed, reproducible and includable".
- **Regtest display mismatch.** `wallet_rpc_balances.cpp:261,305` uses `COINBASE_MATURITY_BLOCKS` (128) instead of `g_coinbase_maturity` for `maturesAt` / `blocks_remaining`. On regtest this diverges from the gate (8). Display only.
- **Zero-input replay blobs.** `ReplayBlob::deserialize` / `validate_replay` accept `n_in == 0`. A zero-input binding would reserve no inputs. It is unreachable from production builders and from authenticated stores.

**Items to add to enumeration lists**:
- **To `security-properties.md`**:
  - Under A: `Orphaned bound transactions are replayed without operator action, or the operator is alerted` (A4). The current code is manual-only.
  - Under A: `Exact replay survives re-placement of input coins (unsigned placement index refreshed without re-signing)` (A5).
  - Under B: `Signed fields depend only on blocks at least as deep as the confirmation gate (placement is unsigned; coinbase maturation-block depth 0 is safe only because of this)`.
- **To `failure-modes.md`**:
  - `Block transaction ids are taken from the node's listing instead of recomputed from the payload-root-verified body, so the node chooses which bound digest reads as included or settled (wire pruning, handoff settlement precondition).`
  - `A signed field depends on a block shallower than the confirmation gate (e.g. coinbase placement assigned at the maturation block, 0 deep at first spendability), so a shallow reorg invalidates a signed spend and invites a rebuild.`
  - `Replay reconstruction keys inputs by a stored placement slot that a reorg can change, so an unexpired orphan cannot be replayed and is left to expiry.`
- **To `code-locations.md`**:
  - `wallet/walletd/src/wallet_payments.cpp` (`classify_payment`, `observe_payment`: node-derived status, consumed by handoff);
  - `wallet/walletd/src/handoff_replay.cpp:136-139` ("settled" precondition);
  - `node/src/chainstate/chainparams.{hpp,cpp}` (`nCoinbaseMaturity` per network, the reference for pinned maturity);
  - `node/src/tx/transaction.cpp` `TxidWithDomain` (placement excluded from the digest);
  - `node/src/chainstate/block_transition.cpp` `AssignPlacement`;
  - `node/src/rpc/node_rpc.cpp:1794` (getblockchaininfo prune fields).
- **To `spec-statements.md`**: the consensus `def:digest` passage (the digest folds commitments, not placement indices) and the consensus coinbase-ring maturity definition (`def:ring`) as the source for `coinbase_maturity_blocks`.

**Missing from targets**: none needed. No compiler is available, so none of the suggested tests were run.

**Ambiguities / uncertainties**:
- **"MUST replay" (A4).** I read it as a safety rule: never rebuild, and re-emit only identically. The code meets that. Under a liveness reading (automatic replay) the code does not conform. That costs at most about 2144 blocks of frozen inputs per orphaned payment. The user should decide whether that warrants an Info conformance issue.
- **Node-clocked release.** Release (A) and depth (B) are measured on the node's chain. A node that fabricates blocks can release inputs early or fake depth. I treated this as the documented single-node trust limitation (`restore-trust-model.md`, `#rt-cannot-close-alone`), since it gives double-spend races under fresh leaves, not reuse. Re-confirm that this framing matches the audit owner's intent for "Chain-data and node trust cannot cause leaf reuse".
