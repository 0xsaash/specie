# Sub-property Audit Run: discovery truncation, preview pinning, payment-ID fingerprint and lookup

**Batch**: four leaves under three parents. Discovery sits under Restore → Owner discovery. Previews sit under Transaction construction → Terms finalized before binding. The payment-ID items sit under Transaction construction → Idempotent payment retry by payment ID. I argued each one directly from code. Parent verdicts were used as orientation only.

**Batch coherence note**: A (discovery scanning) uses code that B/C/D do not touch (`recovery.cpp`, `recovery_scan.h`, `real_chain_client.cpp`, `wallet_scan.cpp`). B/C/D share the `send` path. A was small enough to argue fully, so I did not defer it. The coordinator should still batch A with discovery and allocation items in future.

**Items audited** (aviation readback):
- A (Discovery scans never truncate silently): the argument closes. Every block, mempool and transport read in the discovery chain throws on error, timeout, HTTP non-200 (including 429 rate limits), RPC error, malformed or mismatched data, or an unlinked block. Nothing is caught inside the scan loop, and the throw aborts the scan before any fence, marker or keychain write. The tip is pinned before and re-checked after the scan. Both branches are scanned, and the account set is the single fixed account 0 that walletd ever uses (`#ws-wr-gap-dense-allocation`). No issue filed.
- B (Approved previews pin the entire signed message): gap, filed as `reviewed-preview-pins-omit-signed-fields` (Low).
  - The payment pin `preview_pin_digest` forces `expiry_height = 1`.
  - The bridge-lock pin is only `mint_commitment(chain_id, mint_selector, dest, nonce)`. `a_lock`, `change_to`, inputs, `fee_max` and expiry are not pinned.
  - Leaf-derived salts and nonces are pinned, and they equal the reserved leaf.
  - The recovery-sweep approval does bind the full digest.
- C (Payment-ID request fingerprint is complete): the argument closes. `payment_terms` covers every `send` parameter that affects the transaction (recipient as a decoded root; amount, coins, fee and invoice salt in canonical form; allow_recovery_risk; expected_txid). A changed request is refused by `recorded_payment` (`PAYMENT_ID_CONFLICT`), and the signer backstops this by ID alone (`PAYMENT_ID_RESERVED`). The one deviation from "one current hash" is the legacy-hash fallback. It matches only a byte-identical legacy retry and cannot match a semantically different request. No issue filed.
- D (Payment-ID lookup fails closed on incomplete history): the argument closes, except for one residual already filed elsewhere.
  - Restore: every restore path sets `recovered_height`, `provenance_unknown` or `restore.pending`, so `require_request_history` (send) and `getpaymentstatus` refuse a missing ID.
  - Handoff: the source must have no history gap, and retirement refuses a stale stage.
  - Pruning: bindings are never pruned.
  - Lost or failed storage: `find_request` throws when storage has failed or when two records for one ID conflict.
  - Residual: whole-datadir rollback (existing issue `in-place-datadir-rollback-undetected-with-default-vault`). No new issue.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified** (argued in this run):
- Inside A: `Transport and node-read failures abort the scan` (rpc_call throws on timeout, abort, non-200, JSON error, RPC error; get_block verifies hash, height, payload root, tx count, release gate; mempool read is all-or-nothing). Holds.
- Inside A: `Scan is pinned to one linked tip` (`get_linked_block` parent check, `RESTORE_TIP_CHANGED` before and after, mempool read sandwiched between the two tip checks). Holds for restore. The routine rescan (`is_restore=false`) only compares `get_block_hash(tip)`, which is benign because nothing restore-critical is committed.
- Inside A: `Account and branch coverage` (both branches; account fixed to 0 in walletd `main.cpp:100,362`; the disaster path additionally probes the installation-record accounts for the destination check). Holds per spec.
- Inside A: `Stop rule equals spec gap limit 1 with touched = received ∪ ever-signed (blocks + mempool spends)`. Holds. Mempool-only receipts do not count, matching `#ws-wr-gap-touched` "during seed-only restore, the predicate reduces to ever-received".
- Inside B: `Payment pin covers every digest field except expiry`. Gap (expiry); filed.
- Inside B: `Bridge pin covers every signed field`. Gap; filed.
- Inside B: `Salts/nonce in the pin come from the leaf that bind_inputs reserves`. Holds (no state mutation between plan and `bind_inputs`; `refresh_signing_replicas` and `sync_logged` run before planning in both `send` and `bridgelock`). The invariant is undocumented, and nothing in the code asserts it.
- Inside B: `Recovery-sweep approval binds the full digest`. Holds (`review_terms` = digest ‖ tip ‖ slots/amounts/commitments ‖ output amounts; checked in `sign_recovery_leaf`).
- Inside C: `Every send parameter is in the fingerprint`. Holds.
- Inside C: `Canonicalization cannot merge two different requests`. Holds.
- Inside C: `Legacy-hash fallback cannot match a changed request`. Holds.
- Inside C: `Payment-ID namespace cannot collide with recovery-batch request IDs`. Holds: IDs are at most 128 bytes, while the recovery scope string is "Specie recovery batch\n" plus two bech32m addresses plus a 64-character quote ID, which is longer than 128 bytes.
- Inside D: `Absent vs incomplete distinguished after restore`. Holds.
- Inside D: `Handoff transfers complete ID history`. Holds.
- Inside D: `No binding pruning`. Holds.
- Inside D: `Storage-failure and duplicate-ID lookups throw`. Holds.
- Inside D: `Whole-datadir or single-file rollback of bindings.dat`. Open via an existing issue.

**Context loaded**:
- Code:
  - `wallet/core/src/recovery.cpp`
  - `wallet/core/include/specie/wallet/{recovery.h, recovery_scan.h, chain_client.h, recovery_approval.h}`
  - `wallet/walletd/src/real_chain_client.cpp`, `node_rpc_transport.cpp`, `wallet_scan.cpp`/`.hpp`
  - `wallet_disaster_restore.cpp` 1-140
  - `wallet_restore.cpp` 220-339, `wallet_rpc_session.cpp` 150-200 (rescan)
  - `core/src/key_manager.cpp` (change allocation, `adopt_recovered`, `recover_against`)
  - `core/src/coin_tracker.cpp` 150-320
  - `handoff_activation.cpp` 55-200
  - `wallet_payment_plan.cpp`, `wallet_rpc_payment.cpp`, `wallet_bridge_plan.cpp`, `wallet_rpc_bridge.cpp`
  - `wallet_rpc_recovery_preview.cpp`, `wallet_rpc_recovery_review.cpp`, `core/src/recovery_sign.cpp`
  - `wallet_request.cpp`/`.hpp`, `core/src/binding.cpp` 1-80, `binding_sign.cpp` 50-135, `binding_store.cpp` 395-460, `binding_merge.cpp`
  - `wallet_recovery_markers.cpp` 1-380, `wallet_rpc_history.cpp` (getpaymentstatus), `wallet_signer_setup.cpp` 61-78 and 170-300, `wallet_vault_store.cpp` 60-230, `wallet_spend.cpp` 21-61 and 102-192
  - `handoff_state.cpp` 140-175, `handoff_stage.cpp` 95-160, `handoff_retirement.cpp`
  - `tx_builder.cpp` (change always present), `fee_model.h`, `consts.h`, `node/src/ledger/wallet_abi_shim.cpp` 85-107 (`specie_mint_commitment`)
  - UI `screens/Bridge.tsx`, `rpc/client.ts` (bridge pin use)
- Spec statements: `#ws-historical-owner-index`, `#ws-wr-gap-touched`, `#ws-wr-gap-dense-allocation`, the recovery-scan conformance statement (line 417), `#ws-query-privacy-scan-to-untouched` ("MUST still scan to the first untouched index if servers rate-limit"), the operator-guide payment-ID statements (lines 795, 799, 1183, 1285), and the disaster-destination account probe (line 1235).
- Failure modes: line 7 (partial preview pin), line 262 (non-dense allocation), and the "Owner discovery misses…" section.
- Prior research (consulted, not relied on): runs `2026-12-20-tx-terms-payment-id-replay-reservation`, `2026-12-20-restore-rollback-quarantine-discovery-children`, `2026-12-20-1445`, `2026-12-20-bind-once-emission-edge`.

## Argument summary

### A. Discovery scans never truncate silently

**Claim (strongest reading).** The adversary class is an honest but faulty or rate-limiting node, or any transport fault. (A lying node is the chain-trust parent's concern.) Every discovery scan that the wallet uses to adopt addresses, fences or restore markers must meet four conditions:
- it covers both branches of every account the wallet signs with;
- it derives indices consecutively from 0 to the first untouched index;
- it uses complete block and mempool history to a single pinned tip;
- any read failure aborts the scan, rather than letting a shorter result be committed as complete.

**Steps.**
1. *Discovery entry points.* There are three callers of `recover()`:
   - `scan_wallet` → `KeyManager::recover_against` (`key_manager.cpp:276-281`), used by `rescan` (`wallet_rpc_session.cpp:181`) and by the reclaim path of `restore_from_mnemonic` (`wallet_restore.cpp:302`);
   - the disaster path `prepare_at_tip` (`wallet_disaster_restore.cpp:60-89`);
   - handoff activation, which does not discover. It installs transferred roots and uses `ScanRecoveryView` only for floors, refusing `HANDOFF_STATE_INCOMPLETE` if a transferred address has an unindexed spend (`handoff_activation.cpp:90-96`).
2. *Transport fails closed.* `RealChainClient::rpc_call` (`node_rpc_transport.cpp:139-182`) throws in all of these cases:
   - abort or shutdown;
   - a missing cookie;
   - the total deadline expiring;
   - HTTP 401 or any non-200 status, which covers 429/503 rate limiting;
   - malformed JSON;
   - a non-null `error`.

   A missing `result` gives a null UniValue, and the typed getters (`getInt`, `get_str`) on it throw. The code never retries and never returns a partial result.
3. *Block reads fail closed.* `get_block(h)` (`real_chain_client.cpp:271-370`) runs these checks:
   - it requires the served `hash` to equal `getblockhash(h)` and the height to match (`verify_block_identity`);
   - it re-parses the raw block, checks the header hash and length, and checks the payload root against the body;
   - it checks the tx count;
   - it validates every input opening and every release (`CheckRelease`).

   Any mismatch throws. A pruned block makes `getblock` return an RPC error, which also throws. `get_linked_block` additionally refuses a block whose `prev_hash` is not the previous scanned hash (`chain_client.h:66-71`), so a reorg during the scan aborts it.
4. *Mempool read is all-or-nothing.* `read_mempool` throws on a non-array, a duplicate txid, or any missing or mismatched `getrawtransaction` (including a transaction evicted between the two calls). `recovery_mempool` rewraps that as `MEMPOOL_UNAVAILABLE` (`recovery_scan.h:28-34`). An input without `leaf_index` is recorded as `spent_without_leaf_`. That makes the address touched (`ever_signed`) and, on restore, triggers `RESTORE_UNFENCED` (`wallet_scan.cpp:106-113`).
5. *The scan loop has no catch.* The `ScanRecoveryView` constructor (`recovery_scan.h:47-115`) runs every block from 0 to `count-1` and then the mempool, with no try/catch. `recover()` (`recovery.cpp:89-153`) has no try/catch either. Every exception reaches `scan_wallet`'s caller before `apply_wallet_scan` writes anything. The only catch in `scan_wallet`, for `RecoveryDestinationOwned`, re-throws after recording the owned destination.
6. *Tip pinning.* For a restore, `synced_recovery_tip` requires `node_network_synced` and the correct network, refuses `count == 0`, and records the tip hash before the scan (`wallet_scan.cpp:62-75`). The view's tip hash must equal it (`:80-81`). After the tracker's own full `rescan_through` (`coin_tracker.cpp:203-207`, no deadline), it is read again and must equal the view's tip and the tracker's hash at that tip (`:152-155`). A block arriving between the block scan and the mempool read is therefore caught. `NODE_BEHIND` refuses a tip below the saved checkpoint (`:156-157`). The disaster path re-checks `get_block_count() == tip+1` and the tip hash (`wallet_disaster_restore.cpp:74-77`). It also requires `node_prune_height() == 0`, which returns `UINT64_MAX` when the read fails.
7. *Stop rule and coverage.*
   - `recover()` loops over `account ∈ accounts`, `change ∈ {0,1}`, and `index` from 0 while `gap < gap_limit`, with `GAP_LIMIT = 1` (`consts.h:37`). This matches `kdf.gap_limit` and `#ws-wr-gap-dense-allocation`.
   - touched = `!received_by.empty() || ever_signed`. Received counts block outputs and bridge releases, spent or not. Ever-signed counts block and mempool input leaves plus leaf-less spends. This is a superset of the seed-only predicate, as `#ws-wr-gap-touched` requires.
   - Accounts: walletd fixes `account = 0` (`main.cpp:100,362`; no CLI or RPC sets it), and the spec puts account discovery out of scope.
8. *Addresses allocated beyond the gap stay watched.* `apply_wallet_scan` watches `km->all_roots()` as well as the touched roots, and reads recovery leaves for every allocated root (`wallet_scan.cpp:147-152,169-172`). A routine rescan therefore cannot drop a locally known address that sits past the first gap.

**Failure-mode cross-check.**
- "Allocation is not dense" (line 262): change allocation advances only when the active change tree reaches `SWEEP_LEAF_BEGIN`, or to highest touched + 1 after recovery (`key_manager.cpp:197-216,296-302`). Neither leaves a hole. The receive-rotation hole is the already-filed `receive-rotation-gap-hides-address-from-restore-and-reallocation-skips-history-rescan`.
- Rate limiting (`#ws-query-privacy-scan-to-untouched`): the wallet makes about three RPCs per block and has no retry or backoff. A persistently rate-limiting node makes restore fail, never truncate. The spec says "MUST still scan to the first untouched index", which the wallet satisfies in the fail-closed sense. The cost is liveness only.

**Tests that would confirm.**
- (i) A fault-injecting ChainClient that throws on `get_block(h)` for one h, and separately returns HTTP 429 from `rpc_call`. Assert that `rescan restore=true` throws, that `recovered.marker`, `fence.applied`, highwater and the keychain are unchanged, and that `restore_fence_applied` stays false.
- (ii) Mine a block between the view's mempool read and `apply_wallet_scan`. Expect `RESTORE_TIP_CHANGED`.
- (iii) Evict one mempool tx between `getrawmempool` and `getrawtransaction`. Expect `MEMPOOL_UNAVAILABLE`.

### B. Approved previews pin the entire signed message

**Claim.** For every reviewed or pinned preview the wallet offers (payment `buildtx`/`send expected_txid`, bridge-lock `preview`/`expected_mint_commitment`, recovery quote/approval):
- the pin value is a function of the complete signed digest, including expiry and leaf-derived salts and nonces;
- the leaf those values came from is the leaf `bind_inputs` reserves;
- any re-plan that changes a signed field is refused before binding.

**Steps.**
1. *Payment.* `tx_preview` returns `preview_pin_digest(tx)`, and `send` recomputes the same function after `plan_tx` and refuses a mismatch with `TX_PREVIEW_MISMATCH` (`wallet_rpc_payment.cpp:86,271-281`).
   - `preview_pin_digest` = `w.digest(tx with expiry_height=1)` (`wallet_payment_plan.cpp:259-263`). `w.digest` is the consensus `Txid` under the stamped (network, fork), so it covers:
     - inputs;
     - outputs, with the last one taken by owner and salt;
     - `fee_max`;
     - the domain;
     - the recipient salt (invoice or leaf-derived) and the change salt (leaf-derived; change is always present, `tx_builder.cpp:83-95`).
   - It does not cover expiry. **Gap.**
2. *Salts are tied to the reserved leaf.* `plan_tx` derives salts from `next_leaf_for(first input address)` (`wallet_payment_plan.cpp:194-207`). Between `plan_tx` and `bind_inputs` → `next_leaf_for` (`binding_sign.cpp:83-89`), `send` runs only:
   - the pin comparison;
   - `guard_*` reads;
   - `require_sign_freshness`, which only reads, apart from node calls (`wallet_spend.cpp:21-61`);
   - `commit_change`, which writes the keychain but no leaf state.

   `refresh_signing_replicas` and `sync_logged`, which can raise floors or adopt bindings, both run before `plan_tx` (`wallet_rpc_payment.cpp:258-266`). All of this runs under one `RpcTrace` hold of `g_wallet_mtx`. So the pinned salts come from the reserved leaf. If another signature at that address moves the leaf between preview and send, the salts change and the pin refuses.
3. *Bridge.* The only pin is `mint_commitment = H(chain_id, mint_selector, dest, nonce)` (`wallet_bridge_plan.cpp:76-82`; `wallet_abi_shim.cpp:92-107`, no `a_lock`). The nonce comes from `next_leaf_for(first input address)` (`:53-60`), so a moved leaf is detected. `a_lock` and `change_to` (caller parameters), the inputs and `fee_max` (re-planned from current coins and the node base fee), the change amount and the expiry are all signed but not pinned (`wallet_rpc_bridge.cpp:116-158`). **Gap.**
4. *Recovery.* `RecoveryOperator::confirmed` creates an approval over `review_terms(tx, w.digest(tx), tip)`, and `sign_recovery_leaf` recomputes it over the transaction it binds and refuses `RECOVERY_QUOTE_CHANGED` on a mismatch (`recovery_sign.cpp:20-34,66-74,187-189`). The salts there are random (`UrandomSalt`) and are fixed in the reviewed `tx` object. The leaf is sampled after approval, and no signed field depends on it. The quote ID additionally pins the tip and therefore the expiry. Holds.
5. *Consolidate, sweeps and `sweepowner`* offer no reviewed-preview pin, so B does not apply to them.

**Failure-mode cross-check.** Line 7 matches both gaps exactly. Neither gap reuses a leaf: each re-plan binds a fresh leaf through `bind_inputs`.

**Verdict.** Gap. Filed `reviewed-preview-pins-omit-signed-fields` (Low).

### C. Payment-ID request fingerprint is complete

**Claim.** The recorded `terms` hash is a function of every `send` request parameter that can change the transaction. Under a recorded ID, any request whose parameters differ semantically is refused. It is never returned as the recorded payment and never treated as a fresh reservation. There is one hash.

**Steps.**
1. *Parameter inventory.* `send` parameters are: 0 address, 1 amount, 2 coins, 3 fee, 4 allow_recovery_risk, 5 expected_txid, 6 salt, 7 payment_id (`wallet_rpc_payment.cpp:186-221`). Nothing else from the request reaches `plan_tx`, `PreparedSpend::sign` or the binding. Expiry and the domain come from the tip. The change owner comes from the keychain. Delegation affects the budget charge, not the transaction.
2. *Fingerprint contents.* `payment_terms(canonical=true)` (`wallet_request.cpp:34-52`) hashes this JSON array:
   - `HexStr(decoded recipient root)`;
   - `payment_units(amount)`;
   - coins, with an empty array mapped to null and selectors lowercased (matching `resolve_selection`'s `ToLower`);
   - `payment_units(fee)` or null;
   - `bool(allow_recovery_risk)`;
   - lowercased `expected_txid`;
   - lowercased `salt`.

   Every parameter in step 1 is present. The ID itself is the lookup key, `sha256(id)`.
3. *Canonicalization never merges distinct requests.* The amount and fee are integers. Coin and salt hex are case-insensitive in the consumers. A non-array `coins` value and null both mean auto-select, but they hash differently, which can only cause a false refusal, never a false match. Coin order and selector form (commitment vs. `commitment/height/pos/vout`) also give false refusals only.
4. *Refusal paths.*
   - `recorded_payment` finds the record by ID only (`find_request`) and refuses `PAYMENT_ID_CONFLICT` unless the recorded terms equal the canonical or legacy hash of the new parameters (`wallet_request.cpp:60-82`).
   - `send` calls it before and after `refresh_signing_replicas` (`wallet_rpc_payment.cpp:254-263`).
   - If a changed request somehow reached planning, `bind_inputs` refuses any request whose ID is already recorded (`PAYMENT_ID_RESERVED`, `binding_sign.cpp:64-65`). So a changed request is never treated as new.
5. *"One current hash".* The legacy form (raw coins, raw fee text, raw-case strings) is accepted as an alternative. For a changed request to pass, its canonical or legacy JSON would have to equal the recorded hash input byte for byte. The canonical form of a request P2 equals the legacy form of an earlier request P1 only when P1 was already in canonical spelling, and then P1 and P2 are the same request. Both forms hash the same canonical amount and recipient. So the fallback admits only exact retries. It is a deviation in letter, not in effect.
6. *Namespace separation.* Recovery batch requests use `sha256("Specie recovery batch\n" + src + "\n" + dst + "\n" + quote)` (`wallet_rpc_recovery_review.cpp:56-59`). That preimage is longer than the 128-byte payment-ID cap (`payment_id_hash`), so the two ID spaces cannot collide.

**Failure-mode cross-check.** No gap. "Terms recomputed between retry and original" is the parent's item. Retries return `found->dig` before any planning.

**Tests that would confirm.**
- (i) Record ID X with fee=100, then retry with fee=101, with coins reordered, with a different salt, and with a different `expected_txid`. Each must give `PAYMENT_ID_CONFLICT`, and the journal size must not change.
- (ii) Seed a legacy-hash record (raw uppercase selector). The exact retry returns `recorded`, and a lowercase retry also returns `recorded`, via the canonical side.

### D. Payment-ID lookup fails closed on incomplete history

**Claim.** If the local signing history may lack a record that another installation, or an earlier life of this one, made under an ID, then a lookup that misses must refuse rather than authorize a new reservation. This covers restore from seed, vault or file; pruning; handoff; and storage failure.

**Steps.**
1. *Gate placement.*
   - `send` calls `require_request_history(w)` after both lookups miss and before any planning (`wallet_rpc_payment.cpp:259-263`).
   - `getpaymentstatus` calls it on a miss before reporting `PAYMENT_ID_UNKNOWN` (`wallet_rpc_history.cpp:143-148`).
   - A new ID also requires `single_device_topology` (every range is this device's whole tree, and a Tier-2 restore is past its settle window; `wallet_signer_setup.cpp:61-78`). So an ID cannot be split across two live signers.
2. *Predicate.* `has_restore_history_gap` = `provenance_unknown || recovered_height ≥ 0 || recovered.marker present || restore.pending present` (`wallet_recovery_markers.cpp:25-28`). It is set on every restore path:
   - `restore_from_mnemonic` (new seed): `recovered_height = tip`, or `provenance_unknown` if the tip is unknown (`wallet_restore.cpp:316-327`);
   - reclaim: `scan_wallet(w,true)` → `apply_wallet_scan` persists `recovered_height` (`wallet_scan.cpp:202-210`);
   - a missing or MAC-failing marker without a valid `origin.fresh` → `provenance_unknown` (`load_recovered`, `resolve_no_restore_marker`);
   - the lost-state heuristic `maybe_mark_recovery_pending` → `provenance_unknown` plus `restore.pending`.

   `recovered_height` is cleared only by a seed-change wipe, so the gap is permanent once set.
3. *Handoff.* The source refuses with `HANDOFF_SOURCE_INCOMPLETE` if it has a history gap (`handoff_state.cpp:153-156`). The staged snapshot carries `journal_snapshot()` with requests. `retire_handoff` → `require_current_stage` refuses a stale stage, so no payment signed after staging can be missing (`handoff_stage.cpp:107-121`, `handoff_retirement.cpp:85-90`). The receiver adopts all bindings and reseals them into its vault (`handoff_activation.cpp:121-123,162-167`). Its history is therefore complete, which is why it gets `origin.fresh`.
4. *Pruning.* `map_` is only cleared in `load()` and replaced from a decoded journal. Nothing removes bindings (grep: `map_.erase` has no hits). Only cached wires are pruned. ID history is never pruned.
5. *Storage and merge faults.*
   - `find_request` throws while `storage_failed_` is set.
   - It throws `PAYMENT_ID_CONFLICT` when two records with one ID disagree (`binding.cpp:48-61`).
   - An unreadable or MAC-failing `bindings.dat` refuses to load (`binding_store.cpp:423-455`).
   - Vault merges union the records and add a missing request field (`binding_merge.cpp:29-38`).
6. *Residual.* A missing `bindings.dat` loads as an empty map (`ReadStatus::Absent`). If it is rolled back or deleted together with the vault (a whole-datadir rollback), no gap marker is set, and an ID made in the lost interval misses and authorizes a new reservation. This is the existing issue `in-place-datadir-rollback-undetected-with-default-vault`. The result is a double payment under a fresh leaf, not leaf reuse. Rolling back `bindings.dat` alone is repaired by `refresh_signing_replicas` merging `vault.bin`. The exception is a record made in the window between `reserve` and `autosave_vault` (`wallet_spend.cpp:146-173`), which requires a crash in that window followed by a single-file rollback. I judged that too contrived to file and record it here only.

**Failure-mode cross-check.** No new gap. Whole-state rollback is the existing issue.

**Tests that would confirm.**
- (i) `importmnemonic` (new seed) → rescan restore → `send` with a new ID: expect `PAYMENT_ID_HISTORY_INCOMPLETE`, and the same from `getpaymentstatus`.
- (ii) Stage a handoff, then send with ID X on the source, then retire: expect `HANDOFF_STAGE_STALE`.
- (iii) Delete `bindings.dat` while `vault.bin` holds ID X, unlock, and send X: expect `recorded`.

## Issues filed
- `/workspace/audits/wallet-onetime-key/issues/plausible/reviewed-preview-pins-omit-signed-fields.md` (Low; B)

## Unanchored findings
None.

## Out-of-batch findings (in scope of the main property, other items)
None new. Related existing issues: `in-place-datadir-rollback-undetected-with-default-vault` (D residual) and `receive-rotation-gap-hides-address-from-restore-and-reallocation-skips-history-rescan` (A, allocation side).

## Out-of-scope observations (do not violate the main property; not filed)
- `has_restore_history_gap` never clears. After any restore, including a Tier-1 restore whose vault is complete and current, the wallet permanently refuses new payment IDs (and so all delegated payments) and permanently refuses to be a planned-handoff source (`HANDOFF_SOURCE_INCOMPLETE`). This is an availability and design limitation. Funds stay spendable without an ID.
- Discovery makes about three RPCs per block with no retry. Against a rate-limited or flaky node, a full-chain restore may never complete. This is liveness only, and it fails closed.
- Routine `rescan` (`is_restore=false`) ignores `rr.unfenced_spent`, and its tip check uses `get_block_hash(tip)` rather than the live best hash. It also clears `chain_diverged`. The chain-trust parent covers this, and the tracker's unindexed-spend gate is the backstop.
- UI `Bridge.tsx` passes `Number(chainId)` where walletd expects a 96-hex Word. This is probably a client conversion bug unrelated to custody. I did not check `client.ts` in depth.

## Items to add to enumeration lists (not applied)
- **To `security-properties.md`** (under B): `Every reviewed-preview pin is computed by the same function as the signed digest (or a superset of it) — no per-verb pin covers a projection of the signed fields.` Under D: `The payment-ID history-gap signal is cleared only by evidence that the local history is complete (e.g. a vault-assisted restore whose writer checkpoint covers every sequence), and never set-and-forgotten in a way that silently disables idempotency.` (The second bears on stranding through delegated-only operation; the coordinator should scope-check it.)
- **To `failure-modes.md`**: `A preview pin covers derived values (mint commitment, quote of minimum amounts) that do not depend on caller parameters re-supplied at confirm time (amount, change address), so the confirm call can change those parameters under the same pin.` `A payment-ID fingerprint accepts a legacy hash form alongside the current one, and the legacy form omits or spells a term differently, so a changed request matches the legacy hash.` (This variant does not occur today; guide §9.)
- **To `code-locations.md`**:
  - `wallet/walletd/src/node_rpc_transport.cpp: RealChainClient::rpc_call()`, the fail-closed transport that the discovery no-truncation argument rests on;
  - `wallet/walletd/src/real_chain_client.cpp: get_block(), read_mempool(), verify_block_identity()`;
  - `wallet/walletd/src/wallet_bridge_plan.cpp:76-82` (the bridge pin value);
  - `node/src/ledger/wallet_abi_shim.cpp: specie_mint_commitment()` (which inputs it does and does not cover);
  - `wallet/walletd/src/wallet_request.cpp: payment_terms()` (canonical and legacy forms).
- **To `spec-statements.md`**: wallet spec line 261 ("A version-2 bridge lock commits to (chain_id, mint_selector, dest, nonce)…"), which shows that the mint commitment excludes `a_lock` by design.

## Missing from targets
None.

## Ambiguities / uncertainties
- B, payment expiry: the `buildtx` help text documents that expiry is deliberately unpinned. The property says "including expiry". I filed this as part of the issue. The validator may decide to narrow the property instead.
- B, bridge substitution: `a_lock` and `change_to` are re-supplied by the caller. Whether the pin is meant to guard against a confirming caller that differs from the reviewer is a matter of design intent. The operator guide's "pin an approved preview" model suggests that it is.
- A: I read "every used account" as account 0 only, per spec (`#ws-wr-gap-dense-allocation`) and walletd's fixed `account = 0`. If multi-account support is added, `recover_against` would need the account list.
