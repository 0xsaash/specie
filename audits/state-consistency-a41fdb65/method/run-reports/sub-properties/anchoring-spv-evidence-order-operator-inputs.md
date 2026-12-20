# Sub-property Audit Run: anchoring SPV view, evidence interpretation, evidence order, operator inputs

**Batch**: security-properties.md, "Consumption of the anchoring finality floor": the four remaining children

**Items audited**:
- A (Bitcoin SPV view consistency across restart): the argument closes for the floor and latches, which are restored from their own durable records and never from the SPV view. It does not close for the SPV view itself.
  - Replay re-validates persisted headers under the current wall clock and current checkpoint, not under recorded acceptance conditions. Already filed: `spv-header-reload-order-changes-equal-work-tip-across-restart`.
  - The tie rule is first-seen, and replay follows (height, hash) key order. Same existing issue.
  - Backing status uses a min-confs that is not persisted. New Info issue `floor-btc-backing-min-confs-not-persisted-backing-status-differs-across-restart`.
  - Persist and read faults are already filed.
- B (Anchor evidence admits one interpretation): the argument closes for compact-target decoding, txid/witness stripping, Merkle inclusion, 64-byte rejection, anchor-script decoding, the network magic and the sidecar-vs-node (H, id) set. One gap: header acceptance is not Bitcoin-exact for median-time-past in the first 10 headers above the checkpoint. New Info issue `spv-median-time-past-truncated-at-checkpoint-not-bitcoin-exact`.
- C (Anchor outcome independent of evidence order): the argument closes for a single submission's floor and latches as a set function, below the cap and given one submission. Two gaps, both filed Low:
  - Collapsing a multi-anchor transaction into one terminal status makes the floor depend on when it was first submitted: `submitanchor-collapses-multi-anchor-tx-to-one-terminal-status-dropping-deferred-anchors`.
  - The 256-entry latch cap makes the latched set depend on arrival order, and dropped conflicts are still reported as latched: `anchor-conflict-latch-cap-makes-latched-set-arrival-order-dependent-and-reports-unlatched-conflicts`.
- D (Operator-submitted anchoring inputs take the validated path): the argument closes for `submitbtcheaders` and `submitanchor`. They are the only node entry points, and the sidecar uses the same RPCs, so there is no separate path. Floor raises are durable before RAM, and `clearanchoralert` never touches the floor or fork choice. Gap: `clearanchoralert` can erase conflicts the operator never named, through a check-then-act race without a height or same-height entries with one. Filed Low: `clearanchoralert-can-dismiss-conflicts-the-operator-never-saw`. RAM-before-durable latching and the log-only SPV persist are already filed.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Persisted SPV headers replayed under recorded acceptance conditions (clock, checkpoint, params)`. Does not hold for the clock or a changed checkpoint. Params are fixed off regtest (init.cpp 262-268). Existing issue.
- Inside A: `Deterministic SPV tie rule`. Does not hold: the tie rule is first-seen with strict `>`, and replay order is (height BE, hash). Existing issue.
- Inside A: `SPV active-chain index (m_active) is exactly the ancestor path of the most-work tip after any sequence of AddHeader`. Holds (SetTip invariant argued below).
- Inside A: `Bitcoin reorgs never lower the floor or drop a latch`. Holds: `UpdateFloorBackingLocked` sets only a status flag, and nothing on the SPV path touches conflicts.
- Inside A: `Raise-time evaluation parameters recorded with the floor`. Does not hold for min_confs (new Info).
- Inside B: `Bitcoin header acceptance is Bitcoin-exact near the trust root`. Does not hold for MTP (new Info).
- Inside B: `txid and decoded outputs come from one parse of the same bytes`. Holds.
- Inside B: `Merkle inclusion cannot be satisfied by an interior node or a non-included tx`. Holds against practical adversaries.
- Inside C: `Per-anchor evaluation within one submission is independent of output order`. Holds.
- Inside C: `Deferred anchors in a multi-anchor tx remain eligible for reconsideration`. Does not hold through the RPC contract (new Low).
- Inside C: `Conflict latch is a set function of all conflicts observed`. Does not hold beyond 256 (new Low).
- Inside D: `clearanchoralert removes exactly the entry the operator named`. Does not hold (new Low).

**Context loaded**:
- Code:
  - `node/src/anchor/`: spv_chain, bitcoin_spv, anchor, anchor_watcher, anchor_verify, anchor_sync, rpc_source, esplora_source, tool/anchord submit loop.
  - `node/src/node/node_context.cpp`: Startup 667-718; floor, anchor and SPV functions 1204-1655.
  - `node/src/storage/block_db.cpp`: keys, AC/S persistence.
  - `node/src/rpc/node_rpc.cpp`: submitanchor, submitbtcheaders, clearanchoralert, BuildWarnings.
  - `node/src/node/init.cpp`: SPV config 246-271 and 375-417.
  - `chainparams.cpp`: checkpoint.
- Spec: `specie-data-structures-spec.tex` def:btcanchor and rule:btcfinality (1597-1648); `bitcoin-anchor-profile.json`; `docs/security/anchor-conflict-runbook.md`.
- Failure modes: 221-252 (floor, latch, SPV, evidence, supplier/operator), 102, 113, 120, 310, 332-334.
- Prior issues reviewed for overlap: spv-header-reload-order…, btc-spv-header-reload-swallows-iterator-errors, spv-header-persist-failure-only-logged…, anchor-conflict-latch-held-in-ram…, malformed-anchor-conflict-record…, fatal-latch-not-consulted-by-anchor-spv-rpc…
- Prior run logs consulted for overlap: inflight-fold-floor-persistence-raise-ws-gate, finality-floor-isolation-serialization-light-client.

## Argument summary

### A: Bitcoin SPV view consistency across restart
Claim, strongest reading: after any restart, the SPV header chain (index, tip, active vector) equals the one the node held before, as a deterministic function of the durable `S` records in recorded order. Every floor and latch the node acted on is reproducible from durable records. Bitcoin reorganizations never lower the floor or drop a latch.

1. **What is recorded.** `SubmitBtcHeaders` (node_context.cpp 1559-1596) adds each header under `cs_main` (`AddHeader(h, now)`). It collects every `Accepted` header, including competing-branch headers, as an `(height, hash, 80B)` record and batch-writes them synced (`WriteBtcSpvHeaders`, block_db.cpp 552-569, key `S`‖BE64(height)‖hash). Duplicates are not re-written. All of this happens inside one `cs_main` hold, so no other thread acts on the new headers before the write. The write failure is only logged; already filed (`spv-header-persist-failure-only-logged…`).
2. **What is replayed.** `Startup` (707-717) runs `RestorePersistedBtcSpvLocked` (1509-1530) once `m_db` exists. The call in `ConfigureBtcAnchorChain` is a no-op because `m_db` is created in `Startup` (line 435). Records are read in key order (ascending height, then hash bytes) and re-added via `AddHeader(*hdr, now)` with the current `GetTime`. Parents always replay before children because they have a strictly lower height.
3. **Acceptance conditions at replay versus live.** Off regtest, `SpvChainParams` (pow_limit, retarget 2016, no_retargeting=false, min_version 4, drift 2h) are fixed, and init refuses the overrides (init.cpp 262-268), so params cannot differ across restart. Two inputs can differ:
   - **Wall clock.** A clock moved backwards by more than the slack rejects previously accepted headers as `BadTime` and orphans their descendants (`NoParent`, skipped silently). Already in `spv-header-reload-order-changes-equal-work-tip-across-restart`, whose recommendation includes dropping the drift check on replay.
   - **Checkpoint.** A changed `-btcanchorcheckpoint` or a new release default skips records at or below the new height (`rec.height <= CheckpointHeight`), and records that do not link are dropped. Node-local configuration therefore changes the SPV view. The floor and latches are unaffected, but the backing status can flip to "unbacked" if the backing block falls below the new checkpoint. Not filed; recorded under Ambiguities.
4. **Tie rule.** `AddHeader` switches tip only on strictly greater work (spv_chain.cpp 130-131), so ties go to the first header seen. Replay order is the key order, not arrival order, so between equal-work tips the replayed tip can differ from the live one. The spec says only "greatest-work". Already filed (Info). For unequal work the replayed tip is unique, because all records are re-added and the maximum-work tip wins whatever the order.
5. **m_active invariant.** `SetTip` (spv_chain.cpp 135-147) resizes to the new tip's offset, then walks back overwriting entries until it meets an entry that already equals the ancestor. Induction: before the call, m_active is the ancestor path of the old tip. The walk rewrites the new path down to the fork, and the prefix below the fork is shared. Truncated or regrown slots are rewritten because a default-zero entry never equals a hash. `Depth` = TipHeight − h + 1 applies only to active entries, so depth is a function of the tip. This holds.
6. **Decisions use the chain at decision time.** `RaiseFinalityFloorForBtcAnchorEx` (1334-1377) and `RecordAnchorConflictIfStillConflicting` (1410-1441) re-read `m_btc_spv->Depth(btc_block_hash)` under `cs_main`, in the same acquisition as the Specie active-chain checks. This holds.
7. **Bitcoin reorganization effects.**
   - `UpdateFloorBackingLocked` (1484-1507) runs after each header batch and at startup. It only sets `m_floor_unbacked` and never lowers `m_finality_floor`. No SPV path reads or writes `m_anchor_conflicts`. Floor monotonicity is enforced by `RaiseFinalityFloorLocked` (`height <= cur → AlreadyFinal`).
   - The node holds no pending anchors. Re-evaluating anchors after a Bitcoin reorganization is entirely the sidecar's job (`AnchorSyncer::Poll` drops reorged-out pending anchors, anchor_sync.cpp 125-140), and the sidecar's state is out of scope.
   - Recorded evidence: `FinalityFloorRecord` holds the Specie identity, BTC height, BTC hash and txid. It lacks the raise-time `min_confs`, so the backing threshold resets to 6 after restart. Filed as new Info. Latches persist `(height, our_id, anchored_id, btc_txid)`, which is enough to reproduce the latch itself.
8. **Conclusion for A.** The floor and latches are reproduced from their own records (with the durability gaps already filed). The SPV view is not a deterministic function of the records in recorded order (tie, clock, checkpoint). Today it feeds only backing status and future decisions, so no floor or latch the node already acted on changes.

### B: Anchor evidence admits one interpretation
Claim: only an anchor output of a transaction that is actually included in a header on the node's most-work, PoW-valid Bitcoin chain, at depth ≥ min_confs, can raise the floor or latch a conflict. The (H, id) set the node acts on is a function of that transaction alone.

1. **Header acceptance** (spv_chain.cpp 94-133).
   - Linkage to a known parent; `version >= 4`; `time > MTP(parent)`; `time <= now + 2h`; `bits == ExpectedBits(parent)`; `CheckHeaderPoW`.
   - `CheckHeaderPoW` (bitcoin_spv.cpp 56-65) rejects negative, overflowing or zero targets and targets above pow_limit, then requires hash ≤ target. This matches Bitcoin's `CheckProofOfWork`.
   - `ExpectedBits` uses `Ancestor(child_height − interval)`. That ancestor always exists because the checkpoint is on a boundary (constructor 173-174).
   - `CalcNextWorkRequired` computes `q·ts + ⌊r·ts/T⌋`. With `bn = qT + r`, this equals Bitcoin's `⌊bn·ts/T⌋` exactly, with the same clamp and limit.
   - `GetBlockProof` is Bitcoin's formula. It returns 0 only for invalid compacts, which never reach summation because acceptance requires valid bits. The checkpoint's own PoW is checked in the constructor.
   - **Gap:** MTP is truncated at the checkpoint (69-81), so the first 10 headers are not judged by Bitcoin's 11-block window. Filed as Info. Rejecting a valid header stalls the view. Accepting an invalid one would require out-working Bitcoin from the checkpoint, which is impractical.
2. **Binding the evidence to the chain.** `submitanchor` derives depth via `BtcAnchorDepth(hdr->Hash())`. Any header whose hash is on the SPV active chain must be byte-identical to the stored one, because SHA256d commits all 80 bytes. The merkleRoot used by `NodeVerifyAnchors` is therefore the chain's. Depth is never caller-supplied, and the regtest-only relaxation of `min_confs < 6` is refused elsewhere.
3. **txid.** `BtcTxid = SHA256d(StripWitness(raw))` (anchor_verify.cpp 49-51, 79-132).
   - For a raw with marker 00 01, the legacy bytes are version ‖ raw[6..vout_end] ‖ last 4 bytes. `DecodeAnchorsFromBtcTx` parses outputs from the same `raw[6..vout_end]` bytes with the same parse. So if the txid equals that of a real transaction T, the decoded outputs are T's outputs byte-for-byte, whatever junk sits in the witness region.
   - For a non-segwit raw, txid = SHA256d(raw), and decode requires the parse to consume exactly the whole raw (`pos == raw.size()`).
   - A real legacy transaction cannot have byte 4 = 0 (vin_count 0 is invalid), so the marker test is unambiguous for any raw whose txid matches a real transaction.
   - Lenient CompactSize parsing is harmless, because the bytes are bound by txid to Bitcoin's canonical serialization.
4. **Merkle.**
   - `MerkleRootFromBranch` ignores position bits beyond the branch length. Position is not used for anything else, so this cannot change (H, id).
   - Interior-node confusion needs a 64-byte "transaction", and 64-byte legacy or stripped preimages are rejected (anchor_verify.cpp 140). No 64-byte transaction can carry a 47-byte anchor script anyway.
   - CVE-2012-2459 duplication only re-proves real txids.
   - The leaf-below-a-real-64-byte-tx direction needs a SHA256d preimage-style search, which is impractical.
5. **Script decoding.** `DecodeAnchorFromScript` (anchor.cpp 59-77) requires `OP_RETURN`, then exactly the direct push opcode 0x2d with 45 bytes, then end of script; then magic, version 1, LE64 H and 32-byte id. This is the spec's `6a2d`‖payload with "no trailing opcode or byte". The magic comes from the node's own ChainType (`AnchorMagic()`, node_context.cpp 1543-1553). H is a u64 and is checked against the tip before any `static_cast<int>` (`HeaderIdAtHeight`, `RaiseFinalityFloorLocked`, `RecordAnchorConflictIfStillConflicting`).
6. **Sidecar versus node.** Both use `DecodeAnchorFromScript` on output scripts: the sidecar on JSON `scriptPubKey` hex (rpc_source.cpp, esplora_source.cpp), the node on the raw transaction it is handed. The sidecar only selects which transactions to submit. The node re-decodes every output of the submitted raw bytes, so the node's (H, id) set is a function of the transaction bound by txid. A lying source can make the sidecar skip a transaction (liveness) but cannot change what the node extracts.
7. **Network.** Off regtest, Bitcoin mainnet pow_limit is fixed, and operator checkpoints must meet 2^64 work (init.cpp 397-402). Testnet ships no default checkpoint.
8. **Conclusion for B.** The argument closes except for the MTP truncation.

### C: Anchor outcome independent of evidence order
Claim: for a set of anchors arriving in one transaction, one block or several submissions, the resulting floor and latches are the specified function of the set: the floor is the maximum H over anchors whose checks hold, and the latches are all Bitcoin-confirmed mismatches.

1. **Within one submission.** `NodeVerifyAnchors` evaluates each decoded anchor with a fresh `AnchorState{current_floor}` against the same pre-loop floor and tip (anchor_verify.cpp 218-247). Per-anchor classification therefore does not depend on output order.
2. **Acting on results.** `submitanchor` acts on each result in output order (node_rpc.cpp 2620-2650):
   - **Raises** go through `RaiseFinalityFloorForBtcAnchorEx`, which re-checks everything under `cs_main` and sets `F := H` only if `H > F`. Applying max sequentially is order-independent. A failure on one raise does not undo earlier raises; this is consistent because each raise is independently valid and durable first.
   - **Conflicts** go through `RecordAnchorConflictIfStillConflicting`, which depends only on SPV depth and the active id at H, not on F. Conflicts and raises in one transaction therefore commute.
   - The only order-dependent part of a single submission is the RPC's reported `primary` status.
3. **Across submissions.** The floor is still a running maximum, and its eligibility is evaluated against the chain at the time of the decision, which the spec permits.
4. **Gap 1 (Low, filed).** The spec makes reconsideration of deferred anchors depend on resubmission. `submitanchor` reduces a multi-anchor transaction to one `status` and `advanced`. Any advance or latched conflict makes the shipped sidecar treat the transaction as terminal, so higher sibling anchors that were deferred are never reconsidered. The floor then depends on when the transaction was first submitted.
5. **Gap 2 (Low, filed).** The 256-entry latch cap makes the latched set the first 256 conflicts by arrival. Conflicts past the cap are reported `"conflict"` (terminal) but not latched, so they are lost for good. Previous runs recorded the cap only as an observation.
6. **Not filed (observation).** For two matching anchors at the same H in different Bitcoin blocks, the floor record's BTC backing is whichever arrived first, so the backing status after a Bitcoin reorg depends on arrival order. This affects status only.

### D: Operator-submitted anchoring inputs take the validated path
Claim: headers and anchors entered by an operator through the RPCs get exactly the checks sidecar-fed inputs get, they are durable before they are acted on, and `clearanchoralert` changes only the named alert.

1. **Single path.** The only node entry points for Bitcoin evidence are `submitbtcheaders` → `NodeContext::SubmitBtcHeaders` and `submitanchor` → `NodeVerifyAnchors` plus `RaiseFinalityFloorForBtcAnchorEx` / `RecordAnchorConflictIfStillConflicting` (grep: no other callers of `AddHeader`, `AnchorState` or `NodeVerifyAnchor*` outside `anchor/` and tests). The sidecar (`anchord.cpp`) is itself an RPC client of these same methods, so "operator" and "sidecar" inputs are indistinguishable and take the same checks by construction.
   - `submitanchor` requires a configured SPV chain (2574), a header on the SPV active chain (2588-2595), min_confs ≥ 6 off regtest (2564-2572), and a branch of at most 32 elements of 32 bytes each.
   - `RaiseFinalityFloorForBtcAnchorEx` re-checks SPV depth, H+k, the settled-chain gate, the successor-work gate and the active id at H under one `cs_main` hold.
2. **Durability.**
   - The floor raise writes `FinalityFloorRecord` before `SetFinalityFloor` and returns `StorageError` without raising (1301-1307).
   - SPV headers are written in the same `cs_main` hold as acceptance, but a failure is only logged (existing issue).
   - Conflict latching is RAM-first with log-only persist (existing issue).
   - The fatal latch is not consulted (existing issue).
3. **`clearanchoralert`.**
   - `ClearAnchorConflict` (1455-1482) writes the remaining list durably before mutating RAM and touches only `m_anchor_conflicts` and the `AC` key. No fork-choice code reads conflicts (the only readers are getfinalityinfo and warnings). The floor and fork choice are untouched, so that part holds.
   - **Gap (Low, filed):** the "more than one" guard is taken in a separate lock acquisition from the clear (TOCTOU with concurrent `submitanchor` on 16 RPC threads), and a height-based clear removes every entry at that height, contrary to the runbook's "not a newer one".

## Issues filed
- `/workspace/audits/state-consistency/issues/plausible/submitanchor-collapses-multi-anchor-tx-to-one-terminal-status-dropping-deferred-anchors.md` (Low, C)
- `/workspace/audits/state-consistency/issues/plausible/anchor-conflict-latch-cap-makes-latched-set-arrival-order-dependent-and-reports-unlatched-conflicts.md` (Low, C)
- `/workspace/audits/state-consistency/issues/plausible/clearanchoralert-can-dismiss-conflicts-the-operator-never-saw.md` (Low, D)
- `/workspace/audits/state-consistency/issues/plausible/spv-median-time-past-truncated-at-checkpoint-not-bitcoin-exact.md` (Info, B / A)
- `/workspace/audits/state-consistency/issues/plausible/floor-btc-backing-min-confs-not-persisted-backing-status-differs-across-restart.md` (Info, A)

Existing issues that cover further gaps found in this batch (not re-filed): `spv-header-reload-order-changes-equal-work-tip-across-restart` (tie rule and wall clock on replay), `btc-spv-header-reload-swallows-iterator-errors`, `spv-header-persist-failure-only-logged-ram-chain-ahead-of-durable-record`, `anchor-conflict-latch-held-in-ram-when-persist-fails-lost-on-restart`, `malformed-anchor-conflict-record-silently-dropped-at-startup`, `fatal-latch-not-consulted-by-anchor-spv-rpc-durable-writes`.

## Unanchored findings
None.

## Out-of-batch findings
- The backing record of a floor at H is whichever same-H matching anchor arrived first, so backing status after a Bitcoin reorg is arrival-order dependent (status only; see C.6).
- Changing `-btcanchorcheckpoint`, or a release changing the default, across restart silently drops persisted headers at or below the new checkpoint. If the floor's backing block is below it, the floor reports "unbacked" and `BtcAnchorDepth` can no longer find older anchor blocks. Node-local configuration changes the SPV view, but neither the floor nor the latches change.
- `BtcAnchorCaughtUp` is a wall-clock check (getfinalityinfo only).

## Out-of-scope observations
- Sidecar (`AnchorSyncer`, `LoadSpvChainFromFile`): the file replay stops at the first short record (`break`), and pending state is RAM-only. This is sidecar state, which is out of scope.
- `SPECIE_SET_FLOOR` in `node_run_main.cpp` is a test harness only (built from `node/test/CMakeLists.txt`).

## Missing from targets
- Bitcoin mainnet header data around the shipped checkpoint (heights 977750-977770). It is needed to decide whether the truncated-MTP issue affects the release default. It could come from any Bitcoin node or Esplora (`/block-height/977761`, `/block/<hash>/header`).

## Items to add to enumeration lists (proposals only)
- **To `security-properties.md`**:
  - Under "Anchor outcome independent of evidence order": `Deferred anchors stay reconsiderable — the node's intake interface reports per-anchor outcomes (or records deferred anchors itself) so an anchor awaiting depth or sync in a multi-anchor transaction is not made terminal by a sibling's outcome.`
  - Under "Operator-submitted anchoring inputs": `Acknowledgement is exact and atomic — clearanchoralert's guard and removal run in one critical section and remove only the entry the operator identified (height plus anchored id or txid).`
- **To `failure-modes.md`**:
  - `Aggregated RPC outcome hides per-item state: an intake RPC that evaluates several items reduces them to one status, and a caller's retry policy keyed on that status drops items that were deferred.`
  - `Check-then-act across separate lock acquisitions in an operator RPC (count checked, then a broader clear executed).`
- **To `code-locations.md`**:
  - `node/src/anchor/anchor_sync.cpp` `IsAnchorSubmitTerminal()` lines 171-175 (sidecar terminal predicate that consumes the node's submitanchor status).
  - `node/src/rpc/node_rpc.cpp` `clearanchoralert` lines 3083-3111 (guard outside the latch lock).
  - `node/src/rpc/node_rpc.cpp` `submitanchor` status reduction lines 2652-2719.
  - `node/src/anchor/spv_chain.cpp` `MedianTimePast()` lines 69-81 (truncated at the checkpoint).
- **To `spec-statements.md`**:
  - `def:btcanchor`: "When a Bitcoin transaction contains multiple outputs matching the node's network magic, every such output is evaluated."
  - `def:btcanchor`: "one awaiting the successor depth is reconsidered as the active chain advances."
  - `rule:btcfinality`: "an anchor awaiting sync or depth remains eligible for later reconsideration."
  - Runbook Step 2a.3: "pass the conflict height to confirm you are clearing the one you investigated, not a newer one."

## Ambiguities / uncertainties
- The spec does not define a tie rule for equal-work Bitcoin tips ("greatest-work"), so the "deterministic tie rule" in A's child is the audit's requirement, not the spec's.
- Whether the conflict latch (an operator alert, not consensus state) should count as "derived state" for severity. I rated the latch findings Low because they change only alert state, not floor or fork choice.
- Whether node-local checkpoint changes count against "must not depend on node-local configuration" for the SPV view. Recorded but not filed.
- The truncated-MTP issue's practical impact on the shipped checkpoint is unverified (no network).
