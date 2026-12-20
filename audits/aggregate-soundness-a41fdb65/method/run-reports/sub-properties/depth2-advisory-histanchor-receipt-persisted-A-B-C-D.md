# Sub-property Audit Run: depth2 advisory / history anchor / receipt verification / persisted archive

**Batch**: `security-properties.md` l.50 (A), l.103 (B), l.104 (C), l.105 (D)

Items audited:
- B (History anchor re-derivation): the argument closes. Each fold step computes the `hist_anchor` PI in-circuit as root(F_1) over leaf(`id_initial`) on both branches (`canonicity.rs:1086-1105`). `id_initial` is a PI pinned to the genesis table (`c_pin_network_from_genesis`, `canonicity.rs:56-98`) and carried from the verified predecessor (`canonicity.rs:1054-1055`). The external verifier recomputes `Frontier::genesis(gid).root()` from the node-supplied genesis id and compares it (`abi.rs:178-192`). Every C-ABI and daemon aggregate path goes through that check.
- C (Receipt verification): the argument closes for the Rust ABI, the native `HistFrontier` and the node's RPC path. The Rust side itself requires the path length to equal k (`history_w24.rs:111`); it does not rely on the C++ `CheckHistoryReceipt` gate. The peak, interval and orientation come from the claimed height and a count of authenticated height + 1. Siblings are decoded canonically. The identifier is recomputed over all 292 header bytes. The aggregate for the named tip is verified in full in the same call, with inputs the node derives itself.
- D (Persisted frontier and archive authentication): the argument closes. Store-loaded nodes never reach the served archive. `Recover` always installs the archive rebuilt from header ancestry, and the store is only compared against it and rewritten. Serving is refused until the first successful drive. The worker's target pointer stays null until the post-reconciliation `NotifyHistory`. Each served receipt is then verified against the stored aggregate for its tip, which is fully re-verified. The one exception is the labelled `agg_available=false` path (see Ambiguities).

Items deferred:
- A (Upstream advisory coverage): deferred again, for the same reason as every earlier advisory-bearing run. `targets/upstream/` and `targets/specie/deps/` still do not exist (re-checked with `ls` and `find / -iname 'ADVISORIES*'`). There is no network, and nothing in the tree lists the advisories published after the bases, so the "each published advisory" half cannot be closed. I re-checked three of the six in-tree dispositions (`prover/validity/vendor/PATCHES.md:48-57`) against the code and all three hold:
  - GHSA-vrmm: `fri/src/two_adic_pcs.rs:273/280` (prover) and `406/413` (verifier) call `observe_ext_element` on the claimed values before `sample_ext_element` draws alpha.
  - GHSA-hj49: `LookupTableGate` appears in `specie-fold/src` only in `gate_serializer.rs`, and no builder calls `add_lookup_table*`.
  - GHSA-vj64: `MultiField32Challenger` is not referenced in `validity/src` or `specie-fold/src`.

  **What would close it:** GHSA/RustSec exports for Plonky3/Plonky3, telosnetwork/plonky3, 0xPolygonZero/plonky2 and the Telos plonky2_goldibear fork (or the operator's `ADVISORIES.md`), the pristine bases (cf7bd91, 3244adf7) and upstream history after them, placed under `targets/specie/deps/` or `targets/upstream/`. A should then be dispatched alone; it shares no context with B–D.

Items skipped:
- (none)

**Sub-leaves identified** (argued individually in this run):
- Inside B: `In-circuit anchor derivation is unconditional`: the anchor is computed from `id_initial`, outside the `condition` select, so neither branch can omit it. Closes.
- Inside B: `Anchor input is chain-pinned`: `id_initial` is one of the genesis-table rows (one-hot `sel`, Σ = 1) and is carried through `connect(id_initial, inner_id_initial)`. Closes.
- Inside B: `External anchor check derives from the node's own genesis id`: `abi.rs:186-190` takes `gid_arr` from the caller. Node callers fill it from `A->GetAncestor(0)` (`DeriveAggVerifyInputs`, node_context.cpp:4360-4378), not from the proof. Closes. Defence in depth only: the check is implied by the `id_genesis` PI comparison at `abi.rs:148`.
- Inside C: `Position derivation from the authenticated count`. Closes.
- Inside C: `Exact-k canonical sibling path`. Closes.
- Inside C: `Full-header identifier recomputation` (`pow_hash` preimage covers `ser[..PREFIX_LEN]`, and `PREFIX_LEN == HEADER_LEN == 292`). Closes.
- Inside C: `Receipt checked against a freshly verified aggregate for the named tip`. Closes. The tip may be on any branch; see Notes.
- Inside D: `Store is never a source of served nodes`. Closes.
- Inside D: `No drive or serve before reconciliation`. Closes.

**Context loaded**:
- Docs: `docs/AUDIT-PROCESS.md`, `AUDIT-GUIDE.md`, `AVOIDING-FALSE-POSITIVES.md`, `SECURITY-ISSUE-TEMPLATE.md`; `security-properties.md` (full); `context/specie/TARGET.md`; `missing.md`.
- code-locations entries for the receipt ABI, `history_receipt_verifier*`, `node_context.cpp` receipt/serve/startup items, `history_*` node files, `history_w24.{rs,hpp}`, `canonicity.rs` history items and `gadgets.rs` history gadgets.
- failure-modes l.284-298 (history), l.150-151 (advisory variants), l.453/465 (background workers).
- spec-statements `#hist-leaf-node-bag-def`, `#hist-frontier-append-def`, `#hist-append-rule`, `#hist-receipt-verification`, the aggregate-PI layout (l.321), `#rr-history-archive-authenticated`, and the external-verifier statement at l.201.
- Code read:
  - `prover/validity/src/history_w24.rs` (full) and `header.rs` (`pow_hash`).
  - `prover/fold/specie-fold/src/abi.rs` (60-290 and the receipt tests), `canonicity.rs` (50-106 and 1025-1110), `gadgets.rs` (579-682).
  - `node/consensus/history_w24.hpp` (full).
  - `node/src/consensus/fold/history_receipt_verifier{.hpp,_fold.cpp}` (full).
  - `node/src/node/history_accumulator.hpp` (full), `history_service.hpp` (full), `history_archive.hpp` (140-234).
  - `node_context.cpp`: 585-640, 850-860, 1138-1195, 4335-4400, 4735-4790, 5190-5332.
  - `init.cpp` 490-520 and `rpc/node_rpc.cpp` `gethistoryproof` (3311-3431). `light_serve.cpp` has no receipt path (grep).
  - Vendor: `validity/vendor/PATCHES.md` advisory table and `two_adic_pcs.rs` transcript order.
- Prior run logs: the A entries only. Prior issues: titles, plus `aggregate-serving-selects-by-store-presence-not-verification`.
- Other audits' issue titles, read only to avoid duplicating them: the state-consistency `history-receipt-root-check-is-self-referential-…` and `history-store-rewrite-generation-…` issues, and the native-circuit `node-has-no-native-cap-at-hist-max-height…` issue.

## Argument summary

### B: History anchor re-derivation

**Claim.** Every fold step re-derives `hist_anchor = root(F_1)` from the genesis identifier inside the circuit. Every external verifier also recomputes it from its own genesis identifier and compares it. An adversary supplying aggregate bytes cannot get an anchor accepted that is not root(F_1) of the verifier's pinned genesis.

1. **In-circuit derivation** (`canonicity.rs:1086-1105`, classed production lane; the direct lane at 559-577 is identical):
   - `leaf0 = c_hist_leaf(id_initial)`.
   - `f1 = [leaf0, 0, …, 0]`.
   - `derived_anchor = c_hist_root(f1, one_bits = [1,0,…], count = 1)`.
   - `connect(hist_anchor[i], derived_anchor[i])`.

   This sits outside the `condition` select, so it is enforced at every step on both the base and the recursive branch.

   `c_hist_root` (`gadgets.rs:671-682`) seeds `acc = [DOM_HIST_BAG, count, 0…]` and bag-steps occupied peaks in descending order. That matches spec `#hist-frontier-append-def` ("start with a=[DOM_HIST_BAG,n,0^10] … descending") and native `Frontier::root` (`history_w24.rs:89-95`).
2. **The input is anchored, not floating** (AUDIT-GUIDE §8). `id_initial` is a PI, and:
   - it is equated with the predecessor's `id_initial` (`connect`, l.1055);
   - it is constrained to one row of the compile-time genesis table by `c_pin_network_from_genesis` (safe-bool one-hot, `sel_sum == 1`, `sel·(id_initial − pin) = 0`).

   So the anchor is a deterministic function of a pinned constant.
3. **External check** (`abi.rs:178-192`):
   - under `feature = "history"` (a default feature, which the CMake `specie_fold_build` target uses), require `num_public_inputs` and `pis.len() ≥ HIST_OFF_CLASSED + 12 + 288`;
   - recompute `Frontier::genesis(&c24, gid_arr).root(&c24)`;
   - compare it with `pis[HIST_OFF_CLASSED..+12]`.

   `gid_arr` is supplied by the node from its own block index (`DeriveAggVerifyInputs` / `VerifyAggregateForAncestor`, node_context.cpp:4360-4400: `A->GetAncestor(0)->GetBlockHash()`), not from the proof.

   All accepting paths reach this through `verify_aggregate_impl`:
   - `specie_verify_aggregate`;
   - the daemon `serve_verify` (`server.rs:153, 298`, which call `specie_verify_aggregate`);
   - `specie_verify_history_receipt` (`abi.rs:269`);
   - `verify_aggregate_authenticated_pis`.
4. **Failure modes** l.288 ("root(F_1) not re-derived … or not checked by the external verifier") and l.169 ("optional history block … checked only under a feature flag") were checked. The feature is on in the production build. Without it, the receipt symbol does not exist and the linked node would not build, and the pinned VK still forces the in-circuit derivation.

**Conclusion.** The argument closes. One observation: the external anchor comparison is implied by the `id_genesis` comparison at `abi.rs:148`, because the circuit derives the anchor from that same PI. It is therefore defence in depth. An earlier run noted that this check has no isolating negative test; I am not re-filing that.

### C: Receipt verification

**Claim** (spec `#hist-receipt-verification`). A receipt verifier, given a claimed height h, a full header and a sibling list, must do all of the following against a verified aggregate at a specific tip h_tip:
- set n = h_tip + 1 and require h < n;
- derive the covering peak k, the interval start and the orientation itself;
- require exactly k canonical siblings;
- recompute the id from the header;
- compare against `hist_peaks_latest[k]` of that aggregate.

Adversary: anyone supplying the claim header, path, height or tip choice.

1. **Authenticated frontier.** `specie_verify_history_receipt` first runs `verify_aggregate_impl` on the tip aggregate (`abi.rs:269`). That checks the full proof, the cyclic VD and the PI bindings: tip header id, height, cumulative work, genesis root and id, network and anchor. It then reads the peaks from `pis[HIST_OFF_CLASSED+12 ..]` and the count from `pis[72] + 1` (`abi.rs:231-233`). The count is authenticated, because `verify_aggregate_impl` already compared `pis[72]` with the caller's height. The peaks are F_{h_tip+1}: the circuit appends leaf(id_latest) to F_h, using the bits of `new_height = h` as the entering count (`canonicity.rs:1091-1100`), and exposes the result. `from_authenticated` does not check that unoccupied slots are zero, but receipt verification reads only `peaks[k]` for an occupied k (`covering_peak` skips unoccupied slots), so that does not matter here.
2. **Derived position.** `covering_peak(h)` (`history_w24.rs:97-107`) rejects h ≥ count and walks occupied slots in descending order with contiguous intervals. `verify_leaf_at` (109-119) requires `path.len() == k` (l.111) and sets the orientation from the bits of `h − start`. The prover supplies no position or direction. The native C++ twin `HistFrontier::verify_leaf_at` (`history_w24.hpp:122-142`) is identical, including `path.size() != k` → false (l.127).

   This answers the dispatch prior: the Rust ABI enforces length == k itself. The C++ gate's `≤ HIST_PEAKS` bound only protects the buffer, and the ABI repeats it (`path_len > HIST_PEAKS` → rc 1, `abi.rs:258`).
3. **Canonical siblings.** In the ABI, `word12_from_bytes_le` rejects any limb ≥ p (rc 8, `abi.rs:198-209, 272-274`). In C++, `CheckHistoryReceipt` checks `HistWordCanonical` before packing.
4. **Identifier recomputation.** `verify_receipt` calls `header.pow_hash(c)` (`history_w24.rs:121-125`). Its preimage is `DOM_POW_OUTER ‖ len ‖ ser[..PREFIX_LEN] ‖ pow_digest`, and `PREFIX_LEN == HEADER_LEN == 292` (`header.rs:198-207, 326-327`). Every header byte is therefore bound, and non-canonical roots → `NonCanonicalHeader` → rc 8. The same function is used for the tip id (`abi.rs:151`), and the in-circuit leaf uses the pow-hash groups of `id_latest`. The leaf encoding is the same on both sides: 16 LE 16-bit groups in Rust (`id_groups`), in C++ (`hist_id_groups`) and in-circuit (`c_hist_leaf`).
5. **Specific tip, verified aggregate.**
   - `NodeContext::VerifyHistoryReceiptForTip` (node_context.cpp:5238-5281) does the following:
     - looks up the tip hash under `cs_main`;
     - derives the inputs from the index (`DeriveAggVerifyInputs`);
     - reads the stored aggregate keyed by that hash;
     - selects the VK by `(rulesVersion, RingDepth())`;
     - calls `CheckHistoryReceipt`, which leads to a full re-verification inside the ABI.

     Any race with erase, reorg or store replacement can only make the read or the verify fail, because every input is keyed by one hash and verified in the same call.
   - `gethistoryproof` verifies before serving whenever an aggregate file exists and a verifier is installed. Any nonzero rc → RPC error (node_rpc.cpp:3404-3416).
   - The default tip comes from `LatestAggregateTip`, which re-verifies each candidate (5197-5223).
6. **Fail-closed mapping.** `NullHistoryReceiptVerifier` returns `VERIFIER_UNAVAILABLE`, and the ABI maps a panic to rc 9. ABI rc 2 → `HISTORY_VK_UNAVAILABLE`. All callers treat any nonzero result as failure.
7. **Failure modes l.293-296** were checked one by one: prover-chosen peak or orientation, path length ≠ k, non-canonical siblings or roots, identifier taken from the receipt, unverified tip. None applies.

**Conclusion.** The argument closes. The tip passed to `VerifyHistoryReceiptForTip` may be any indexed block, on any branch (`LookupBlockIndex`). The receipt then truthfully authenticates ancestry relative to *that* tip, and `gethistoryproof` returns the tip id. Whether the node should restrict served receipts to the active chain belongs to l.143 (Light-serving verification), not this item; see Notes. In practice, `ServeProofAtTip` requires the archive's leaf at count−1 to equal hist_leaf(tip), and the archive follows the active tip.

### D: Persisted frontier and archive authentication

**Claim.** A history archive or frontier restored from disk must not be used to verify or serve receipts until it is re-authenticated. The strongest reading of "against a verified aggregate on the active chain" is: every receipt the node serves as authenticated is checked against a verified aggregate, and the restored bytes are never trusted on their own.

1. **The store never feeds the served archive.** `HistoryAccumulator::Recover` (`history_accumulator.hpp:43-75`) does the following:
   - rebuilds `auth` from the captured header ancestry (`RebuildFromHeaders`);
   - loads the store only to decide between extend and rewrite (`StoredPrefixMatches` compares node-for-node, then root and per-level sizes);
   - in every outcome sets `m_archive = std::move(auth)`.

   `HistoryStore::Load` has one caller (grep). Receipts are built from `m_archive` (`BuildReceipt`) and checked against `AuthenticatedRootAt(count)`, which is also `m_archive`. This is the self-referential root check the state-consistency audit filed; it is not re-filed here. Its consequence is that the archive's correctness rests on header-ancestry rebuild plus the per-receipt aggregate verification in C.5, not on that root check.
2. **No drive or serve before reconciliation.** This answers the dispatch prior.
   - The worker is started at node_context.cpp:615, before block-index rebuild and re-activation. However, `DriveHistoryOnce` reads `m_history_target`, which is null until `NotifyHistory`, and returns `Applied` with no action (4762-4770).
   - The first `NotifyHistory` calls in `Startup` come after re-activation: through `UpdateForReorg → DriveFrontier` at l.852, and directly at l.859.
   - `HistoryService::ServeProof*` and `RootAtCount` return nullopt while `!m_has_tip || m_degraded`. `m_has_tip` is set only by a successful drive (`RunDriveLocked`).
   - Separately, the RPC server starts after `Startup` (per the state-consistency finding cited above).
3. **Reorg and partial update.** `OnConnect`/`OnReorg` clear `m_ready` before mutating and restore it only after persistence succeeds. `ServeProof*` take `m_mtx` with `try_to_lock`, so a receipt is never built mid-drive.
4. **Aggregate authentication.** Served receipts pass `VerifyHistoryReceiptForTip` whenever an aggregate is held (C.5), so a header-rebuilt archive that diverged from the aggregate's frontier would yield an RPC error, not a served receipt. `FrontierRootOfAncestry` (the checkpoint gate) also uses the header-derived `RootAtCount` or a header replay, never the store.
5. **No other persisted frontier.** I found no persisted frontier besides the archive. The producer's next fold takes the predecessor frontier from the predecessor proof's PIs, which the cyclic recursion verifies in-circuit.

**Conclusion.** The argument closes for the restored-archive half. The per-receipt aggregate authentication is conditional on an aggregate being stored, which is the labelled exception under Ambiguities.

### A: Upstream advisory coverage

See "Items deferred". Spot checks: GHSA-vrmm (transcript order in `two_adic_pcs.rs` at 273→280 and 406→413), GHSA-hj49 (no lookup tables are registered) and GHSA-vj64 (no `MultiField32Challenger`). All match the recorded dispositions.

**Issues filed**: none. Every step of B, C and D closed after tracing; I found no gap that is not already filed.

**Unanchored findings**: none.

**Out-of-scope observations**:
- `Recover` with an ancestry shorter than the stored count (for example, a captured target below the stored tip after a deep reorg) rewrites the store from scratch. This is a liveness and IO cost only. It affects neither soundness nor what is served.
- `RealHistoryReceiptVerifier::Verify` passes `path_words.data()` with a caller-declared `path_len`. The ABI reads `48·path_len` bytes with no buffer length. The only production caller is `CheckHistoryReceipt`, which packs exactly that many bytes, so this is safe today. External C callers of the exported symbol carry the obligation; this belongs to l.138 (C-ABI buffer-length binding).

**Notes** (related, unlabelled items):
- l.143 (Light-serving verification) and l.146 (Proof-only consumer sufficiency) are touched by two behaviours:
  - `VerifyHistoryReceiptForTip` accepts a tip on any branch.
  - `gethistoryproof` returns `hist_root`, a header-derived bagged root that no aggregate attests as such. A client that checks the receipt against `hist_root` alone would violate spec step (5) ("not a bagged root alone").

  The help text says to bind the covering peak to the aggregate's frontier, so this is documented, not hidden. Neither item is ticked by this run.
- l.106 (Native/in-circuit history encoding agreement): for everything I read, the leaf group order, node and bag tags and merge order match across `history_w24.rs`, `history_w24.hpp` and `gadgets.rs`. I did not argue it in full (no check of Poseidon2 constants or of `hash_two_n12` equivalence), so it is not claimed.

**Items to add to enumeration lists** (proposals only, not applied):
- **To `security-properties.md`**: under l.105, `History worker start gating — the background history worker performs no drive until a post-reconciliation tip is published, and the service serves nothing until a drive succeeds` (it holds today through the null `m_history_target` and `m_has_tip`).
- **To `failure-modes.md`**:
  - Under l.297/465: `Background worker started before reconciliation receives an early tip notification (a connect, reorg or re-activation path calling NotifyHistory/DriveFrontier during Startup) and drives the archive against an unreconciled ancestry.`
  - Under l.296: `Receipt verified against a stored aggregate for an indexed but non-active tip and returned without branch status.`
  - Under l.292: `Served bagged history root presented alongside a receipt as if aggregate-attested, inviting root-only verification.`
- **To `code-locations.md`**:
  - `node/src/node/node_context.cpp` `CBlockIndexAncestry` (4735-4750): off-`cs_main` ancestry reads through `GetAncestor` for the history worker.
  - `NodeContext::NotifyHistory` / `m_history_target` (4752-4760): the worker's target publication, null until the first notify.
  - `NodeContext::HeightOfBlockHex` / `AncestorHashHex`: the tip and claim lookups used by `gethistoryproof`, on any branch.
  - `prover/validity/src/header.rs` `Header::pow_hash` (196-207): the receipt identifier preimage covers all 292 bytes.
- **To `spec-statements.md`**: none new. `#hist-receipt-verification`, `#hist-append-rule` and `#rr-history-archive-authenticated` were sufficient.

**Missing from targets**:
- Upstream advisory material (unchanged from `missing.md`). This is needed to close A: GHSA/RustSec exports for Plonky3/Plonky3, telosnetwork/plonky3, 0xPolygonZero/plonky2 and Telos plonky2_goldibear (or `ADVISORIES.md`), the pristine bases cf7bd91 / 3244adf7, and upstream history after them. Could go under `targets/specie/deps/` or `targets/upstream/`.
- Destination-side and light-client receipt verifiers (bridge consumers and settlement services per `#comp-destination-receipt-aggregate`). They are needed to check that out-of-node receipt consumers apply spec steps (1)-(5) against a verified aggregate rather than the served `hist_root`. They are not in `targets/specie/`; perhaps a separate light-client or bridge-consumer repo.
- A toolchain (`nightly-2026-10-08` cargo) to run two negative tests that would confirm C's exact-k rule end to end through the C ABI: `path_len = k+1` with the last word arbitrary, and `path_len = k−1`, both through `specie_verify_history_receipt` on the KAT fixture (expect rc 8). Today only `history_w24.rs` `receipt_negatives` covers the short-path case.

**Ambiguities / uncertainties**:
- D's wording ("re-authenticated against a verified aggregate") is stronger than the design in `#rr-history-archive-authenticated`, which authenticates against rebuilt header ancestry. The code meets the design. The aggregate check is applied per receipt, but only when an aggregate is stored. `gethistoryproof` with an explicit `tip_id` that has no stored aggregate (or a node run with the `-provemock`/`-verifymock` test flags, which installs no receipt verifier) serves a header-derived receipt with `agg_available=false` and no aggregate check. I judged this not a soundness violation: the node does not accept or attest anything, the response is labelled, and the client must supply and verify the aggregate. If the coordinator reads D as "the node never serves an unverified receipt", it becomes an l.143-style finding and should be re-dispatched there.
