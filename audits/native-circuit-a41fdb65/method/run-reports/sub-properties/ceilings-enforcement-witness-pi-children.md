# Sub-property Audit Run: proof-system ceilings, enforcement channels, witness determinism, public-input completeness

**Batch**: four sub-properties from `security-properties.md`:
- `#completeness-every-node-accepted-block-is-provable/proof-system-ceilings-cover-node-limits`
- `#soundness-circuit-acceptance-implies-node-acceptance/every-native-rule-has-an-enforcement-channel`
- `#soundness-circuit-acceptance-implies-node-acceptance/witness-determinism`
- `#soundness-circuit-acceptance-implies-node-acceptance/public-input-completeness`. Its child, component public-input weld completeness, is argued inside D but was not labelled.

## Items audited

- **A (Proof-system ceilings cover node limits): the argument closes.**
  - Every trace height is fixed per capacity class or per component, never per block:
    - block STARK: 2^15, 2^16 and 2^17 rows for classes 128, 256 and 512
    - bridge block: 2^11
    - ring: 4 or 8 rows
    - work: 8 rows
    - wrappers: at most 2^19, asserted
    - fold: at most 2^17, asserted
  - Every LDE and quotient domain stays at or below the KoalaBear 2^24 two-adicity limit.
  - The node's class bound `floor(s/8)+1 <= c` equals the fold's padding target `8c - 1` exactly.
  - The aggregate size fits `MAX_AGG_SIZE` even under a worst-case scaling to the 23/59/62 profile.
  - No issue.
- **B (Every native rule has an enforcement channel): the argument closes relative to the node.**
  - Every activated block passes native `BlockCommit::Connect` (`ConnectTip` → commit sink → `Connect`), and coverage is only an extra gate. Every native reject condition is therefore a native obligation on every node path that uses a proof.
  - I spot-checked the circuit channels for the "VK shape" rows of `REJECT-REASON-CHANNELS.md` and found them in the AIR.
  - The native-only residue (header ASERT/MTP/future time/`payloadRoot`, registration envelope, `WeakConfig`/`UnknownVk`, `MAX_PAYLOAD`, `n_tx` bound) holds only for the node. Proof-only readers are not covered (documented INV-EXACTNESS).
  - No new issue.
- **C (Witness determinism): the argument closes.**
  - Every block-proof public input the fold consumes is either welded to a header field the node recomputes (state, ring, execution and bridge roots, base fee, height, network, nBits) or carried from authenticated prior state.
  - The two carried values not in the block's own header, `payload_len` and `block_load`, are functions of the execution-root-committed operation list plus `has2`. That list is ring-root-bound.
  - The op-class selectors are free witness columns on real rows. They are bound only through the execution root, the ring leaf and the signatures. The known instance of that freedom escaping is the existing matured-position issue, which I did not refile.
  - No new issue.
- **D (Public-input completeness): the argument closes; one evidence-gap issue filed (Info).**
  - Every value the node reads from an aggregate is a public input bound in-circuit: genesis root and id, tip state root, tip id, cumulative work, height, network, history anchor and peaks.
  - In each production composition every component public input is welded, re-exposed, or bound inside its own AIR.
  - The graph-based weld gate does not run on those compositions, and their substring manifest misses live welds. Filed as `production-fold-compositions-outside-graph-pi-weld-gate`.

## Items deferred
- None of A-D.
- Narrower follow-ups, suggested below under list additions, not deferrals:
  - the native release verifier's public-input binding (the sibling `#release-proof-and-public-input-binding-agreement`), which I only spot-checked on the prover-side mirror;
  - a full row-by-row check of every "AIR" channel in `REJECT-REASON-CHANNELS.md` (most are covered by ticked validtx/state siblings).

## Items skipped
- None.

## Sub-leaves identified
- **Inside A: `Block-proof trace height is a function of the class only`.**
  - `parse_block_body` pads segments to `8·class − 1` and signatures to `class` (`prove.rs:405-436`).
  - `forced_rows = max(segs·(depth+2), n_tx·GROUP).next_pow2 = 256·class` (`block_wots24.rs:291-295, 523`).
  - The wrap fixes `degree_bits` as a circuit constant from the class sample (`wrap.rs:215, 238`).
  - The argument closes.
- **Inside A: `Node class bound equals the fold's padding capacity`.**
  - `block_capacity_load = max(n_in, floor(s_real/8)+1) <= c` is equivalent to `s_real <= 8c−1` and `n_in <= c` (`consensus/ledger.hpp:86-109`).
  - The fold refuses only `n_real > class` or `n_real_segs > 8·class−1` (`prove.rs:405-411`).
  - The argument closes.
- **Inside A: `No per-block proof-system refusal`.**
  - The trace has at least 2 rows (PLONKY3 #4): the smallest trace is ring depth 3 at 4 rows.
  - `log_quotient_degree` is a property of the AIR. Op kinds enter only through witness columns, and the preprocessed table depends only on the canonical seg-0 coinbase marking.
  - Proof size is a function of common data only.
  - The argument closes.
- **Inside B: `Every proof-relying node path re-executes native connect`.**
  - Activation: `ChainstateManager::ConnectTip` → `CoinStateCommitSinkGraft` → `BlockCommit::Connect` (`block_commit.cpp:66-120`: parse, signatures, prescreen, then apply).
  - Coverage: `AggproofVerdict` only adds a gate. History receipts and membership serving use the native chain.
  - The argument closes for the node.
- **Inside C: `Op-class selectors are witness, bound only through commitments`.**
  - `BlockAir::preprocessed_trace` marks only the segment-0 coinbase (`SCB`) and the row layout (`block_tx24.rs:3236-3271`). The fold maps a seg≥1 `CoinbaseInsert` to `OutputInsert` before building the preprocessed table (`fold_core.rs:826-827`), and the wrap evaluates canonical ops (`pipeline.rs:1503-1504`).
  - `DEL`, `INS`, `MAT`, `OUT`, `SLOCKW`, `SREGW`, `SRELW` and `SCB2` are therefore prover-chosen witness, constrained only by the grammar gates (`block_tx24.rs:3374-3421`) and by the execution-leaf op tags, the ring leaf and the signature digests.
  - The argument closes conditionally on leaf injectivity (sibling) and on the grammar gates. The known escape is filed: `block-air-matured-insert-position-unconstrained-exec-root-off-p5`.
- **Inside D: `Unconsumed block-wrap PIs are bound in-AIR`.** Emission, `AIN`/`AOUT`, owner digest, `spent_cin`, message digest and fee digest are not consumed by the classed fold. Each is constrained in-AIR (see D below). The argument closes; nothing records it.

## Context loaded
- **Docs:** AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; `security-properties.md` (full); `failure-modes.md` lines 1-12 and 288-330 (enforcement channel, completeness, soundness, ceilings, public input, selectors, scans); `missing.md`.
- **Prior run logs, read as research:** `domain-completeness-soundness-paramdomain-parents.md`, plus grep hits in `completeness-limits-release-edge-foldclass-children.md`, `capclass-select-bounds-aggpi-external-steplink-children.md` and `bridge-capclass-aggpi-history-parents.md`. Existing issue list.
- **Target docs:** `docs/security/REJECT-REASON-CHANNELS.md`, `formal/docs/raw-witness-inventory.md`, `prover/fold/docs/fold-prover-interface.md` §8, `prover/fold/vendor/PLONKY2-MODIFICATIONS.md` #8-#11, `prover/validity/vendor/PLONKY3-MODIFICATIONS.md` #4, `node/specs/PROOF-HANDLING-SPEC.md:303`, `conformance/regtest/fold_vk.json`, the aggregate KAT size, `conformance/rebake_provenance.json`.
- **Code, prover/fold:**
  - `config.rs` (production FRI triple 4/62/16)
  - `fold_core.rs` (170-420 bake and asserts, 660-1000 `fold()`)
  - `pipeline.rs` (363-376, 839-920, 1026-1045, 1480-1760)
  - `prove.rs` (160-470 `parse_block_body`, 1000-1110 native batch check)
  - `canonicity.rs` (676-1206 classed builder)
  - `gadgets.rs` (165-233)
  - `wrap.rs` (201-262, 595-690)
  - `encoding.rs`, `sample_cache.rs:140-185`, `abi.rs:55-290`, `testkit.rs:1840-2035`, `work_inline_lab.rs`
  - tests `fold_step_pi_weld_gate.rs` and `bridge_pi_weld_gate.rs`
  - vendored `plonky2_goldibear/plonky2/src/plonk/circuit_data.rs:120-160` and `hash_types.rs` serialization
- **Code, prover/validity:**
  - `config.rs`
  - `air/block_wots24.rs` (285-380, 500-530)
  - `air/block_tx24.rs`: PI layout 2795-2840 and 3003-3123, preprocessed 3230-3271, grammar 3370-3480, occupancy 3636-3668, fee/emission 3915-3940, PI reads 3312-3330, NOUT gates 3686-3690
  - `air/bridge_block24.rs` (36-75, 1345-1430)
  - `air/work24.rs`, `exec_root.rs`, `state_machine.rs` (capacity class)
  - vendored `koala_bear.rs`, `p3-uni-stark/src/prover.rs`
  - tests `op_sequence_shape_soundness.rs`, `pq_w24_constraint_extract.rs` (grep)
- **Code, node:** `consensus/ledger.hpp:41-116`, `src/consensus/block_shape.hpp`, `src/ledger/ledger_abi.cpp:180-200`, `src/chainstate/block_commit.cpp:66-120`, `chainstate_manager.cpp` (ConnectTip grep), `node_context.cpp` (AggproofVerdict grep), `node/frontier_follower.hpp`, `consensus/fold/*` (grep).

## Argument summary

### A: Proof-system ceilings cover node limits

**Claim (strongest reading).** Take every block the node accepts, including the largest one (top class, full segment and signature load, 32 bridge ops, 4 batches) and the smallest (one coinbase, no transactions, no matured coin, no bridge ops). For each, every proof the honest prover must produce fits the fixed ceilings:
- KoalaBear two-adicity 24 on every LDE and quotient domain;
- the plonky2 wrapper and fold degree-bit pins;
- the Plonky3 minimum of 2 rows;
- the recursion circuit sizes;
- the proof and aggregate byte caps.

No ceiling may depend on block content in a way that fails a node-valid block.

1. **Block STARK height is class-determined.**
   - `parse_block_body` rejects `n_real > class` or `n_real_segs > 8·class − 1`. It then pads signatures to `class` and segments to exactly `8·class − 1`, using input/output pairs and one trailing input (`prove.rs:405-436`).
   - With `STATE_DEPTH = 30`, `h = 32` rows per segment: `real = (8c−1)·32 = 256c − 32`, and `n_tx·GROUP = 256c` (`multi_wots_batch24.rs:94`). So `forced = 256c` (`block_wots24.rs:291-295, 521-525`), which gives 2^15, 2^16 and 2^17 rows.
   - The fold proves it with the fold FRI config (`make_config2`, `PROD_LOG_BLOWUP = 4`), so the LDE is at most 2^21 and the quotient domain at most 2^(17+lqd), with lqd ≤ 4 required by the prover's `get_evaluations_on_domain`.
   - Both are at most 2^24 (`koala_bear.rs:67`). The extension generator calls in `wrap.rs` (`lh + 1 ≤ 22`) are at most `EXT_TWO_ADICITY = 27`.
2. **The node's class bound matches the padding capacity exactly.**
   - Node: `block_capacity_load = max(n_in, floor(s_real/8) + 1)`, where `s_real` counts coinbase, inputs, outputs, v2, v3, releases and matured. The class is the smallest `c >= load` (`consensus/ledger.hpp:86-109`).
   - `floor(s/8)+1 <= c` is equivalent to `s <= 8c − 1`, and `n_in <= c`. These are exactly the fold's acceptance conditions, so every node-admitted block fits its class's fixed shape. The top class, 512, gives the 2^17 maximum.
3. **Wrapper and fold sizes are pinned at bake, independent of the block.**
   - Each class wrap circuit is built once from a sample of that class's fixed shape. The proof's `degree_bits` becomes a circuit constant (`wrap.rs:215, 238`), and every real proof of that class has the same `degree_bits` by step 1.
   - `assert_wrapper_rows_bounded` caps every wrapper (class wraps, work, ring, bridge block, batch burn) at 2^19 (`fold_core.rs:226-236, 299-305`). With outer `rate_bits = 4` (`circuit_data.rs:129`) that is an LDE of 2^23, and with `max_quotient_degree_factor = 8` a quotient domain of 2^22.
   - The classed fold is asserted at most 2^17 (`canonicity.rs:1189-1203`).
   - Whether these assertions still hold after the 23/59/62 raise is part of the known pending rebake. A failure there is a bake-time panic for every block, not a per-block completeness gap.
4. **Smallest shapes clear the minimum-row refusal.**
   - The smallest class block STARK is 2^15.
   - Ring AIR: `trace_rows(depth) = max(2, depth.next_pow2)` gives 4 rows for regtest (depth 3) and 8 for main/test (depth 7) (`ring24.rs:49`).
   - Work AIR: `HP_ROWS = 8` (`pipeline.rs:171`).
   - Bridge block: a fixed 2048 rows for 0 to 32 ops (`bridge_block24.rs:41-48`).
   - So the Plonky3 `trace.height() >= 2` guard (PLONKY3 #4) never fires.
   - A zero-bridge block uses the baked dummy bridge aggregate (`fold_core.rs:870-873`).
5. **Byte caps.**
   - Plonky2 proof size depends only on common data, so it is the same for every block.
   - The regtest KAT aggregate is 415,457 B at 21 challenges and 54 queries. Worst case, scaling the whole proof by (59/54)·(23/21) gives about 497 KB, under `MAX_AGG_SIZE = 524,288` (`encoding.rs:17`). Per-query scaling gives about 460 KB, which agrees with the "~447 KB" in PROOF-HANDLING-SPEC.
   - The release batch wrapper (2^15) is smaller than the aggregate, so it fits `MAX_RELEASE_PROOF_BYTES`.
   - Felts serialize as 4 bytes (`hash_types.rs:74-80`).
6. **Gaps.** None that depend on the block.
   - Residual fragility, not filed: no bake-time assertion checks that an encoded aggregate fits `MAX_AGG_SIZE`. Only the fold degree-bit pin protects it, and only indirectly.
   - Suggested check after the rebake: assert `encode_aggregate(sample).len() <= MAX_AGG_SIZE` in `gen_fold_vk`.

### B: Every native rule has an enforcement channel

**Claim.** For each node reject condition, at least one of these holds:
- an AIR or fold constraint enforces it;
- the VK-committed shape enforces it;
- the node enforces it natively on every path whose verdict uses a proof.

1. **The native channel is universal for the node.**
   - Every block the node activates passes `ChainstateManager::ConnectTip` → commit sink → `BlockCommit::Connect`. That path parses, verifies signatures, prescreens (bridge ops, expiry, release height, registration envelope) and then applies (`block_commit.cpp:66-120`). Header rules run in `ContextualCheckBlockHeader` (prior run).
   - `AggproofVerdict` gates coverage. It is never a substitute for connect.
   - There is no assumevalid or assumeutxo path for Specie blocks. The Bitcoin-shell `chainparams.cpp` assumevalid data is for the anchored Bitcoin chain.
   - History receipts and membership serving (`FrontierFollower`) derive from the natively connected chain.
   - So every node reject condition is enforced natively on every node path that uses a proof.
2. **Circuit channels, spot-checked against `REJECT-REASON-CHANNELS.md`.**
   - `MalformedNoInputs`/`NoOutputs` ("VK shape"). These are AIR grammar gates, not preprocessed shape:
     - `next.OUT · (1 − DEL − OUT) = 0`;
     - `smlast · (1 − next.ISACT) · DEL = 0` and `last · ISACT · DEL = 0`;
     - `stxe` only at an output run end or a lock end;
     - `sfin · (TXIDX − TXEND − stxe) = 0` (`block_tx24.rs:3374-3421, 3521`).
   - `BridgeLockInvalidOutputs` / `BridgeRegisterInvalidOutputs`: `stxe · SLKTX · (NOUT − 1) = 0` and `stxe · SRGTX · (NOUT − 1) = 0` (`block_tx24.rs:3689-3690`). The comment in `op_sequence_shape_soundness.rs:121` calls the lock case a witness-gen abort, but the AIR gate exists.
   - `BridgeTxNotLast`: `stxs · anybrg · (1 − SLKTX − SRGTX) = 0` (3411).
   - Release ordering: `stxs · anyrel = 0` (3413).
   - `ReleaseAtRampHeight`: `srel · (h − (AGG_LAG+1) − d) = 0` with `d` range-bound (4042-4051).
   - The "VK shape" label in the doc is misleading: op kinds are witness columns, not preprocessed. The enforcing gates are AIR gates, so a channel exists.
3. **Native-only residue: no circuit channel; native obligation holds.**
   - header ASERT nBits, MTP-11, future time, `payloadRoot`;
   - registration envelope, `WeakConfig`, `UnknownVk`;
   - `MAX_PAYLOAD`, `n_tx <= 0xFFFF` (existing issue `producer-body-tx-count-bound-only-in-cpp-parser`).

   Step 1 makes these sound for the node. For a proof-only consumer they are unenforced. That is the documented INV-EXACTNESS division (prior parent run, ambiguity noted), not a node disagreement.
4. **Gaps.** None new. Every listed "AIR" row was not re-traced here; most belong to ticked validtx, state and coinbase siblings.

### C: Witness determinism

**Claim.** Fix a node-valid header H and its parent aggregate. Every prover-free witness dimension that can change a consensus value the fold consumes or carries must also change a header-bound or signature-bound commitment. A valid step proof for H therefore carries exactly the node's post-state.

1. **Consumed block-proof PIs** (`canonicity.rs:707-1182`):
   - `r_old` is welded to the carried root.
   - `r_new`, `op_digest`, `PI_FEE` (4 limbs) and the bridge-op digest go into `bridgeRoot`. These are welded to header `stateRoot`, `executionRoot`, `baseFee` (high limbs zero) and `bridgeRoot`.
   - `ccb`, `ccb1·has2`, `mcb0`, `mcb1·has2mat` go into the ring leaves. Those are welded to the ring path from the carried ring root and to header `ringRoot`.
   - `PI_HEIGHT` is welded to the canonical bits of the fold height.
   - `PI_NETWORK` is welded to the carried network, which the genesis pins.
   - The parent triple is welded to the carried triple.
   - `payload_len` and `block_load` are carried forward.
   - The preprocessed commitment is welded to the canonical one.
2. **Values outside the block's own header.** Only `payload_len` and `block_load` are consumed without being in header N. In-AIR:
   - `payload_len = VSACC + stxe·vsize + framing(has2) + RELACC·RELEASE_VBYTES`.
   - `block_load = max(NINACC, ceil(SEGACC/8))`, fixed by a 3-bit remainder and two 13-bit non-negative differences.
   - Both are functions of the segment layout and `has2` (`block_tx24.rs:3636-3664`). The raw-witness inventory finds no free cell under fixed op selectors (allow-listed decompositions only).
3. **Op layout is the one free dimension the scans assume fixed.**
   - Op-class selectors are witness (sub-leaf).
   - Each non-coinbase segment's class is folded into `executionRoot` through its op tag (0-5), `tx_index` and slot (`public_inputs_fee_msgs_active_slots`, `block_tx24.rs:3032-3061`; welded at 3817).
   - The second coinbase is bound through `has2`/`ccb1` into the ring leaf.
   - Transaction grouping and counts enter the signed digests (`NIN`/`NOUT` = `HCNT`, 4294-4295).
   - So, under Poseidon2 collision resistance, H fixes the op layout up to layouts whose execution root no node body produces. That is the strict-soundness class already filed as `block-air-matured-insert-position-unconstrained-exec-root-off-p5`.
4. **Fold-level witnesses.**
   - The class selector does not reach any consumed PI (existing issue `fold-class-selector-not-bound-to-smallest-fitting-class`).
   - The `condition` bit with 0 yields a base step at height 1.
   - Ring siblings are bound by the carried root.
   - The inline work row is fixed by division uniqueness (ticked PoW sibling).
   - `pow_words` are bound by `id_latest`.
3–4 close the argument. No new gap.

### D: Public-input completeness (and its child, weld completeness)

**Claim.** Every value the node takes from a proof is a public input bound in-circuit to the value it claims. In every fold composition, each component public input is welded, re-exposed or explicitly waived.

1. **What the node reads** (`abi.rs:104-195, 205-283`; the C++ side uses only return codes, `consensus/fold/aggregate_verifier_fold.cpp`, `history_receipt_verifier_fold.cpp`):

   | Value read | Bound in-circuit by | Checked against |
   |---|---|---|
   | `initial_root` | connect to inner; base case `r_in = initial_root = block r_old` (`canonicity.rs:1029-1035`) | node genesis root |
   | `r_latest` | `= new_root =` header stateRoot | tip header |
   | `id_initial` | connect to inner; base case `= hashPrev` | genesis id |
   | `id_latest` | `= c_pow_hash_combiner(pow_words)` | tip `pow_hash` |
   | `cum` | 17-bit carry chain from inline work | native cumulative work |
   | `height` | `= condition·inner + 1` | node height |
   | `network` | inner connect + genesis pin + block `PI_NETWORK` | `network_of_genesis` |
   | history anchor | derived from `id_initial` | `Frontier::genesis` |
   | history peaks | `c_hist_append` exit | receipt path |

   The cyclic VK data is checked by `check_cyclic_proof_verifier_data`. All are bound.
2. **Classed-fold components.**
   - **Block wrap:** 166 block-AIR PIs plus 8 preprocessed-commitment PIs.
     - Consumed: see C.1.
     - Not consumed: emission (24-25), `AIN`/`AOUT` (38-41), owner digest (54-65), `spent_cin` (66-77), message digest (78-89), fee digest (94-105). Each is bound in-AIR: `ERA2` emission 3926-3934; accumulators 3770-3773; `OWD`/`MSGD` 3882/3892 together with the embedded WOTS/XMSS (`block_wots24.rs:373-380`); `FEED` 3870; `scin` 3899. The node does not rely on any of them.
     - The wrap exposes every STARK PI and uses the same targets in the transcript and the constraint evaluation (`wrap.rs:251-260, 601`).
   - **Bridge aggregate:** all 76 PIs are consumed under `bridge_sel` (`gadgets.rs:165-233`).
   - **Inner cyclic proof:** every carried PI is connected. Its history anchor is not connected, but it is deterministically re-derived from the connected `id_initial`.
   - **Work and ring:** inline. Every statement value is welded.
3. **Stage-2 bridge circuit** (`pipeline.rs:839-920`).
   - Stage-1 PIs: the core roots and the network and height PIs are re-exposed. Batch fields are welded to the batch proofs, gated by `active`. `d_bb` is pinned.
   - `active` is boolean, `(1 − active)·count = 0`, `BSEL ⇒ active`, and `active ⇒ count ≥ 1` (`bridge_block24.rs:1351-1421`).
   - Batch proof PIs: the 49 statement PIs are gated-welded and the 8 `d_rel` are pinned.
   - The compressed wrap re-exposes all of stage 2 (`pipeline.rs:1036-1041`).
4. **Gap (filed, Info).** The graph-based weld gate (`pi_weld_unbound`) runs only on test-kit compositions. The production classed fold is covered only by a substring manifest. That manifest omits the parent-triple, carried-triple, history and `c_bind_bridge_domain` welds, and records no waiver for the unconsumed block-wrap PIs. Stage 2 and the compressed wrap have no weld gate at all.

## Issues filed
- `/workspace/audits/native-circuit/issues/plausible/production-fold-compositions-outside-graph-pi-weld-gate.md` (Info, verification gap; anchored on D's child)

## Unanchored findings
- None.

## Out-of-batch findings
- Known, recorded once: the pending rebake (fold VKs, `verifier-profile.json`, derived fixtures predate 23/59/62). `conformance/regtest/fold_vk.json` still shows 57/54/21ch.
- **Stale test comment.** `prover/validity/tests/op_sequence_shape_soundness.rs:121` says a 2-output v2 lock is a witness-gen abort only. The AIR gate `stxe·SLKTX·(NOUT−1)` (`block_tx24.rs:3689`) does enforce it. The test exercises the honest builder, so the actual gate has no negative test there. Not filed.
- **Stale size table.** `prover/fold/docs/fold-prover-interface.md:339` says "Inner block circuit 2^18 rows". The production formula gives 2^17 at the top class. The 2^18 figure may count something else. No consensus effect.
- **Misleading channel labels.** `docs/security/REJECT-REASON-CHANNELS.md` labels `MalformedNoInputs`/`NoOutputs`/`Bridge*InvalidOutputs` as "VK shape". Op kinds are witness columns, not preprocessed. The enforcing channels are AIR grammar gates. This is a documentation inaccuracy only.

## Items to add to enumeration lists
- **To `security-properties.md`:**
  - Under Completeness: `Aggregate byte size fits MAX_AGG_SIZE — the encoded aggregate under the designated recursion profile is no larger than the node's consensus decode cap, checked at bake.`
  - Under Witness determinism: `Op-class selectors are bound by commitments — every op-class assignment the block AIR grammar admits on real rows yields an executionRoot/ring leaf/signature set that some node-valid body produces.`
- **To `failure-modes.md`:**
  - `Determinacy or free-witness scan assumes op-class selectors fixed on real rows (structure premise) and runs at a non-production segment count, so op-layout freedom is never analysed.`
  - `Proof byte size grows past a consensus decode cap after a recursion-profile change, with no bake-time size assertion.`
  - `Reject-channel documentation labels a constraint as VK-committed shape when the governing columns are witness (prover-chosen), so channel audits look for the wrong mechanism.`
- **To `code-locations.md`:**
  - `prover/fold/specie-fold/src/testkit.rs:1848-2035` (`track_component`, `pi_weld_unbound`, `PI_WELD_WAIVERS`)
  - `prover/fold/specie-fold/tests/fold_step_pi_weld_gate.rs` (classed-fold substring manifest)
  - `prover/fold/specie-fold/src/pipeline.rs:839-920, 1030-1045` (stage-2 uniform and compressed bridge compositions)
  - `prover/fold/specie-fold/src/fold_core.rs:226-305` (wrapper row cap); `canonicity.rs:1189-1203` (fold degree pin)
  - `prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/circuit_data.rs:120-156` (recursion profile constants)
  - `prover/fold/specie-fold/src/encoding.rs:17` (`MAX_AGG_SIZE`)
  - `formal/docs/raw-witness-inventory.md` (determinacy evidence and its premises)
- **To `spec-statements.md`:**
  - `prover/fold/docs/fold-prover-interface.md` §8 designated verifier profile table (row counts, query counts, two-adicity 24)
  - `node/specs/PROOF-HANDLING-SPEC.md:303` aggregate size row

## Missing from targets
- A toolchain to run `fold_step_pi_weld_gate` after deleting a weld, to measure the post-raise fold and wrapper row counts, and to encode a post-raise aggregate. These would confirm the A size estimate and the D gap. This is the same toolchain gap already recorded in `missing.md`; no new source is missing.

## Ambiguities / uncertainties
- **B scope.** For B I read "every path that relies on the proof" as the node's paths. Proof-only consumers (light clients, external spend layers) do not get the native-only residue. That residue is documented by design (INV-EXACTNESS).
- **A size estimate.** The A size estimate is analytic: the KAT size scaled to the 23/59/62 profile. Only a rebake plus encode can confirm it.
