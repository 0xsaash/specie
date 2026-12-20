# Sub-property Audit Run: completeness children (limits, in-circuit release verification, edge values, fold failure classification)

**Batch**: `security-properties.md#completeness-every-node-accepted-block-is-provable`, children 2–5 (lines 137–140).

## Items audited
Readback labels, with the dispatch description echoed:

- **A (Circuit limits cover native limits).** Every count, size, class, bridge-op, release-batch, release proof/VK size and bundle-size limit the node admits is provable.
  - Outcome: the argument closes. Each native limit equals the fold/AIR limit, or is tighter than it.
  - Limits checked:
    - per-tx inputs/outputs: 32/32
    - n_cb: 1..2
    - matured count: ≤ MAXCB on the node, against a bundle cap of 256
    - classes: {128, 256, 512}, with 8c−1 segments
    - bridge ops: ≤ 32
    - release batches: 1..4
    - b_cnt: 1..32, with Σ = n_rel
    - release proof and VK: 512 KiB and 256 KiB
    - bundle: real ≤ ~6.3 MB against the Rust cap of ~12.9 MB
    - daemon frame: 128 MiB
    - response buffers: 512 KiB / 1 MiB
  - No issue.
- **B (Release proofs verifiable in-circuit).** Every release proof the node accepts under the verifier profile and envelope is also accepted by the aggregate's in-circuit release verification.
  - Outcome: the argument closes, with one known exception.
  - Both sides run plonky2 verification of the registrant wrap. They use the same `CommonCircuitData`, the same canonical proof and VK decoding, the same VK commitment, the same `D_release` pin, the same PI count and the same statement binding.
  - The node's native check is the same Rust function the fold uses (`screen::accept_batch_release_inner`). It is strictly stronger only through `reg_pins`.
  - Known exception, recorded once and not re-litigated: the pending rebake (checked-in `release-common.bin` / verifier profile predate the 23/59/62 raise).
  - No new issue.
- **C (Edge-value completeness).** Boundary values (amount extremes, coinbase totals above A_max, limb-carry corners, exact-fill padding, first block, low heights within ring size and AGG_LAG, zero-matured and zero-bridge blocks) are provable when node-valid.
  - Outcome: the argument closes for each listed boundary.
  - Two cases are argued fresh in this run: segment-exact-fill (n_real_segs = 8c−1) and the zero-bridge identity lane.
  - The other cases are re-checked against code and cite prior runs for the carry-range arithmetic.
  - No issue.
- **D (Fold failure classification).** A fold or bundle failure on a node-valid block is never turned into block invalidity, and only node-valid blocks can obtain coverage.
  - Outcome: the argument closes.
  - The fold rc sign contract maps outcomes as follows: negative → retry or reconcile; positive → producer halt.
  - Neither sign reaches `InvalidBlockFound` or `MarkHeaderFailedOnStructuralReject`.
  - The coverage gate only returns `ABORT_UNCOVERED`.
  - Coverage consumed at connect always comes from ancestors that are already natively connected.
  - No issue.

## Items deferred
- None.

## Items skipped with reason
- None.

## Sub-leaves identified
- **Inside A — `Release witness byte caps equal across C++ parse, Rust parse and fold decode`.** The argument closes.
  - C++ `ReadBridgeInSections`: plen ≤ 512 KiB, vlen ≤ 256 KiB.
  - Rust `tx_wire` `MAX_RELEASE_PROOF_BYTES = 1<<19` and `MAX_RELEASE_VK_BYTES = 1<<18`.
  - Fold `vk.rs` `MAX_WRAP_PROOF_BYTES = 1<<19` and `MAX_WRAP_VK_BYTES = 1<<18`.
  - plen/vlen = 0 parses on both sides. The native verify path rejects it (`witness_shape_ok` → `BadReleaseProof` → VALUE_FAIL), and the fold refuses it (decode fails).
  - Under canonical decoding, proof and VK sizes are fixed by the common data and the cap height, so the byte caps are never binding for a verifiable proof.
- **Inside A — `Node-emitted bundle fits the Rust decoder`.** The argument closes.
  - The real bundle is at most:
    - header 7
    - 4 + 4095·(8+48+1440) for the state stream
    - ring: 4 + 48 + 7·48
    - matured: 4 + 2·104
    - bridge: 2 + 32·6101
  - That totals about 6.32 MB, against Rust `MAX_BUNDLE_SIZE` ≈ 12.9 MB (`bundle.rs:53`) and C++ `kMaxBundleSize` (`witness_bundle.hpp:55`).
  - The per-op bridge sizes are identical on both sides (1 + 1612 + 4488 = 6101 = `STREAM2_OP_MAX_BYTES`).
- **Inside A — `Daemon transport carries every node-valid request and reply`.** The argument closes.
  - The request is ≤ 512 KiB (prev) + 292 + a body of ≲ 8 MB + a bundle of ≲ 6.4 MB. That is far below `MAX_FRAME` = 128 MiB (`server.rs:67`).
  - The reply aggregate is ≤ `MAX_AGG_SIZE` = `OUT_CAP` = 512 KiB, and ≤ the client's `kMaxResponseBytes` = 1 MiB (`prover_client.cpp:95`).
  - Whether the real aggregate fits in 512 KiB after the 23/59/62 raise belongs to the sibling "Proof-system ceilings" item. I did not argue it here.
- **Inside A — `MAX_PAYLOAD is never the binding limit`.** The argument closes.
  - With n_in ≤ 512 and segments ≤ 4095, B(h) ≤ ~4.3 MB, which is below MAX_PAYLOAD (33.5 MB) and the 29-bit in-circuit field.
- **Inside B — `Single common-data source per process`.** The argument closes conditionally.
  - Three uses of common data:
    - Native: `canonical_batch_burn_common()`, which in FRI mode 0 is the pinned `release-common.bin` (`pipeline.rs:1130-1151`).
    - In-circuit slot shape: `dummy_batch_burn_wrap().0.common`, source-built via `build()` (`pipeline.rs:858-875`).
    - Fold decode and pre-check: `self.burn_common`, which is the pinned copy (`fold_core.rs:285`).
  - Pinned and source-built are equal only because the node's startup `CheckReleaseProfilePin` (`init.cpp:433-439`) compares the SHA-256 of the source-built common (`abi.rs:771`) to the pin generated from the file.
  - The prover daemon performs no such check itself. It is equal only if it is built from the same tree.
  - Not filed: this is the known-rebake area, and daemon build identity is a different sub-property ("Loaded verifier code is the designated build").
- **Inside B — `Proof shape fixed by common data on both sides`.** The argument closes.
  - Native `VerifierCircuitData{vo, canonical_common}.verify` runs `validate_proof_with_pis_shape` (vendored `plonk/validate_shape.rs:9-27`): proof shape and PI count against the common data.
  - The recursive side uses `add_virtual_proof_with_pis(batch_common)`.
  - Neither side reads degree bits or widths from the proof. The "reads shape from the proof" failure mode applies to the inner Plonky3 batch-burn STARK, whose verifier is inside the registrant's wrap and is pinned by `D_release`. It does not apply to the plonky2 layer the node and the aggregate both verify.
- **Inside B — `FRI grinding and query-index semantics`.** The argument closes.
  - Native: `leading_zeros(canonical_u64) ≥ pow_bits + (64 − 31)` (`fri/verifier.rs:50-58`).
  - Recursive: `assert_leading_zeros(x, pow_bits + 33)` (`fri/recursive_verifier.rs:97-102`), which is a range check to 31 − pow_bits bits.
  - Query index: native `canonical % lde_size` with lde_size a power of two; recursive: low bits.
  - These are the same predicate.
- **Inside B — `VK commitment identical natively and in-circuit`.** The argument closes.
  - `verifier_only_commit_field` (`vk.rs:30-48`) and `c_vk_commit_field` (`gadgets.rs:121-142`) both use `acc = [DOM_VK_COMMIT, cap_len, 0…]` and absorb cap elements then the circuit digest in 12-element chunks.
  - Native requires `claimed_h == canonical cap_height`. In-circuit uses `add_virtual_verifier_data(cap_height)`. So `cap_len = 2^h` on both sides.
- **Inside C — `Segment exact-fill (n_real_segs = 8c−1) is satisfiable`.** The argument closes.
  - Node-valid example: c = 128 with s_real = 1023. The node class is `max(n_in, ⌊1023/8⌋+1) = 128`.
  - `parse_block_body` adds no padding segment (`prove.rs:373-387`).
  - The block AIR has `real = (8c−1)·32` rows, padded to `256c` (`block_tx24.rs:3237-3268`), so a 32-row zero-preprocessed tail always exists.
  - `SFIN` sits on the last real row, with `sfin·next[ISACT] = 0`. Tail rows have ISACT = 0, so every kind flag is 0.
  - At the last real segment, `smlast·(1−next ISACT)·DEL = 0` holds because a node-valid block never ends in a delete: every tx has at least one output, and releases come last.
  - `smlast·(stxe − out·(1−next OUT) − …)` sees `next OUT = 0`.
  - The prior run's "never exact-fill" statement refers to rows, not segments.
  - Bridge exact-fill (32 ops, 4 batches) is covered by the prior run (AIR and wrap tests).
- **Inside C — `Zero-bridge identity lane`.** The argument closes.
  - With no bridge ops, the fold supplies `dummy_bridge_agg` (`fold_core.rs:877-879`).
  - `c_bridge_fold_weld` gates every bridge-agg weld by `bridge_sel = (block_digest ≠ 0)`, and selects `latest = x_entering` otherwise (`gadgets.rs:165-204`).
  - The header bridgeRoot is `bridge_root(reg, null, 0)` on both sides (`fold_core.rs:888-896`; native `BridgeState::BridgeRoot`).
- **Inside C — `Ramp and low heights`.**
  - In-circuit ramp: `srel·(h − (AGG_LAG+1) − d) = 0`, with d a 29-bit value (`block_tx24.rs:4041-4052`). It is gated by `srel`, so blocks at h ≤ AGG_LAG without releases are unaffected.
  - Locks and registrations have no height gate on either side.
  - Coverage is exempt for N ≤ AGG_LAG (`node_context.cpp:4226-4229`).
  - The maturity/ring boundary is enforced by the node invariant `nCoinbaseMaturity == 1 << nRingDepth` (`chainparams.cpp:118`) and argued in the prior ring run.
  - The argument closes.
- **Inside C — `First block`.**
  - H = 1 sends an empty prev (`node_producer_env.hpp:104-108`), which leads to `prev = None`, `r_genesis` and `gid = header.hashPrev`.
  - The base parent triple is `(BASE_FEE_GENESIS, 0, 0)`, both in `prove_step` and in the block AIR's PI check (`fold_core.rs:632-645`), matching native `RequiredBaseFee`.
  - The argument closes.
- **Inside D — `Fold rc sign contract end to end`.**
  - The Rust table is in `fold_rc.rs:72-111`.
  - At the ABI, a caught panic → 15, and `OUTPUT_BUFFER_SMALL` → 6 (`abi.rs:603-665`).
  - In the daemon, framing errors → −10 (`server.rs:231-271`).
  - In the C++ client: `ClassifyFold` (`stateless_fold.hpp:47-55`) and `NodeFoldClient` (bundle or class-derivation failure → −10, `node_fold_client.hpp:60-75`).
  - In the driver: Permanent → `Halted`, Transient → reissue, BundleDecode → Reconcile once and then `Stalled` (`producer_driver.cpp:65-95`).
  - In the node: Halted only logs and sets `m_producer_failed_height` (`node_context.cpp:4955-4962`).
  - The argument closes.
- **Inside D — `No fold-side path marks a block failed`.**
  - The `BLOCK_FAILED_VALID` writers are `InvalidBlockFound` (from `ConnectFromFork` on `ConnectStatus::INVALID` and from `MarkHeaderFailedOnStructuralReject`), RPC `invalidateblock`, regtest `DisconnectTip`, and the persistence graft.
  - The INVALID sources are `OnConnect` → `REJECT_INVALID` (native `BlockCommit`) and the anchor checkpoint gate.
  - `MarkHeaderFailedOnStructuralReject` callers (`node_context.cpp:2897-2934`) are all native checks: bridge ceiling, position, ramp, class = 0, signatures, base fee, `DeriveV9Transition`, ringRoot and executionRoot.
  - None consumes a fold or bundle result. The argument closes.
- **Inside D — `Coverage consumed only for natively connected ancestors`.**
  - `ConnectTip` checks `PassesCoverageGate` and then still runs native `OnConnect` (`chainstate_manager.cpp:775-812`). An uncovered block gets `ABORT_UNCOVERED`, never INVALID.
  - `AggproofVerdict` takes coverage for block N only from ancestors at heights [N−AGG_LAG, N−1] (`node_context.cpp:4217-4290`). Because `pindexNew->pprev == tip`, these are active-chain blocks that are already natively connected.
  - The producer folds only `ActiveBlockId(H)` (`node_producer_env.hpp:82-151`).
  - The argument closes.

## Context loaded
- **Docs:** AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; `missing.md`; `security-properties.md` in full.
- **Prior runs, read as research:**
  - `capclass-select-bounds-aggpi-external-steplink-children.md`
  - `domain-completeness-soundness-paramdomain-parents.md`
  - grep slices of the coinbase, ring, padding, txauth/conservation, basefee and bridge-position runs
- **`failure-modes.md`:**
  - § Release disagreement (lines 200-260)
  - § Completeness gap (lines 296-307)
  - § Verdict-kind / untrusted shape (lines 365-375)
  - § Capacity-class (lines 262-267)
- **`code-locations.md`:** greps for release verifier, bundle, fold ABI/daemon, producer and coverage gate (lines 16-112, 313-391, 1426-1434, 1567-1579, 1667-1670).
- **`spec-statements.md`:** not pulled separately. The rules used here (rule:aggproof, rule:releaseheight, def:capclass, the bridge limits) are restated in code comments and prior runs, and I checked them against the constants directly.
- **Code, node side:**
  - `node/src/consensus/fold/`: `stateless_fold.hpp`, `producer_driver.cpp`, `prover_client.cpp` (ProveBundle, response cap), `witness_bundle.hpp` (bounds), `release_verifier*.{hpp,cpp}` (via code-locations)
  - `node/src/node/node_fold_client.hpp`, `node_producer_env.hpp`
  - `node/src/node/node_context.cpp`: 470-490, 545-560, 2395-2440, 2860-2940, 4200-4290, 4840-5005
  - `node/src/node/init.cpp`: 420-512
  - `node/src/chainstate/chainstate_manager.cpp`: 480-610, 738-830
  - `node/src/chainstate/bridge_state.cpp`: 540-566, 625-705
  - `node/src/chainstate/chainparams.cpp`: 113-123, 214
  - `node/src/consensus/consensus_constants.h`
- **Code, prover side:**
  - `prover/fold/specie-fold/src/`:
    - `fold_rc.rs`
    - `abi.rs`: 590-788
    - `server.rs`: 60-80, 225-275
    - `fold_core.rs`: 55-240, 341-515, 516-667, 668-918
    - `prove.rs`: 255-405, 800-1240
    - `screen.rs` (full)
    - `vk.rs`: 1-300
    - `encoding.rs`
    - `pipeline.rs`: 560-700, 796-1151
    - `bundle.rs`: 1-80, 455-560
    - `gadgets.rs`: 121-204
  - `prover/validity/src/`:
    - `tx_wire.rs`: 760-875
    - `registry_w24.rs` (limits, balance)
    - `air/bridge_block24.rs`: 1-75, 1380-1450
    - `air/block_tx24.rs`: 2445-2460, 3230-3420, 4035-4055, 4200-4240
  - Vendored plonky2:
    - `plonk/circuit_builder.rs`: 1415-1450
    - `plonk/validate_shape.rs`
    - `fri/verifier.rs`: 50-60
    - `fri/recursive_verifier.rs`: 97-102
    - `fri/challenges.rs`: 59-60
  - `prover/fold/vendor/PATCHES.md`

## Argument summary

### A: Circuit limits cover native limits
**Claim (strongest reading).** Take every block the node admits: body parse, native connect, and class ≠ 0. Every count and size it carries must be accepted by every fold-side stage:
- the C++ bundle emitter and decoder
- daemon framing
- the Rust body parser
- `parse_block_body` and the class fit
- bundle decode
- the bridge pre-checks
- the block AIR, the bridge-block AIR and the in-circuit release slots
- aggregate encoding

Adversary: a block producer who chooses a block at every native limit at once.

1. **Per-tx and coinbase counts.**
   - Node: `MAX_INPUTS`/`MAX_OUTPUTS` = 32 (`transaction.hpp:34-37`), n_cb ∈ [1, 2], emission ≤ 2·A_MAX.
   - Rust: `tx_wire.rs:180-181, 329-330` (32/32) and `deserialize_producer_body_batch_v2` (`tx_wire.rs:834-848`: n_cb ∈ [1, MAXCB], amount ≤ A_MAX, emission ≤ MAXCB·A_MAX, emission = Σ).
   - Fold: `fold_core.rs:725-729` (n_cb ∈ [1, MAXCB]).
   - Equal.
2. **Class and segments.**
   - Node class: first c ∈ {128, 256, 512} with c ≥ max(n_in, ⌊s_real/8⌋+1), with matured coins included at connect.
   - Fold: `parse_block_body` refuses only `n_real > load_class || n_real_segs > 8·load_class − 1` (`prove.rs:363-371`). The segment set is cb + matured + in + out + lock + reg + release, the same terms.
   - The C++ emitter pads to `8·load_class − 1` (`AssembleWitnessBundle`). Rust `decode_bundle` bounds the count by `MAX_SEGS` = 4095, and `witnesses_from_bundle` requires `s_paths.len() == segs.len()`.
   - Node-valid ⇒ fits (prior sub-leaf "fold fit = native class test").
3. **Matured.** Node ≤ MAXCB = 2 (`BlockCommit::Connect` 348-381). Bundle `kMaxMatured` = `MAX_MATURED` = 256. `parse_block_body` requires `matured_slots.len() == matured.len()`.
4. **Bridge ops and batches.**
   - Node: `CountBridgeOps` = #v2 + #v3 + #rel ≤ 32 (`bridge_op_ceiling.hpp`); `ReadBridgeInSections`: 1 ≤ nrel ≤ 32, 1 ≤ nwit ≤ 4, 1 ≤ b_cnt ≤ 32, Σ b_cnt = nrel.
   - Rust parse, the same: `tx_wire.rs:531, 541, 856`; `MAX_RELEASE_BATCHES` = 4 and `MAX_BRIDGE_PROOFS` = 32 (`registry_w24.rs:28-46`).
   - Fold: `within_bridge_op_ceiling` (`fold_core.rs:733-738`) and `MAX_BATCHES` = 4 (`fold_core.rs:376`).
   - Bridge AIR: `MAX_OPS` = 32 × `SEG_ROWS` = 64 = 2048 rows fixed, and `MAX_BATCHES` = 4 (`bridge_block24.rs:37-48`).
   - Uniform circuit: 4 batch slots (`pipeline.rs:869-897`).
   - The batch-burn STARK has `BATCH_BURN_ROWS` = 32 = `MAX_BRIDGE_PROOFS`.
   - Equal at every stage.
5. **Release proof and VK bytes.** See the A sub-leaf: identical caps, and canonical decoding fixes the sizes.
6. **Bundle size and transport.** See the A sub-leaves. Every bound is at least the real maximum.
7. **Failure-mode cross-check.**
   - "Circuit limits tighter than node limits" (line 301): none found.
   - "Bundle size or segment bound derived from a different top class" (line 267): both use `TOP_SIG_CLASS` = 512.
   - "Bridge-operation limit differs (1 vs 32)" (line 187): 32 everywhere in code.
   - "Count limit counts a different set" (line 188): the same set (#v2 + #v3 + #rel) natively, in Rust and in-circuit.

**Confirming tests (no toolchain here):**
- A regtest block with 512 inputs, s_real = 4095, 2 coinbase outputs, 2 matured coins and 32 bridge ops split into 4 release batches (3 × 8 + 1 × 8, or 4 × 8), each with a maximal-size canonical wrap proof. Fold it through `NodeFoldClient` → `OP_PROVE_BUNDLE` and assert rc = 0.
- A second block with 30 locks/registrations and 2 releases in 2 batches.
- Fault injection: lower Rust `MAX_SEGS` to 4094 in a copy and confirm that the class-512 exact-fill block returns rc −10 (`CountExceedsBound`), not a block reject.

### B: Release proofs verifiable in-circuit
**Claim.** If `FoldReleaseVerifier::VerifyBatch` returns 0 for a batch at the block's height and network (with the registered vk_commit, burn contract and anchor), then:
- the honest fold's pre-checks pass for that batch, and
- the bridge-block uniform circuit is satisfiable with that proof and that verifier-only data in the batch slot.

Adversary: a registrant choosing any VK whose commitment it registered; a relayer supplying any proof bytes.

1. **Native accept** (`screen.rs:accept_batch_release_inner` via `abi.rs:specie_accept_batch_release_stateless`) requires all of the following:
   - releases 1..32, with `b_cnt == n`
   - amounts within range and cap, and net ≥ FLOOR
   - same chain across the batch
   - registered pins equal to the param words
   - `cfg` = (v1, *, 0…)
   - `chain_id_12(params) == chain_id`
   - canonical proof decode against `canonical_batch_burn_common()`, within 512 KiB
   - `verify_batch_burn_wrap`, which requires:
     - VK length ≤ 256 KiB and ≥ 8
     - `claimed cap_height == canonical`
     - canonical VK decode
     - `commit(vo) == param vk_commit`
     - plonky2 `verify` under the canonical common (shape and PI count validated)
     - `pis.len() == BATCH_WRAP_NUM_PIS`
     - `D_release` suffix = `batch_release_preproc_commitment()`
     - chain, anchor, burn and digest (with `network.domain_limbs(height)`) and count bound
2. **Fold pre-checks** (`fold_core.rs:762-787`): `accept_batch_release_self_cert` is the same function minus `reg_pins`.
   - The anchor comes from the bundle's release registry entry `reg.entry.anchor_state`, built against the registry after same-block registrations and locks. The native `AnchorFor(cid)` reads the same registry leaf after the same-block registrations and locks (`bridge_state.cpp:561-566`, called after lines 585-606).
   - Height (`entering_height`) and network equal the block's.
   - So native accept ⇒ `Foldable`.
3. **Fold decode** (`build_real_bridge_aggregate`, `fold_core.rs:381-395`): the same canonical decoders against `self.burn_common` (the same pinned common). They succeed.
4. **Native pre-verify inside the wrap** (`wrap_bridge_block_uniform_cached`, `pipeline.rs:968-1027`): this verifies against `dummy_data.common` (source-built) and re-checks the PIs. These are the same values as step 1, provided pinned == source-built (B sub-leaf).
5. **In-circuit** (`bridge_block_uniform_circuit`, `pipeline.rs:858-897`):
   - `verify_proof(bp, bvd, batch_common)` is the recursive form of the same plonky2 verification. The FRI grinding and query-index predicates are equal (sub-leaf). The shape is fixed by the common data on both sides (sub-leaf).
   - `bp.PIs[BATCH_NUM_PIS..+8] == d_rel` holds by the same function.
   - The gated equalities (vk_commit, chain, anchor, burn, digest, count) against the stage-1 bridge AIR batch PIs carry the same values the native check bound. The bridge AIR derives them from the same params, registry entry and domain (prior release and bridge runs).
   - The VK commitment gadget equals the native one (sub-leaf).
6. **Assessment.** Native accept ⇒ in-circuit satisfiable, conditional on one equality: pinned release common == source-built common. That equality is enforced by the node's startup pin, and is currently broken by the known pending rebake (recorded once, not filed).
7. **Failure-mode cross-check.**
   - Line 220 (profile mismatch): only the known rebake.
   - Line 221 (registrant VK structural checks with no in-circuit counterpart): the native extra checks are length ≤ 256 KiB, cap height and canonical decode. They only reject, and they constrain bytes that the in-circuit `VerifierCircuitTarget(cap_height)` fixes structurally, so no completeness gap arises.
   - Line 222 (shape read from proof): not applicable at the plonky2 layer.
   - Line 223 (local verifier patch without mirror): `PATCHES.md` lists no FRI verifier change.
   - Line 224 (grinding/query index): equal.

**Confirming tests:**
- `tests/release_native_fold_parity.rs`, run against a registrant VK that is not the dummy's (a different wrap circuit with the same common data), at b_cnt ∈ {1, 32} and with 4 batches.
- After the rebake, assert in a test that `dummy_batch_burn_wrap().0.common.to_bytes() == include_bytes!(release-common.bin)`.
- Fault injection: perturb `standard_recursion_config_kb()` (for example `num_query_rounds + 1`) without rebaking, and confirm the node refuses to start (pin), the daemon's fold returns rc 13 (`StateRootUnreachable`) for any release block, and nothing marks the block invalid.

### C: Edge-value completeness
**Claim.** For each listed boundary, a node-valid block at that boundary has a satisfying witness for every fold stage, and the honest prover constructs it.

1. **Amount extremes.**
   - Amounts are ≤ A_MAX = 2^32 − 1 on both sides, as two 16-bit limbs (prior output-floor run).
   - Amount 0 for coinbase outputs (zero era, zero fees) and single-output txs: no AIR constraint requires a nonzero amount. Commitments are Poseidon2 outputs, so they are nonzero.
   - The registry balance is 4 × 16-bit with final carry 0, which is a u64 identical to the native `checked_add`. Overflow is unreachable below `HIST_MAX_HEIGHT`.
   - Release gross ≤ MAX_RELEASE_AMOUNT = 1e9 on both sides.
2. **Coinbase totals above A_MAX.** Up to 2·A_MAX. Rust parse allows up to MAXCB·A_MAX. The AIR signed carry `kc ∈ [−2048, 2047]` against a needed `[−546, 1]` (prior coinbase run, re-read at `block_tx24.rs:3902-3917`).
3. **Limb-carry corners.** These cite prior runs; I did not re-derive them:
   - conservation `q ∈ [−64, 63]` against a needed `[−36, 32]`
   - realized-fee convolution carries for fee < 2^32
   - base-fee 13-bit carries
   - registry balance carries
4. **Exact-fill padding.**
   - Segment exact fill: sub-leaf (closes).
   - Signature exact fill (n_real = c): no padding signatures. `IS_REAL` padding groups do not enter the folds (prior).
   - Bridge 32/32 ops and 4/4 batches: prior.
5. **First block.** Sub-leaf (closes).
6. **Low heights.** Within the ring size, and within AGG_LAG: sub-leaf (closes).
7. **Zero-matured and zero-bridge.**
   - Zero matured: `has2mat` and `t1_last` force zero MAT segments against an empty pop (prior ring run).
   - Zero bridge: sub-leaf (closes).
8. **Failure-mode cross-check.**
   - Line 162 (terminal-row cells on exact fill): the tail rows are always present, and every kind flag is zero there.
   - Line 167 (coinbase above A_MAX): closed.
   - Line 139 (limb carry): closed.
   - Line 303: every listed case is closed.

**Confirming tests:**
- A class-128 block with exactly 1023 real segments ending in an output, and one ending in a release. Run `trace_check::check_trace` and prove.
- A block at h = AGG_LAG with a registration plus a lock, and at h = AGG_LAG + 1 with a release of that chain.
- A zero-era block (h = 26·210000, regtest forge) with a single amount-0 coinbase output and no txs.
- A coinbase total of 2·A_MAX (two A_MAX outputs) with release fees.

### D: Fold failure classification
**Claim.** No fold, bundle, daemon or ABI outcome for a block causes the node to mark that block, or any block, `BLOCK_FAILED_VALID` or to reject it in submit. Coverage is consumed only for blocks the node has already accepted natively, and a coverage gate failure never marks a block failed.

1. **Fold outcomes.**
   - The Rust signed table (`fold_rc.rs`) gives: BundleDecode → −10, Transient → −11, every deterministic family → 10..19, caught panic → 15.
   - The daemon passes rcs through unchanged, and framing errors give −10.
   - The client returns −1 (`PRODUCER_UNAVAILABLE`) on transport failure.
   - `NodeFoldClient` returns −10 for local decode and class-derivation failures.
2. **Driver** (`producer_driver.cpp`). Its outcomes are: Success → Commit; Transient → reissue; BundleDecode → Reconcile once, then `Stalled`; Permanent → `Halted`; plus `Yielded`, `SystemError` and `Cancelled`. Nothing touches chainstate validity.
3. **Node** (`ProduceBundleUpTo`). The only effects are:
   - logs
   - `m_producer_failed_height`
   - retry scheduling
   - on progress: adoption of verified aggregates, `ReconsiderCoverage`, `ActivateBestChain`
4. **Block-failure writers.** Enumerated in the D sub-leaf. None is reachable from a fold result.
5. **Coverage.** Enumerated in the D sub-leaf: the gate runs before native connect and does not replace it, and the only aggregates consumed are those of connected ancestors.
6. **Failure-mode cross-check.**
   - Line 305, first half: the claim holds.
   - Line 305, second half ("permanent halt where a retry would succeed"): a caught panic in `fold_stateless` maps to 15 (halt), and a positive `OUTPUT_BUFFER_SMALL` (6) also halts. That is liveness, not verdict. It is recorded under out-of-scope observations.
   - Line 372 (failure kind differs by side): not applicable, because fold failures are never verdicts.
   - Line 280 (coverage counted for a block whose native connect has not completed): not reachable, because the gate only consults ancestors of `pprev == tip`.

**Confirming tests:**
- Fault-injection feature: make `fold_stateless` return each `FoldFailReason` in turn (and panic) for a node-valid regtest block. Assert that the block stays the active tip, carries no `BLOCK_FAILED_VALID`, and that `getblockchaininfo` shows a coverage stall rather than invalidity.
- With `-aggproof` on regtest, make the daemon return a positive rc for H = AGG_LAG + 1. Assert that block AGG_LAG + 7 is withheld (`ABORT_UNCOVERED`) and not invalid.

## Issues filed
- None.

## Unanchored findings
- None.

## Out-of-scope observations (not filed)
- **Known pending rebake, recorded once.** The checked-in fold VKs, `docs/spec/verifier-profile.json`, `release-common.bin` and the derived fixtures predate the 23/59/62 recursion-profile raise in the source. As a result:
  - the node's `CheckReleaseProfilePin` fails at startup on value-bearing networks;
  - in the daemon, pinned and source-built release common data would differ, so every release block would be unprovable (rc 13 → halt).

  I did not examine this further.
- **Liveness (`node-liveness`), not verdict.** A caught panic in `fold_stateless` (`abi.rs:651-653`) is always classified `ProveFailedDeterministic` → producer halt, even if the panic was transient.
  - After `Halted`, the producer is retriggered only when the target is set again by a newly connected block or by `RetryWithheldCoverageIfArmed`.
  - At the tip = cov + AGG_LAG stall, this relies on peers' aggregates.
  - It does not make a block unprovable for other honest provers.
- **Regtest only.** With no release verifier installed (no fold library, or neither `-prove` nor `-aggproof`) and `m_require_release_verify = false`, `BridgeState::ApplyBlock` performs no proof check at all. A block whose release proof is garbage is then node-valid but unprovable.
  - Value-bearing networks refuse to start without a verifier (`node_context.cpp:480-485`).
  - This belongs to "Verifier absence never yields acceptance", which is outside this batch.

## Items to add to enumeration lists
Proposals only.

- **To `security-properties.md`:**
  - Under Completeness: `Release common-data identity — the CommonCircuitData the native release verifier and the fold's decode use equals the common data the in-circuit release slots are built for, checked in every process that uses either (node and prover daemon).`
- **To `failure-modes.md`:**
  - Under Release proof binding: `Verifier common data loaded from a pinned artifact on one path and rebuilt from source on another (native screen vs. in-circuit slot), with equality checked only in one process, so a stale artifact or a mismatched daemon build makes every node-accepted release unprovable.`
  - Under Completeness: `Fold-side native pre-check (self-cert release screen) fed a value from the witness bundle (registry anchor) while the node's check reads the same value from its own registry, so a bundle-emitter divergence turns a node-valid release into a fold refusal.` (In this run the two agree.)
- **To `code-locations.md`:**
  - `node/src/node/init.cpp:433-439` (`CheckReleaseProfilePin` gate and its `prove_fri == 0` condition)
  - `node/src/consensus/fold/prover_client.cpp:95` (`kMaxResponseBytes`)
  - `prover/fold/specie-fold/src/fold_core.rs:762-787` (self-cert release pre-check, anchor from bundle)
  - `fold_core.rs:381-395` (release proof decode against pinned `burn_common`)
- **To `spec-statements.md`:**
  - None identified. The rules I cited are already extracted, or are restated in code.

## Missing from targets
- A toolchain (cargo, cmake) to run the confirming tests listed per item. This is already recorded in `missing.md`.
- Nothing new from source.

## Ambiguities / uncertainties
- B: "under the verifier profile" is read as the production verifier profile (FRI mode 0, pinned common). In the current tree the pinned profile is stale (known), so B holds as an argument about the design and the code paths, not about the checked-in artifacts.
- C: the limb-carry and coinbase-carry ranges rely on prior runs' arithmetic, which I re-read at the cited constraint lines but did not recompute. A mock-prover sweep at the extremes listed under C would settle them.
- D: "only node-valid blocks can obtain coverage" is read as "coverage consulted by the node is always for natively connected blocks". Relayed aggregates for unconnected side-branch blocks can be verified and stored. They count only once a descendant is connected, by which time they are connected ancestors.
