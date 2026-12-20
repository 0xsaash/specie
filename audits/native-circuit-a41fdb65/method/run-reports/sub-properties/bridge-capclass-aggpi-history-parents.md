# Sub-property Audit Run: bridge / capacity-class / aggregate-PI / history parents

**Batch**: four top-level internal nodes of `security-properties.md`: `#bridge-operation-agreement`, `#capacity-class-agreement`, `#aggregate-public-input-binding-agreement` and `#history-accumulator-agreement`. Each is argued as a parent: I argue the parent's claim, check the glue code that joins its children, and judge whether the children as written compose to the parent. The children themselves were not labeled and are not reported as audited.

## Items audited
- A (Bridge operation agreement: registration, lock and release are accepted by the node if and only if the circuit accepts them, with the same registry, reserve and nullifier effects). The argument closes at the parent level.
  - **Effects agree.** Both sides compare against the same header `bridgeRoot`, with the identical formula `h2(h2(h2(reg,null),[DOM_BRIDGE_ROOT,0..]),bd)`:
    - Native: `registry_tree.hpp:bridge_root` via `BridgeState::BridgeRoot`, checked in `BlockCommit::Connect` (`block_commit.cpp:187-191`).
    - Circuit: `gadgets.rs:c_bridge_root` via `c_bridge_fold_weld`, welded to the header in `canonicity.rs:1122-1130`.
  - **Glue checked.** Entering roots, genesis pins, the zero-digest identity branch, the `bd_in=0`/`bd_out=digest` binding, network and height domain binding, and the per-slot release-verification binding (VK commitment, common data, `D_release`). All agree.
  - **What remains.** The "iff" for verdicts rests on the per-op children. The circuit attests operations, not the `payloadRoot`-committed bytes, so ramp-height releases and garbled committed batch witnesses are further body-variant instances (see Ambiguities).
  - No issue filed.
- B (Capacity-class agreement: the node's load computation and class bound match the circuit's provable classes). The argument closes.
  - The node's `L_cap = max(n_in, floor(s_real/8)+1)` with class ∈ {128,256,512} (`ledger.hpp:block_capacity_load/class`) fits a class exactly when the fold's `n_sigs ≤ c ∧ n_segs ≤ 8c-1` holds (`prove.rs:356-371`), with the same term set.
  - The pinned fold VK bakes all three classes (`fold_core.rs:250`; `conformance/*/fold_vk.json` "classes": [128,256,512]).
  - Class choice in-circuit is a free one-hot selector, not forced to be the smallest. That is harmless because no consensus value depends on it (`PI_BLOCK_LOAD` is computed from real counts, `block_tx24.rs:3633-3664`).
  - No issue filed.
- C (Aggregate public-input binding agreement: the aggregate's public inputs bind to the node's own chain, so a verified aggregate attests exactly the post-state the node computes). The argument closes.
  - Every production verify path (in-process `FoldVerifier`, daemon `serve_verify`, adoption in `ProduceBundleUpTo`, relay ingest) goes through `verify_aggregate_impl`.
  - That function binds genesis root and id, tip `stateRoot`, tip `hashPow`, cumulative work, height, `network_id` and `root(F_1)` against values the node derives from its own index (`DeriveAggVerifyInputs`). The VK is pinned, which pins the cyclic VD and the PI count.
  - The remaining tip roots (ring, execution, bridge, baseFee) are bound through `hashPow` over the in-circuit-welded header.
  - One gap was filed as Info: mainnet has no row in the fold genesis table, so every mainnet aggregate fails closed.
- D (History accumulator agreement: the history frontier the aggregate exposes equals the frontier the node computes). The argument closes.
  - Leaf, node, bag, append and root are identical across C++ `history_w24.hpp` / `history_archive.hpp`, Rust `history_w24.rs` and the in-circuit `c_hist_*` (`gadgets.rs`). The tags are equal, as are the count-bit occupancy, the `F_1` base and the 2^24 bound.
  - The leaf sequence is forced equal by `hashPrev` chaining, the verifier-checked genesis id and the tip id.
  - No issue filed.

## Items deferred
- None. Note that A was argued at the parent and glue level only. Each of its 8 direct children, the 9 release sub-children and 3 deeper ones still needs its own dispatch. The parent argument is conditional on them. That is the nature of a parent node, not a deferral.

## Items skipped (with reason)
- None.

## Sub-leaves identified
- Inside A: `Bridge aggregate weld glue`. The fold verifies the compressed bridge aggregate under a constant VK. When `bridgeOpDigest ≠ 0` it requires the aggregate's `reg_in`/`null_in` to equal the entering roots, `bd_in = 0` and `bd_out = block digest`, takes the latest roots from the aggregate, and binds the aggregate's network and height limbs to the block (`c_bridge_fold_weld`, `c_bind_bridge_domain`). When the digest is 0 the roots pass through. The argument closes. The children mention root chaining and the identity transition, but none names this weld as a unit.
- Inside A: `Release verifier common-data agreement`.
  - Native: `verify_supplied_wrap` checks against `canonical_batch_burn_common()`, which in production FRI is deserialized from `docs/spec/verifier-profile/release-common.bin`.
  - In-circuit: each batch slot is verified against `dummy_batch_burn_wrap().0.common`.
  - Startup check: `CheckReleaseProfilePin` compares `build_canonical_batch_burn_common()` (built from code the same way as the in-circuit wrap, `pipeline.rs:660-696` vs `1115-1128`) against the pinned SHA. The bin's SHA equals that pin by generation.
  - The argument closes only through that generation-time equality. The known rebake area is not re-litigated.
- Inside A: `Registrant-chosen VK commitment equivalence`. `vk.rs:verifier_only_commit_field` and `gadgets.rs:c_vk_commit_field` are textually equivalent: the same `[DOM_VK_COMMIT, cap_len]` seed, cap-then-digest order and 12-limb zero-padded chunks. The native structural checks have in-circuit counterparts:
  - Leading u64 = cap *height*: plonky2 `write_verifier_only_circuit_data` writes `cap.height()`, and the in-circuit cap length is fixed by the common data.
  - Canonical decode: the circuit sees field elements, and the VO bytes are payload-committed and canonically decoded on both the prover and node paths.
  - Length bounds: every VO for the fixed common is far below 256 KiB.
  - The argument closes.
- Inside B: `Class selector is prover-free but consensus-neutral`. The fold constrains `Σ sel = 1` and per-class preprocessed pins, but not minimality (`canonicity.rs:693-710`). No aggregate PI or header field depends on the class. The argument closes, but the child "smallest fitting class is selected and bound in-circuit" is false as worded (see Ambiguities).
- Inside C: `Restart (condition = 0) is height-1-only`. Every carried value has a base-case form: `R_initial`/`id_initial` checked by the verifier, `Q_initial`/reg/null initial pinned in-circuit, the base-fee triple set to the genesis constants, history `F_1`, and cumulative work and height reset. `hashPrev` must equal `id_initial`. So a mid-chain restart can only begin at a height-1 block, and the height PI always equals the node's height. The argument closes.

## Context loaded
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`, `missing.md`, and the prior run logs (state-coinbase-ring-execroot, header-basefee-body-validtx) as research.
- `security-properties.md`: the full header and the subtrees at lines 91-129.
- `failure-modes.md`: lines 185-287 (the bridge, capacity-class, aggregate-PI and history sections) and the outline of the rest.
- `code-locations.md`:
  - Node entries: `bridge_state`, `block_shape`, `bridge_op_ceiling`, `bridge_register_gate`, `bridge_release_gate`, `consensus_constants`, the fold seam headers, `witness_bundle`/`witness_emitter`, `prover_client`, `history_*`, `init.cpp`, `node_context.cpp`.
  - Prover entries: `abi.rs`, `bundle.rs`, `canonicity.rs`, `encoding.rs`, `config.rs`, `network_pins.rs`, `pi_view.rs`, `screen.rs`, `vk.rs`, `fold_core.rs`, `fold_rc.rs`, `pipeline.rs`, `prove.rs`, `gadgets.rs`, `server.rs`, `fold_cache.rs`, `sample_cache.rs`, `Cargo.toml`.
- `spec-statements.md`: the payloadRoot, release-leaf and INV-EXACTNESS statements. Spec tex read directly: `def:chainagg` PI table, `def:aggwire`, `sec:hist` (`def:histleaf`, `def:histappend`, `rule:histappend`, `def:histproof`), `rule:forkchoice` (HIST_MAX_HEIGHT).
- Code read:
  - Prover: `abi.rs:60-200`, `canonicity.rs:56-94, 600-1206`, `gadgets.rs` (`c_hist_*`, `c_vk_commit_field`, `c_bridge_root`, `c_bridge_fold_weld`), `network_pins.rs`, `screen.rs:90-175`, `vk.rs:31-224`, `pipeline.rs:660-696, 799-829, 1115-1151`, `prove.rs:300-371`, `fold_core.rs:240-260, 545-560`, `history_w24.rs`, `block_tx24.rs:3600-3664`, `bridge_block24.rs` constants, plonky2 `util/serialization/mod.rs` (VO read/write).
  - Node: `bridge_state.cpp:560-760`, `block_commit.cpp:60-285`, `block_prescreen.hpp`, `block_shape.hpp`, `ledger.hpp:30-130`, `ledger_abi.cpp:150-215`, `bridge_register_gate.hpp`, `transaction.cpp` (RegParams, release/witness sections), `payload_root.cpp`, `history_archive.hpp`, `history_w24.hpp`, `node_context.cpp:1138-1187, 4116-4160, 4200-4400`, `chainparams.cpp` (genesis), `init.cpp:346-372`, `cmake/Rust.cmake` (fold features).
  - Artifacts: `conformance/{mainnet,regtest}/fold_vk.json`, `verifier-profile.json` (genesis bindings).

## Argument summary

### A: Bridge operation agreement (parent)
Claim (strongest reading): for every parent bridge state (registry root, nullifier root) and every body, native `BridgeState::ApplyBlock` plus the ledger value gate accept iff an aggregate step exists for the header. When both accept, the post-registry, post-nullifier and reserve state are equal.

1. **Same operation list.** The fold's bridge aggregate exposes `bd_out` = the fold of its op leaves from `bd_in = 0`. `c_bridge_fold_weld` requires `bd_in = 0` and `bd_out = PI_BRIDGE_OP_DIGEST` of the selected block proof, which is the block AIR's BDACC over the same leaf cells as DACC. DACC is welded to header `executionRoot`, which the node recomputes from its own ops.
   - So the bridge AIR's op sequence, the block AIR's op sequence and the node's `BuildBridgeOps` sequence coincide (P5: locks/registrations in tx order, then releases).
   - This depends on the ticked `#execution-root-and-bridge-op-digest-agreement`. The prior run argued "bridge-op digest is a function of the executionRoot op sequence".
2. **Same effects.**
   - The header `bridgeRoot` equals `c_bridge_root(reg_latest, null_latest, digest)` in-circuit (`canonicity.rs:1127-1130`) and `bridge_root(Registry().Root(), Nullifier().Root(), bd)` natively (`block_commit.cpp:181-191`). The formulas are identical (`registry_tree.hpp:240-245` vs `gadgets.rs:c_bridge_root`).
   - `bd` is the same value on both sides (step 1). Under Poseidon2 collision resistance, both-accept therefore implies equal registry and nullifier roots.
   - Reserves live in registry leaves, so reserve equality follows from registry-root equality.
3. **Same entering state.**
   - In-circuit: entering = `condition ? inner_latest : initial`, with `initial` asserted equal to the seeded genesis roots (`c_bridge_fold_weld`).
   - Natively: `BridgeState` starts from the sentinel-seeded trees, and the genesis header bridgeRoot `6281a557…` is `bridge_root(seeded, seeded, 0)`, the same value the fold fixtures compute (`pipeline.rs:203-205`, conformance `live_b1_header` bridgeRoot).
   - The previous step's latest equals the node's parent roots by induction on step 2.
4. **Identity branch.**
   - In-circuit: `bridge_sel = (digest ≠ 0)`, derived rather than witnessed (`c_all_zero12`). When it is 0, `latest = entering`.
   - Natively: with no v2/v3 txs and no releases, `ApplyBlock` mutates nothing.
   - `digest = 0` iff there are no bridge ops (ticked child of D-execroot; zero-preimage resistance).
5. **Verdict iff.** This reduces to the per-op children:
   - counts: native ≤ 32 ops and 1..4 batches with `Σ b_cnt = n_rel`, parse-enforced in `transaction.cpp:700-760`; the circuit has `MAX_OPS = 32` and `MAX_BATCHES = 4` (`bridge_block24.rs:37-46`)
   - sequential execution, registration, lock and release rules
   - tree insertion
   - root composition
   Glue I checked:
   - Release-verification binding agrees. Natively, `screen::accept_batch_release_inner` checks the VK commit and burn contract against the registration, `cfg`, `chain_id_12(params) == chain_id` and the floor, then `verify_batch_burn_wrap` (`verify_supplied_wrap`, PI count, `D_release` suffix, chain, anchor, burn, digest, count). In-circuit, `bridge_block_uniform_circuit` verifies each active slot under a witnessed VD with the fixed common, pins `D_release`, checks `c_vk_commit_field(vd)`, and equates vk_commit, chain, anchor, burn, digest and count with the stage-1 batch PIs.
   - The anchor comes from the running registry leaf on both sides. `bridge_state.cpp:AnchorFor` reads `m_registry` after this block's registrations. The circuit uses the registry path against the running root.
   - The registration parameter Words are bound through `chain_id` = the fold of those parameters on both sides.
   - The signing domain is `domain_limbs(height)` natively and is bound through `c_bind_bridge_domain` (network and height limbs) in-circuit.
   - Native outcomes map rc > 0 to `VALUE_FAIL`, rc < 0 to "unavailable", and the remaining reasons to `BRIDGE_MISMATCH` (`block_commit.cpp:162-184`). Every block-fixed condition is a reject.
6. **Failure-mode cross-check** (§ "Bridge operation disagreement"):
   - Count limits: same, and parse-enforced.
   - Sequential running roots: same order, and native releases apply after all locks and registrations of the block.
   - Release-verifier/profile divergence: same common data through the startup pin, same VK commitment, same PI set.
   - "Native structural check with no in-circuit counterpart": closed (sub-leaf above).
   - "Native verifier reads proof shape from the proof": does not apply to the node's release path, which verifies a plonky2 wrap whose shape comes from the trusted common, not from the proof. See Ambiguities.
   - Ramp: native rejects at prescreen (`block_prescreen.hpp:40`); the circuit cannot prove release ops at h ≤ AGG_LAG.

Composition of the children: the eight direct children cover step 5. Step 1 is carried by the ticked bridge-op digest child. Steps 2-4 are partly covered by "Bridge root composition agreement" (formula, chaining, identity), but the fold-level weld (entering selection, `bd_in = 0`, domain binding, genesis pins) has no explicit child. I propose it as a sub-leaf. The registration-parameter source for native release verification (locally retained `m_reg_words`, `LocalStateMissing` → park) is covered by the classification child.

### B: Capacity-class agreement (parent)
Claim: the node accepts a block's shape iff some fold class can carry it, and the class choice cannot change any consensus value.
1. **Native.**
   - At connect, `DeriveV9Transition` requires `BlockCapacityClass(shape, n_cb, n_matured, n_rel) ≠ 0` with the real matured count. `SubmitBlock` pre-checks with matured = 0, a weaker check that is superseded at connect.
   - `s_real = n_cb + n_in + n_out + n_v2 + n_v3 + n_rel + n_mat`.
   - `L_cap = max(n_in, floor(s_real/8)+1)`.
   - The class is the smallest c ∈ {128,256,512} with c ≥ L_cap, else 0 (`ledger.hpp:76-110`, `ledger_abi.cpp:180-195`).
2. **Fold.**
   - `parse_block_body` builds segments: coinbase outputs, matured, then per tx its inputs, outputs and the lock or register segment, then releases (`prove.rs:284-360`).
   - It refuses when `n_sigs (one per input, prove.rs:333-350) > c` or `n_segs > 8c-1` (`prove.rs:362-371`).
   - `n_segs ≤ 8c-1 ⟺ floor(s_real/8)+1 ≤ c`, with the same term set. So the fold fits iff `c ≥ L_cap`, and some fold class fits iff the node's class ≠ 0.
3. **Keys.** `FoldCore::new` bakes `SIG_CLASSES = [128,256,512]` (`fold_core.rs:250`, with a test pinning equality to `state_machine::SIG_CLASSES`, `pipeline.rs:1488-1497`). The pinned mainnet and regtest fold VKs record "classes": [128,256,512]. `gen_fold_vk` without `--full` would bake only [128,256], but the pinned artifacts are `--full`. `MAX_SEGS = 4095 = 8·512-1` in both bundle codecs.
4. **Selection.**
   - The node producer passes `BlockCapacityClass` (smallest), derived from the decoded bundle's matured count (`node_fold_client.hpp`).
   - The circuit's one-hot `class_sel` with `Σ = 1` and per-class preprocessed pins allows any fitting class.
   - The aggregate exposes `load_latest = PI_BLOCK_LOAD`, computed in-AIR as `max(nin, ceil(segs/8))` over real segments excluding matured (`block_tx24.rs:3633-3664`). That matches native `block_load` and is independent of the class. No header field or PI carries the class.
   - So prover freedom over the class cannot change a consensus value.
5. **No-fit.** Native → reject (class 0). Fold → `CapacityClassExceeded`, `RuleScreenDisagreement` halt. Both are consistent for node-invalid blocks.

The children compose: L_cap agreement covers 1-2, class set covers 3, arithmetic support covers no-wrap. The "smallest … bound in-circuit" wording in child 2 is stronger than what is implemented or needed.

### C: Aggregate public-input binding agreement (parent)
Claim: for a block A on the node's chain, `Verify(agg) = 0` implies that the aggregate attests A's header and every ancestor header back to the node's own genesis, with each step's post-state equal to that header's roots. Those are the roots the node checks at connect.
1. **Verify paths.**
   - In-process `FoldVerifier` → `specie_verify_aggregate`.
   - Daemon `VerifierClient` → `serve_verify` → the same function, against the daemon's baked VK, whose SHA-256 the node checks against `FoldVkFor` on every (re)connect.
   - Mock: regtest-only (`EnableMockVerifier`).
   - Inputs always come from `DeriveAggVerifyInputs`/`VerifyAggregateForAncestor`: the header from the index, `A.nHeight`, `A.nChainWork - genesis.nChainWork`, `RGenesisStateRootBytes()`, and the genesis block hash.
2. **Bound PIs** (`abi.rs:113-192`):
   - The cyclic VD equals the pinned VK's (`check_cyclic_proof_verifier_data`), so this is the designated circuit with 587 PIs.
   - `[0..12)` = genesis root.
   - `[12..24)` = tip `stateRoot`.
   - `[24..40)` = genesis id groups.
   - `[40..56)` = the Rust `pow_hash` of the tip header bytes.
   - `[56..72)` = cumulative work.
   - `[72]` = height.
   - network PIs = the network of the genesis id.
   - history anchor = `root(F_1)` of the genesis id.
3. **Tip roots via hashPow.**
   - In-circuit, `id_latest = c_pow_hash_combiner(pow_words)`, and the same `pow_words` are welded to state, ring, execution and bridge roots and the base fee (`canonicity.rs:890-960, 1127-1130, 1170-1180`). rulesVersion and nVersion are pinned.
   - Binding `id_latest` to the node's tip header therefore binds every tip root, including those not compared directly. This depends on outer BLAKE3 agreement, an Arithmetic subtree child that is still open.
4. **Ancestors.**
   - The `hashPrev` groups of each step equal the previous `id_latest`, or `id_initial` at a restart.
   - The entering S, Q, reg and null roots equal the previous latest, or the pinned or verifier-checked genesis values.
   - Under BLAKE3 collision resistance, the folded header sequence is exactly the node's ancestry of A.
   - Height is `condition·inner + 1`. A restart forces `hashPrev = id_genesis`, so it can only start at height 1 (sub-leaf).
5. **Work.** In-circuit cumulative work is the sum of `work_from_target(target(nBits))` with a 17-bit carry chain and final carry 0. Natively it is `nChainWork` (GetBlockProof = ⌊2^256/(T+1)⌋) minus genesis work, which matches the spec's `rule:forkchoice` "genesis cumulative work zero".
6. **Network.** The network is decided in-circuit from `id_initial` over the pinned table and equals each wrapped block's `PI_NETWORK`. The verifier re-derives it from the node's genesis id. Gap: mainnet has no row, so every mainnet aggregate is rc 5 and no mainnet prover step succeeds (issue filed, Info).
7. **Failure-mode cross-check.**
   - Bindings are complete. The table is complete except for mainnet.
   - The count and VD are pinned.
   - Step linkage covers S, Q, reg, null and the parent id.
   - Wire acceptance is identical across paths (`decode_aggregate`: size cap, then magic, version and canonical bytes). The daemon's 128 MiB frame cap comes before it.
   - Coverage uses only verified cursors (`CoverageForBranch` reads `m_agg_active`/`m_agg_acquiring`, advanced only after rc 0). `CoverageHeight`/`BranchCoverage` (presence-only) feed status and pull targeting, not verdicts (`node_context.cpp:4131-4158, 4237`).

The children compose: external bindings (2, 6), step linkage (4), header-to-transition (3), coverage window, proof-byte independence, wire acceptance and verified-only coverage (7). The proof also relies on outer-BLAKE3 agreement from another subtree. I suggest adding it as an explicit dependency note.

### D: History accumulator agreement (parent)
Claim: for the aggregate verified at A (height H), `hist_peaks_latest` equals the C++ `HistoryArchive::FrontierAt(H+1)` peaks over the ids of A's ancestry. Hence `root(peaks, H+1)` equals `FrontierRootOfAncestry(A, H)`, and node-built receipts verify against the aggregate.
1. **Leaf sequence.**
   - In-circuit: leaf 0 = `leaf(id_initial)` (the verifier checks `id_initial` = the node's genesis id), and step k appends `leaf(id_latest_k)`.
   - Natively: leaf h = `hist_leaf(GetBlockHash() of ancestor h)` for h = 0..H (`node_context.cpp:1162-1170`).
   - The ids are equal by C4 (id groups: `id[2g] | id[2g+1]<<8` on both sides, `history_w24.hpp:hist_id_groups` vs `pipeline.rs:id_groups_kb`).
2. **Hashing.**
   - leaf = `P24([DOM_HIST_LEAF, g0..g15, 0^7])[0:12]`.
   - node = `h2(h2(l,r),[DOM_HIST_NODE,0^11])`.
   - bag = `h2(h2(p,a),[DOM_HIST_BAG,0^11])`.
   - These are identical in C++ (`history_w24.hpp`; `hash_two_n12` = permute24 truncated, no feed-forward), Rust (`history_w24.rs:39-49`) and in-circuit (`c_hist_leaf/node/bag_step`; `c_perm24` truncated). The tags are equal (`0x484C4546/0x484E4F44/0x48424147`).
3. **Append.**
   - All three walk i = 0..23 with occupancy from the entering count bits, merge order `node(peak_i, carry)`, clear on merge, land on the first zero bit and keep the rest.
   - In-circuit the entering count is `new_height` (leaves 0..new_height-1). Bits 24..30 are forced zero and the final carry is asserted 0, so new_height ≤ 2^24-2 = `HIST_MAX_HEIGHT`. That equals native `Append` refusing when count > HIST_MAX_HEIGHT.
   - Unoccupied entries are zero by induction (base `F_1` = [leaf0, 0, …], and merged entries are cleared), matching the native frontier built from count bits.
4. **Root and anchor.** Bagging is `acc = [DOM_HIST_BAG, n, 0^10]`, then occupied peaks high to low, on all three sides. The verifier checks the anchor PI against `Frontier::genesis(gid).root()`. The count used by consumers is `H+1` (`hist_frontier_of_pis`, `FrontierRootOfAncestry`).

The children compose: "leaf, node and bag" covers 2, and "append and occupancy" covers 3-4. Step 1 depends on C (step linkage and genesis id). This is not stated in D's children; I suggest a note.

## Issues filed
- `audits/native-circuit/issues/plausible/mainnet-genesis-pinned-natively-but-absent-from-fold-network-table.md` (Info). The node pins `MAINNET_GENESIS_HASH`. The fold genesis table, the in-circuit network pin and the aggregate verifier have no mainnet row, so mainnet is unprovable and unverifiable above AGG_LAG (fail-closed halt at height 6). It is documented in the fold as "genesis not cut yet". Confirm with a Rust unit test: byte-reverse `MAINNET_GENESIS_HASH` and check that `network_of_genesis` returns `None` and verify returns `Err(5)`.

## Unanchored findings
- None.

## Out-of-batch findings (bear on the main property; belong to other subtrees; not filed here)
- **HIST_MAX_HEIGHT has no native connect-time cap.** `rule:forkchoice` says no block above 2^24-2 can activate. The node has no explicit height check at connect; it relies on `rule:aggproof`. Coverage-window arithmetic would let heights up to about 2^24-2+AGG_LAG activate on stale coverage. At 600-second blocks that is about 319 years out, so it is not material. Suggest it for the `#agreement-over-the-full-parameter-domain/height-range-agreement` dispatch. Test: a unit test of `AggproofVerdict` at N = 2^24+3 with stored coverage at 2^24-2.
- **Regtest without a fold build.** `NullReleaseVerifier` returns `RELEASE_VERIFIER_UNAVAILABLE` with `require_verify = false`, so the node accepts releases unverified while the aggregate requires a valid proof. This is a regtest-only completeness gap (value-bearing networks require a verifier, `node_context.cpp` Startup). It is not filed; suggest the `#verifier-absence-never-yields-acceptance` dispatch confirm that it is regtest-only.

## Out-of-scope observations
- The aggregate verifier maps a caught verifier-internal panic to rc 4 (Invalid) and the node erases the stored aggregate (`abi.rs:126-132`, `EraseProvablyBadAggregateAt`). This is a liveness and classification matter, and it is already in code-locations.

## Missing from targets
- None new. Plonky2 native vs recursive verifier equivalence for the release wrap is proof-system soundness (out of scope).

## Items to add to enumeration lists
- **To `security-properties.md`**:
  - Under `#bridge-operation-agreement`: `Bridge aggregate weld agreement`: the fold's entering-root selection, genesis registry/nullifier pins, `bd_in = 0` / `bd_out = bridgeOpDigest`, network/height domain binding and header `bridgeRoot` weld match the node's parent bridge state and `BridgeRoot(bd)`.
  - Under `#bridge-operation-agreement/release-agreement/release-proof-and-public-input-binding-agreement`: `Release common-data agreement`: the common data the native release verifier uses (production `release-common.bin`) equals the common data of the in-circuit batch slot (`dummy_batch_burn_wrap`), established at startup for both.
  - Under `#aggregate-public-input-binding-agreement/external-verifier-bindings`: `Genesis-network table covers every network the node runs`: every chain type the node can start has a fold genesis-table row whose id equals the node's `hashGenesisBlock`.
- **To `failure-modes.md`**:
  - `Body-variant bridge attestation`: releases at height ≤ AGG_LAG are dropped from `executionRoot`/`bridgeOpDigest` natively, and committed batch-witness bytes are not part of any operation leaf. A header whose committed body has ramp-height releases, or garbled committed release proofs, has the same roots as a node-valid body and is provable with a valid witness, while the node rejects it.
  - `Native and circuit network tables differ in coverage`: the node pins a genesis for a network that the fold's genesis-to-network table leaves unpinned, or the reverse.
- **To `code-locations.md`**:
  - `node/consensus/registry_tree.hpp:bridge_root` (lines 240-245), the native bridgeRoot formula.
  - `node/src/chainstate/chainparams.cpp` `MAINNET_GENESIS_HASH` (line 35) / `CMainParams` genesis.
  - `prover/fold/specie-fold/src/pipeline.rs:wrap_real_batch_burn_cached` (678-696) and `build_canonical_batch_burn_common` (1115-1128) as the two constructions whose common data must agree.
  - `prover/fold/vendor/plonky2_goldibear/plonky2/src/util/serialization/mod.rs` `write/read_verifier_only_circuit_data` (cap *height* prefix relied on by `verify_supplied_wrap`).
- **To `spec-statements.md`**:
  - `def:chainagg` PI table and "verifiers MUST enforce that count", "final digest and cap MUST equal those of the pinned verifying key" (spec tex around line 2108-2160).
  - `def:histappend` / `rule:histappend` (append via entering-count bits, carry rejection, F_1, bits 24-31 zero).
  - `rule:forkchoice` "greatest valid non-genesis height is HIST_MAX_HEIGHT".

## Ambiguities / uncertainties
- **Body-variant attestation for bridge operations.** This extends the prior run's ambiguity. Two concrete bridge instances:
  - Releases at height ≤ AGG_LAG. Native `BuildBridgeOps` drops them from the ops, the node rejects the body at prescreen, and the aggregate attests the same header roots.
  - A committed batch witness with garbage proof bytes, where the prover folds with a valid proof for the same statement.
  
  In both, a valid aggregate exists for a header the node rejects. The spec (INV-EXACTNESS, #proofs-coverage-remark) assigns `payloadRoot` to native validation, so I treated both as by-design and did not file them. The release-witness case needs no cooperating tx author: the miner holds the valid proof. If the operator reads the property as "aggregate alone implies node acceptance", this is a design-level item for the design auditor.
- **Child wording in B.** "the smallest fitting class is selected and bound in-circuit" is not implemented: class selection is prover-free. Suggest rewording to "the selected class fits and no consensus value depends on which fitting class is used".
- **Child premise in A** (`native-and-recursive-proof-shape-agreement`). The node's release path verifies a plonky2 wrap against a trusted common, not a Plonky3 STARK whose shape is read from the proof. The proof-shape concern applies to the block-wrap path in the prover (`wrap.rs:native_ood_check`) and to the registrant's own wrap circuit. Suggest re-scoping that child before dispatch.
- **Known pending rebake** (out of scope, recorded once). `conformance/*/fold_vk.json` show FRI 57/54/22 against the source's raised profile (23/59/62). Not examined further.
