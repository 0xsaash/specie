# Sub-property Audit Run: the four root nodes (composition pass)

**Batch**: security-properties.md#proof-system-soundness, #aggregate-statement-binding, #verifier-designation-and-build-integrity, #verifier-input-handling-and-node-acceptance (internal nodes; parent claims and how their children compose)

**Items audited**:
- A (Proof-system soundness): the composition argument closes at the parent level, provided each child holds. The inner block STARK is fixed by per-class wrapper verifier data baked as constants into the fold circuit (`canonicity.rs` `lab_selected_block_key` / `class_set.block_wrap_vds` + `canonical_preproc` pin). The wrapper's FRI shape comes from `config::fri_params()` at bake time and is captured in the fold VK. The fold is checked cyclically (`conditionally_verify_cyclic_proof_or_dummy` + native `check_cyclic_proof_verifier_data`) under the pinned VK bytes, whose common data fixes the outer FRI config. The "documented soundness target" leg runs into the known stale profile (inner queries 57 in `verifier-profile.json` vs 62 in source). Recorded once as known. Parameter adequacy is left to its children.
- B (Aggregate statement binding): the argument closes for the node verifier. Every exposed PI is either compared natively (`abi.rs` `verify_aggregate_impl`: R_genesis, r_latest, id_genesis, id_latest, cumulative work, height, network, history anchor), pinned in-circuit (q, reg and null genesis, base-fee genesis, id_initial through the genesis table), or tied to `id_latest` through the in-circuit header hash (ring, exec and bridge roots, base fee). Gap filed: `initial_root` is not pinned in-circuit; only the external verifier ties it to R_genesis (Info, `genesis-state-root-not-pinned-in-fold-circuit`).
- C (Verifier designation and build integrity): the argument closes for production selection. `init.cpp` installs `FoldVerifier` with compiled-in VK bytes, or under `-prove` the owned daemon behind a VK-digest preflight and per-connect `CheckVerifyVk`. Mocks are regtest-only. `-aggproof=0` and dev FRI are refused on value-bearing networks. `cargo build --locked`, no test-seams. Weak points, recorded and not filed: `CheckFoldVkDigest` is generator-coupled (bytes and digest come from the same generator), and VK/profile freshness (`ci/check_vk_fresh.sh`) is not enforced at build. The known pending rebake is exactly that.
- D (Verifier input handling and node acceptance): the gate and acceptance paths close (`AggproofVerdict` / `AggproofAccept` use only verified coverage or re-verify; rc mapping fails closed; `VerifyStoreAggImpl` writes only verified bytes and re-checks byte identity). Gap filed: serving and relay choose aggregates by store presence, not verification (Low, `aggregate-serving-selects-by-store-presence-not-verification`).

**Items deferred**: none of A–D. Per-child depth (inner STARK internals, plonky2 fork internals, in-circuit Blake3/Poseidon2, parameter arithmetic, release screen internals) was out of scope for this pass. Those items are labelled in their own dispatches.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside B: `Genesis state root pinning in-circuit` — initial_root (R_genesis) is a free PI checked only by external verifiers, unlike q/reg/null/id/base-fee genesis values, which are circuit constants. The positive argument closes only conditionally on the external check (filed Info).
- Inside D: `Serve/relay selection uses verified status` — the serving paths (`ActiveAggregate`, `ActiveAggregateBytes`/`CoverageHeight`, `HeldAggregateForBlockHex`, producer `RelayAgg` loop) must select by verified status. They select by store presence. Gap (filed Low).
- Inside D: `Store admission provenance` — every writer to the aggregate store either verifies first (peer path) or marks the entry unverified (`CommitAggregate` clears `m_agg_verified_ancestors`). Every reader that makes a gating decision re-verifies or checks the flag. This holds for gating. It fails for serving (above), and for restart, where failed entries are not erased.
- Inside C: `Daemon verifier VK identity` — the daemon's verify socket verifies under `vk_cached = prover.vk_bytes()`, the same bytes returned on OP_VK and checked by `CheckVerifyVk` against the pin. Closes for the in-tree daemon. The daemon binary itself (`SPECIE_PROVERD`/profile table) is trusted.

**Context loaded**: `security-properties.md` (full), TARGET.md, missing.md. code-locations: node `consensus/fold` section (verifier, VK, prover client, mocks), node_context coverage/aggregate functions, init.cpp verifier wiring, net_processing aggregate handlers, light_serve and `getaggregatebytes`, Rust `abi.rs`, `encoding.rs`, `canonicity.rs` (classed fold), `gadgets.rs` (bridge weld, pow-hash combiner), `work_inline_lab.rs`, `config.rs` (FRI modes), `server.rs` (daemon verify), `cmake/Rust.cmake`, `ci/check_vk_fresh.sh`, plonky2 fork `cyclic_recursion.rs` / `validate_shape.rs`, block AIR PI layout (`block_tx24.rs` PI_* and `public_inputs_fee_msgs_active_slots`), `header.rs`. Spec statements and failure modes were used only implicitly, via the property tree's leaves, because the composition seams were the focus.

## Argument summary

### A — Proof-system soundness (composition)
Claim: an aggregate accepted under the pinned fold VK implies that each composed inner proof (block STARK per class, work, ring, bridge-block/release) is valid for the designated AIR at its PIs, at the designated parameters.
1. The node verifies with `VerifierCircuitData::from_bytes(pinned VK)` (`abi.rs` ~118). Common data (FRI config, gates, degree, `num_public_inputs`) comes from the pinned bytes, not from the proof or the library defaults. `vk.verify` → `validate_proof_with_pis_shape` enforces `public_inputs.len() == common.num_public_inputs` (fork `validate_shape.rs:23`). `decode_proof_canonical` enforces exact re-encoding (`encoding.rs`).
2. Cyclic layer: `check_cyclic_proof_verifier_data` makes the proof's verifier-data PIs equal the pinned VK's cap and digest. In-circuit, `conditionally_verify_cyclic_proof_or_dummy` (`canonicity.rs` end of the classed builder) forces the predecessor to the same verifier data. By induction (a child property) every step was proven under the same circuit.
3. Block layer: one virtual block proof is verified against `lab_selected_block_key(class_sel, block_wrap_vds)`, where the VDs are constants and `sum(sel)=1` over boolean selectors. Its last 8 PIs (the preprocessed commitment) must equal `canonical_preproc[class]` constants. The wrapper's inner FRI query count and blowup come from `fri_params()` at bake time (`wrap.rs:217,335`) and are circuit structure, so the fold circuit digest captures them.
4. Work and ring: the work AIR is inlined as constraints (`work_inline_lab::direct`, 2740 equations over one row). The ring statement is computed in-circuit (Poseidon2 path). There is no separate proof, so no key to pin.
5. Bridge: `agg_vd` is a constant (`constant_verifier_data(bi.agg_vd)`).
6. Parameters: the documented profile (`verifier-profile.json`, inner num_queries 57) disagrees with source `PROD_NUM_QUERIES = 62`. This is the known pending rebake; not re-filed.
Gaps: none new at composition level. Correctness of each verifier (p3 in-circuit, plonky2 fork) and parameter adequacy belong to the children.

### B — Aggregate statement binding (composition)
PI layout (classed, bridge, history): initial_root 0..12, r_latest 12..24, id_initial 24..40, id_latest 40..56, cum 56..72, height 72, q_initial, q_latest, reg/null initial/latest, bf_lo/hi, pl, load, network (NET_OFF_CLASSED), hist anchor + 24 peaks, verifier data. That gives 451 + 136 = 587, which matches the profile's `public_inputs: 587`.
- Native comparisons (`verify_aggregate_impl`): R_genesis; r_latest vs header stateRoot; id_initial vs node genesis hash; id_latest vs `Header::pow_hash` of the node's own header for A; cumulative work vs `nChainWork(A) - nChainWork(genesis)` (`DeriveAggVerifyInputs`); height; network via `network_of_genesis(gid)` (fails closed); history anchor recomputed from gid.
- In-circuit header binding: `id_latest` = Blake3 over the full 292-byte header rebuilt from `pow_words` (`gadgets.rs` `c_pow_hash_combiner`), with state, ring, exec, bridge root and base-fee limbs connected to block/ring/bridge outputs (`canonicity.rs`), rulesVersion and formatVersion pinned, and hashPrev connected to `id_in` (the predecessor's id_latest, or id_initial at the base). The native `pow_hash` comparison therefore binds every header field of A, and by hashPrev chaining every ancestor.
- Base case: `condition=0` forces height 1 (`new_height = cond*inner_h + 1`), cum = work(block 1), q/reg/null at genesis constants, base fee from `BASE_FEE_GENESIS`, history entering = F_1 from id_initial, and network decided from id_initial through the pinned table.
- PoW: `c_nbits_to_target` → work-AIR target bits; a bitwise `hash ≤ target` check over the in-circuit Blake3 output; cumulative work in 16-bit limbs with a 17-bit split and carry `assert_zero` at the top.
- Block-PI offsets used as literals in the fold (ccb 26, opdig 42, matured 106) match `public_inputs_fee_msgs_active_slots` and `PI_FEE/PI_MATURED`.
- **Gap**: `initial_root` is not constrained in-circuit (unlike every other genesis value). The binding depends on the external verifier (filed Info).
- Documented non-bindings (payloadRoot, ASERT target, MTP) are left to the children.

### C — Verifier designation and build integrity (composition)
- Selection (`init.cpp` 423-541): on a value-bearing network `want_verify` is true. Under `-prove` the verifier is `MakeVerifierClient` (owned daemon only; connect-mode is refused; `PreflightVkDigest` when fri=0; `CheckVerifyVk` on every verify-socket (re)connect). Otherwise it is `MakeFoldVerifier(RingDepth)`. Without the fold library, init fails on value-bearing networks. `-provemock`/`-verifymock` → `EnableMockVerifier` returns false off regtest (node_context.cpp ~4072). `-aggproof=0` and `-provefri!=0` are refused on value-bearing networks (init.cpp 355-370).
- Key: `FoldVkFor` returns the compiled-in bytes (rules_version 1; ring depth 7/3), and `CheckFoldVkDigest` runs at startup. The digest and bytes come from the same generator, so the check catches corruption only, not a weakened circuit. The actual freshness check (`ci/check_vk_fresh.sh`) is a slow CI script, not a build gate, and the known stale pin shows it is not enforced.
- FRI mode: the aggregate verify path does not read the global FRI mode (its common data comes from VK bytes). The release screen's mode is frozen at init with read-back, and the profile pin is checked when fri=0.
- Build: `cmake/Rust.cmake` builds with `--locked --release`, no `test-seams`, and RUSTFLAGS unset. The `history` default feature is on, so the history-anchor PI check is compiled.
- Residual: gate evaluation code lives in the linked library, and `SpecieGateSerializer` maps gate ids to library implementations. The VK digest pins gate identities and parameters, not their implementations, so a library change to a gate's eval is not caught by the VK pin. This is a child concern ("Circuit-change key rotation"); not filed.

### D — Verifier input handling and node acceptance (composition)
- Inputs: `DeriveAggVerifyInputs` / `VerifyAggregateForAncestor` take header, height, cumulative work and gid from the node's own `CBlockIndex`, and groot from the constant. Sizes are checked by `AggregateInputsWellSized` before the length-less ABI.
- Verdict mapping: `ClassifyAggCoverage` maps only rc==0 to Covered. `VK_UNAVAILABLE` and negatives map to non-accepting states, and `AggproofAccept` rejects every non-Covered, non-Exempt verdict. Daemon `verify_frame` returns verdicts 0/3/4/5 in a frame and everything else as op-rc. The client maps op-rc != 0, bad lengths and out-of-range values to UNAVAILABLE.
- Gate: `AggproofVerdict` accepts on `CoverageForBranch` (m_agg_active / m_agg_acquiring, set only after verification by `NoteAggregateAdopted`), or on a memo `m_agg_verified_ancestors` + `Has` (consistent, because `CommitAggregate` clears the memo before overwriting), or on a fresh verification.
- Check-use: `VerifyStoreAggImpl` writes only after rc==0 and, when the entry is already held, adopts only if the stored bytes equal the verified bytes.
- **Gap**: the serving and relay paths read the store by presence (see the issue). History receipts re-verify (`LatestAggregateTip`, and `specie_verify_history_receipt` re-runs full verification), which is the sibling that does it right.

**Issues filed**:
- `audits/aggregate-soundness/issues/plausible/aggregate-serving-selects-by-store-presence-not-verification.md` (Low)
- `audits/aggregate-soundness/issues/plausible/genesis-state-root-not-pinned-in-fold-circuit.md` (Info)

**Unanchored findings**: none.

**Out-of-scope observations**:
- Relaying unverified producer output makes honest peers call `Misbehaving` against the relaying node (liveness; node-liveness audit).
- `RefreshAggEpisode` / failed-round accounting uses `BranchCoverage`, which includes store-presence `CoverageHeight()` (liveness accounting only).
- Known: the stale fold VK / verifier profile (23/59/62 vs profile 57) is recorded once and not filed.

**Items to add to enumeration lists**:
- To `security-properties.md` (under D/check-use identity): `Serve and relay selection by verified status — every path that serves or announces an aggregate (GETAGGTIP, getaggregatebytes, /light/aggregate, producer relay) selects only aggregates verified on the active chain, not store-present ones.`
- To `security-properties.md` (under B/genesis base-case pins): `In-circuit R_genesis pin — the fold's initial state root is a circuit constant (or selected with the genesis id), not a free PI bound only by external verifiers.`
- To `failure-modes.md`: `Writer/reader asymmetry on a shared proof store — one writer stores unverified bytes (local producer, restart survivors) while readers that serve or relay assume every entry was verified.`
- To `failure-modes.md`: `Genesis value bound only by the external verifier — a base-case value left as a free PI, so proof-only consumers that skip one comparison accept a forged origin.`
- To `code-locations.md`: `node_context.cpp ActiveAggregate / ActiveAggregateBytes / HeldAggregateForBlockHex / CoverageHeight / LatestAggregateTip`, `node_producer_env.hpp Cov()` (store-presence coverage), `prover/fold/specie-fold/src/server.rs serve_verify / verify_frame`, `cmake/Rust.cmake` (fold build flags), `ci/check_vk_fresh.sh`.

**Missing from targets**: light-client verifier code and a normative light-serve spec, needed to decide whether issue 1 and issue 2 reach an accepting consumer (already in missing.md). Pristine plonky2_goldibear base for `cyclic_recursion.rs` (already in missing.md).

**Ambiguities / uncertainties**:
- Whether the prover daemon counts as an untrusted party for the "serve only verified" property. The scope lists the prover-daemon client among verifiers of untrusted output, and the node treats daemon output as unverified, so I treated it as untrusted.
- Whether a single R_genesis across all networks is intended. `RGenesisStateRootBytes()` is one constant, which makes the in-circuit pin straightforward.

## Coordinator notes (audit-execute, 2026-12-20)

- Readback A–D matched the dispatch; ticked the four top-level items only (security-properties.md lines 23, 51, 110, 133). No children ticked.
- Proposed list additions above (2 sub-properties, 2 failure modes, code-location sub-items in `node_context.cpp`, `node_producer_env.hpp`, `server.rs`, `cmake/Rust.cmake`, `ci/check_vk_fresh.sh`) were NOT applied in this run per operator instruction; recorded here only.
- Missing-from-targets items reported (light-client code / light-serve spec; pristine plonky2_goldibear base) are already covered by `missing.md`; no new entries.
