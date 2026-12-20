# Sub-property Audit Run: depth-4 leaves A-D (advisory coverage, work-wrap cache binding, genesis base-case pins, network pin table completeness)

**Batch**: `security-properties.md` l.50 (Proof-system soundness / Vendored proof-system fork integrity / Upstream advisory coverage); l.86 (Aggregate statement binding / Proof-of-work and cumulative-work soundness / Work-wrap cache binding); l.88 and l.90 (Aggregate statement binding / Chain identity and genesis pinning / {Genesis base-case pins, Network genesis pin table completeness}).

Static reading only. There are no compilers, cargo or network in this container. Known and pending (operator), recorded once: the checked-in fold VKs (`conformance/{mainnet,regtest}/fold_vk.*`, `fold_vk.gen.h`), `docs/spec/verifier-profile.json` and derived fixtures predate the 23/59/62 recursion-profile raise. I spent no effort on that mismatch.

Items audited:
- B (Work-wrap cache binding): the argument closes. The production classed fold has no cached work wrap on its path. `FoldCore::work_proof_for` (the nBits-keyed cache) has no caller. `prove_step` fills an inline work24 row per block from the header's own nBits (`set_work_witness`). In-circuit, `c_nbits_to_target` over the hashed header's nBits limbs is connected bit for bit to the work statement's target (`canonicity.rs` 929-935). The same statement's work limbs feed cumulative work (1074-1083). A work statement for any other target cannot satisfy the fold circuit.
- C (Genesis base-case pins): the argument closes for Q_genesis, the sentinel registry and nullifier roots, genesis base fee and occupancy, and id_genesis (pinned to the genesis table), and for the unchanged carry of every initial value across folds. It has one gap: R_genesis is not a circuit constant, and only the external verifier pins it. That gap is already filed as `issues/plausible/genesis-state-root-not-pinned-in-fold-circuit.md` and is not re-filed.
- D (Network genesis pin table completeness): the argument closes for every network `specied` can run (testnet, regtest). Each has a pinned genesis header and identifier (node and Rust copies agree byte for byte), MAX_TARGET, ring depth and a digest-checked VK. Mainnet cannot be run (`AppInitParameterInteraction` InitError), and every verifier entry point fails closed when a pin is missing. Gaps that touch D's wording are already known: the circuit does not bound MAX_TARGET (`fold-nbits-decode-omits-max-target-bound`), and the genesis table is not filtered by ring depth (`fold-genesis-table-not-filtered-by-ring-depth`). Not re-filed.

Items deferred:
- A (Upstream advisory coverage): deferred again. The six dispositions in `prover/validity/vendor/PATCHES.md` § "Advisory dispositions" (m23j, 3g92, hj49, vrmm, f69f, vj64) are unchanged from earlier runs, which checked them against the code, and nothing I read contradicts them. The completeness half ("each published advisory against Plonky3 or plonky2") cannot be established from in-tree evidence. `targets/upstream/` and `targets/specie/deps/` do not exist. No advisory export and no changelog after cf7bd91 / plonky2 0.2.2 is vendored. WebFetch/WebSearch are denied. I will not reconstruct an advisory list from memory and call it complete. A re-dispatch needs the GHSA exports for Plonky3/Plonky3, telosnetwork/plonky3, 0xPolygonZero/plonky2 and the Telos plonky2_goldibear fork (or the operator's `ADVISORIES.md`), plus the upstream logs after the bases, under `targets/specie/deps/`. A should be dispatched alone; it shares no context with B-D.

Items skipped:
- None.

**Sub-leaves identified**:
- Inside B: `Prover-side work cache keying` — moot. The cache (`FoldCore::work_proofs`, `HashMap<u32 nBits, proof>`) is populated at bake time and by `work_proof_for`, but no production or test code consumes it.
- Inside B: `In-circuit target binding to the hashed header's nBits` — closes (detail below).
- Inside B: `Work statement identity between the target check and cumulative-work accumulation` — closes. It is one `WorkTargets.statement` vector.
- Inside B: `No production fold verifies a separately keyed work wrap` — closes. Only `build_cyclic_ivc_canonicity_direct` verifies a work wrap, and it does so under a witnessed VD (`add_virtual_verifier_data`). That builder is documented "test and demo only", and its only driver (`vk.rs::derive_fold_fixed_point`) is called only from `tests/consensus_gate.rs`.
- Inside C: `Base-branch free-input override` — every inner public input, which is unconstrained when `condition = 0` under `conditionally_verify_cyclic_proof_or_dummy`, is constant-asserted, table-pinned, multiplied by `condition` or `select`ed away. The exception is `initial_root` (known issue).
- Inside D: `Absent-pin fail-closed per entry point` — closes for FoldVerifier, prover-daemon client, Rust ABI, history receipts and the coverage gate (detail below).
- Inside D: `Cross-language genesis pin agreement` — closes for testnet/regtest genesis ids and R_genesis. Checked mechanically, see D.

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (first sections), SECURITY-ISSUE-TEMPLATE; `security-properties.md` (full); `missing.md`; `context/specie/TARGET.md`.
- code-locations: abi.rs `verify_aggregate_impl` (l.757-766), network_pins.rs (l.873-879), canonicity.rs classed builder (l.894-911), gadgets `c_bridge_fold_weld` (l.940), fold_core.rs (l.961-978), fold_vk.hpp / aggregate_verifier*.{hpp,cpp} (l.17-36), prover_client (l.92), chainparams (l.357-363), init.cpp (l.483-484), node_context gate (l.506-536), network-parameters.json (l.2080-2081), verifier-profile (l.2074-2075).
- spec-statements: genesis-network-pins (spec.tex l.2387), genesis-definition (l.2397), base-case pins (l.337 entry), aggregate PI layout (l.321 entry), external verifier MUST list (l.201 entry), FOLD-PRODUCER `work_proofs` row (l.859 entry), KAT genesis roots (l.449-451 entries), network-parameters publication_genesis (l.495 entry).
- failure-modes: l.175-176, 180 (base case), l.247 (cached work proofs keyed by nBits), l.250-261 (chain identity), l.305-307 (absent pins).
- Code read: `prover/fold/specie-fold/src/{fold_core.rs 180-340, 515-720; canonicity.rs 370-460, 840-1210; work_inline_lab.rs; gadgets.rs 165-225, 521-573; network_pins.rs; abi.rs 95-195}`; `vendor/plonky2_goldibear/plonky2/src/recursion/cyclic_recursion.rs` 185-230; `node/src/chainstate/chainparams.cpp`; `node/src/consensus/fold/{fold_vk.hpp, aggregate_verifier.hpp, aggregate_verifier_fold.cpp, prover_client.cpp 740-830}`; `node/src/consensus/{consensus_constants.h, genesis_roots.h}`; `node/src/node/{init.cpp 246-270, 345-380, 440-560; node_context.cpp 403-440, 545-575, 4200-4300, 4525-4590, 4665-4685, 5250-5285}`; `docs/spec/network-parameters.json`; `prover/validity/vendor/PATCHES.md` 48-69.
- Issues consulted, not re-filed: `genesis-state-root-not-pinned-in-fold-circuit`, `fold-nbits-decode-omits-max-target-bound`, `fold-genesis-table-not-filtered-by-ring-depth`. Prior run logs: the `depth4-advisory-*` A sections.

## Argument summary

### A. Upstream advisory coverage (deferred)

Claim (strongest reading): for every advisory published against Plonky3 (Polygon, Telos) or plonky2 (Polygon, Telos GoldiBear) that affects code at or after the vendored bases, either the vendored code carries the fix, or a configuration invariant that holds on every production verifier path makes the advisory unreachable.

What can be argued: the six advisories recorded in `prover/validity/vendor/PATCHES.md` l.52-57 each have a disposition that names a concrete site or invariant. Earlier runs checked those sites (`fri/src/verifier.rs` reduced-opening and single-height checks, `two_adic_pcs.rs` Modification 7, `DuplexChallenger` configuration, no lookup tables in the baked fold circuits) and found them consistent. I did not re-derive them.

The gap is completeness. Nothing in-tree enumerates the advisory universe after the bases. Without that list, "each published advisory" cannot be argued. A "holds" verdict would be false assurance. To confirm: populate `targets/specie/deps/` with the advisory exports and upstream logs. Then check each advisory once: either a diff at the patched site, or an argument that its precondition is unreachable on every production path, as in failure mode l.151.

### B. Work-wrap cache binding

Claim: a per-block work statement used by the aggregate (target T, work W) satisfies T = CompactDecode(nBits of that block's header, the header hashed to id_latest), and no cached or reused proof can supply a (T, W) for a different nBits. Adversary: a malicious prover building fold witnesses.

1. **What is cached, and is it used?** `FoldCore.work_proofs: RefCell<HashMap<u32, ProofWithPublicInputs>>` (`fold_core.rs` 36) is seeded at bake time with the `HP_NBITS` sample (`fold_core.rs` 262-263, 310-311). `work_proof_for(n_bits)` (321-335) is the only reader and memoizer. A repo-wide search (`prover/` incl. tests) finds no caller. `prove_step` instead calls `set_work_witness(&mut pw, &t.work, n_bits)` (`fold_core.rs` 631-632), where `n_bits = nbits_from_pow_words(header_pow_words)`. That function recomputes target, work, trace row and statement natively from this block's nBits (209-223). So in production the cache never feeds a proof. Even an honest prover cannot reuse a stale (T, W).
2. **In-circuit binding (the load-bearing step).** The classed fold does not verify a work wrap. It inlines the work24 AIR: `work_inline_lab::direct` emits every symbolic constraint of `Work24Air` (asserted count 2740) over a single free row and a free statement vector. It panics on any selector or non-zero-offset entry, so every constraint is unconditional on the one row (`work_inline_lab.rs` 13-33). The statement is then anchored as follows:
   - `pow_words` is the header PoW-digest preimage. It is hashed by `c_pow_hash_combiner` into `out`, whose 16-bit groups are `id_latest` (`canonicity.rs` 937-941, 990-992). `id_latest` is compared by the external verifier with the node's own tip header id (`abi.rs` 152-156), and by the next fold with its block's hashPrev (`canonicity.rs` 1055-1060).
   - `tgt_pi = c_nbits_to_target(pow_words[PW_OFF_NBITS], pow_words[PW_OFF_NBITS+1])`, and `connect(tgt_pi[s], work.statement()[PI_TARGET + s])` for all 256 bits (929-935). `c_nbits_to_target` range-checks both limbs to 16 bits, forces the sign bit zero, one-hot selects e in 1..=32 and places the mantissa bytes deterministically (`gadgets.rs` 521-573). Its output is therefore a function of the hashed nBits alone.
   - The `hash <= target` comparator reads the same `work.statement()[PI_TARGET + s]` (943-960). Cumulative work adds the same statement's `PI_WORK + g` limbs (1074-1083).

   So the target the work AIR is evaluated at, the target the PoW check uses, and the target behind the added work are all the CompactDecode of the nBits bytes that are hashed into the block identifier. A work statement for a different nBits fails the 256 `connect`s and cannot satisfy the circuit, whatever a cache returns.
3. **Authoritative anchor (guide §8).** nBits → `pow_words` → `id_latest`. That chain is tied to the node's own header chain by the external verifier, and step by step by the hashPrev weld. The anchor is the node's header chain, not a prover value.
4. **Alternative circuit with a separate work wrap.** `build_cyclic_ivc_canonicity_direct` verifies a work wrap under `add_virtual_verifier_data` (`canonicity.rs` 398-400). Its doc comment says "test and demo only, since its verifier keys are witnessed", and its driver `derive_fold_fixed_point` (`vk.rs` 289) is called only from `tests/consensus_gate.rs`. The production path (`FoldCore::new` → `derive_fold_fixed_point_classed`) uses the classed builder, where `_work_common` is unused and `ClassSet.work_wrap_vd` is never read. That builder also connects the wrap's PI_TARGET to the in-circuit decode (442), so even there a cached wrap could not be reused across nBits.
5. **Native side.** No node-side cache keyed by nBits exists (grep across `node/src`). Native cumulative work is `nChainWork(A) - nChainWork(genesis)` from the index (`DeriveAggVerifyInputs`).

Failure-mode cross-check: l.247 ("cached work proofs keyed by nBits reused …, or the work statement not bound to the header's nBits") is answered by steps 1-2. The second half of l.246 and l.248 belong to ticked siblings.

Settle or confirm: (i) add a negative fold test in which `set_work_witness` receives an nBits different from the header's (for example `HP_NBITS` for a `0x1f7fffff` header). `self.cyc.prove` must fail. Today `canonicity_varying_difficulty.rs` only shows the positive case and a verifier-side cum_work mismatch (rc 5). (ii) Delete `work_proof_for` and `work_proofs` and update the stale FOLD-PRODUCER spec row (spec-statements l.859), so a future change cannot revive a cache that is not keyed by fri_mode or ring depth.

### C. Genesis base-case pins

Claim: in the classed fold (the only production circuit), each value the base case is supposed to fix is either a circuit constant or checked against a pinned table at every step, and every later fold carries the initial values unchanged. Adversary: a prover choosing the base-case witness, including the free inner proof.

Key mechanism: `conditionally_verify_cyclic_proof_or_dummy(condition, inner, common)` (`canonicity.rs` 1183; vendored `cyclic_recursion.rs` 185-206) verifies either `inner` or a dummy. When `condition = 0`, `inner.public_inputs` are unconstrained witnesses. So each base-case value must be fixed by a constraint that does not depend on `inner`, and each carried value must be connected to `inner` so the recursive branch inherits it. Per value:

| Value | Base-case fix | Carry across folds | Verdict |
|---|---|---|---|
| R_genesis (`initial_root`, PI 0..12) | none in-circuit. Only `register_public_inputs` (962-964), and at condition 0 `r_in = initial_root` must equal block 1's `old_root` (1041-1047) | `connect(initial_root, inner_initial)` | **gap**. The external verifier pins it (`abi.rs` 141-143, against the node's `RGenesisStateRootBytes()`). Already filed: `genesis-state-root-not-pinned-in-fold-circuit` |
| Q_genesis (`q_initial`) | `assert_zero(q_initial - const q_genesis_at(ring_depth))` every step (975-985) | `connect(q_initial, inner_q_initial)` (1048-1053) | closes. The depth/genesis pairing issue is known (`fold-genesis-table-not-filtered-by-ring-depth`) |
| registry root (`reg_initial`) | `assert_zero(initial - const reg_genesis)` in `c_bridge_fold_weld` every step (`gadgets.rs` 183-186) | `connect(reg_initial, inner_reg_initial)` (1128-1131) | closes |
| nullifier root (`null_initial`) | same, with `null_genesis` | `connect(null_initial, inner_null_initial)` | closes |
| id_genesis (`id_initial`) | `c_pin_network_from_genesis`: boolean selector per pinned row, `sel*(id_initial - gid) = 0`, `Σsel = 1` (56-97). So id_initial is one of {testnet, regtest} | `connect(id_initial, inner_id_initial)` (1054-1060) | closes as a set pin. The external verifier pins the exact id (`abi.rs` 147-149) |
| network | derived from the selected row; `connect(network, inner_network)`, equated with the block AIR's network | carried | closes |
| parent base fee / payload len / load | `select(condition, inner_*, const BASE_FEE_GENESIS lo/hi, 0, 0)` connected to the block AIR's parent inputs (1160-1176) | not a carried initial value. Later steps use the predecessor's latest values | closes (BASE_FEE_GENESIS = F_FEE = 2 in `state_machine.rs` 14/112, node `ledger.hpp`, `consensus_constants.h` 74 and `CreateGenesisBlock` baseFee 2) |
| root(F_1) / entering frontier | `f1` built from `id_initial` and selected at condition 0; `hist_anchor` re-derived every step (1086-1104) | re-derived | closes (follows id_initial) |
| cum work, height, latest roots/ids from inner | multiplied by `condition` (1074-1084) or selected | — | closes |

The constants (`q_genesis`, `reg_genesis`, `null_genesis`, BASE_FEE_GENESIS, the genesis-table ids) are `builder.constant` values in the baked circuit, so the pinned VK digest fixes them. Whether the source that baked them is the designated one is the job of Bake-input integrity (l.123), which is not in this batch.

Child l.89 (Genesis constant correctness) is not labelled in this batch. Incidental checks: node `R_GENESIS_HEX` (per-limb BE display, `consensus_constants.h` 54) converted by `genesis_roots.h` equals Rust `network_pins::R_GENESIS_HEX` (per-limb LE), computed mechanically, true. Node `Q_GENESIS_HEX` equals the spec KAT `7d4c31d1…e0d65c` (depth 7). I did not re-derive the registry and nullifier sentinel roots from their hash definitions.

Settle or confirm: the R_genesis gap is confirmed by the existing issue's scenario (a MockProver or real prove with `r_genesis = R*` succeeds; `verify_aggregate_impl` rc 5). Every other row is confirmed or refuted by a negative test that perturbs one base-case witness (for example, set the `cyclic_base_proof` reg_genesis slot or `q_initial` to a non-genesis value) and expects `cyc.prove` to fail.

### D. Network genesis pin table completeness

Claim: (a) every network a node binary can run has a pinned genesis header, genesis identifier, MAX_TARGET, ring depth and fold VK, and these agree across the node and the fold; (b) each verifier that consumes untrusted aggregates rejects (never accepts) when its network, genesis or key has no pin. Adversary: a peer or prover supplying aggregates for an unpinned or foreign genesis, or relying on a verifier's default.

(a) Pins per runnable network:
- Runnable set. `specied` is the only node binary (`node/CMakeLists.txt` 255). `AppInitParameterInteraction` returns InitError for `ChainType::MAIN` (`init.cpp` 254-257). `NodeContext::Create` is also called by `node_run_main.cpp` 71, hard-coded to "regtest". So the runnable networks are testnet and regtest.
- Genesis header and id. `CreateGenesisBlock` builds the header from fixed roots and params. Each `C*Params` constructor asserts `GetHash() == *_GENESIS_HASH`, and the assert stays on (`-UNDEBUG`) (`chainparams.cpp` 145-221). The Rust table holds `TESTNET_GENESIS_ID_HEX` and `REGTEST_GENESIS_ID_HEX`. A mechanical byte-reverse comparison with the node's display hashes gives true for both. The node anchors its own chain identity on it: the only parentless header must hash to `hashGenesisBlock` (`AcceptBlockHeader`, code-locations l.288). `DeriveAggVerifyInputs` passes that index genesis hash as gid.
- MAX_TARGET. `TESTNET_POW_LIMIT` is 2^232 (= compact 0x1e010000, matching `network-parameters.json`). `REGTEST_POW_LIMIT` is 2^255-1. Both are enforced natively by `CheckProofOfWork`. The circuit has no MAX_TARGET (known: `fold-nbits-decode-omits-max-target-bound`).
- Ring depth. Testnet uses the default 7 and regtest sets 3. `ConsensusInvariantsHold` ties maturity to depth.
- VK. `FoldVkFor(1, 7)` returns `FOLD_VK` and `FoldVkFor(1, 3)` returns `FOLD_VK_REGTEST` (len 1525). `CheckFoldVkDigest` runs at init whenever a VK is consumed (`init.cpp` 441-444). The verifier profile lists both keys and says "The aggregate keys bind the testnet and regtest genesis blocks" (`baked_genesis_network_bindings` {2, 3}).
- Mainnet. It has a provisional chainparams genesis, no Rust table row (`(Mainnet, None)`) and no baked binding. Since it is not runnable and every verifier fails closed on it (below), the table is complete for the runnable set. It is incomplete only in the sense that the launch needs a rebake, which the code and spec acknowledge ("operational genesis header and identifier are not disclosed here").

(b) Absent-pin behaviour per entry point:
- `FoldVerifier::Verify` returns `VK_UNAVAILABLE` (2) on an empty `FoldVkFor`, so an unknown rulesVersion or ring depth fails closed (`aggregate_verifier_fold.cpp` 34-37). `ClassifyAggCoverage` maps 2 to ConfigUnavailable and rc<0 to TransientUnavailable. `AggCovered` accepts only Exempt/Covered (`node_context.hpp` 162-165). Both the coverage gate (`node_context.cpp` 553-561) and `AggproofAccept` (4665-4682) reject on them. `AggproofVerdict` returns early on `rc<0 || rc==VK_UNAVAILABLE` and does not mark the ancestor verified (4272-4277). The submit path sets only `out_local_unavail` and adopts only on rc 0 (4538-4583).
- Rust ABI `verify_aggregate_impl` returns rc 5 when `network_of_genesis(gid)` is None. That covers mainnet's id and any unknown id. The in-circuit selector set excludes unpinned rows, so no aggregate for an unpinned genesis can exist under the pinned VKs anyway (`abi.rs` 164-177; `canonicity.rs` 56-97). It also rejects any VK whose `num_public_inputs` does not cover the network block.
- Prover-daemon client: `CheckVerifyVk` returns false when there is no pin (`prover_client.cpp` 805-808). `Verify` maps transport, op-rc, malformed or out-of-range verdicts to VERIFIER_UNAVAILABLE (-1), which is rejected as above. The daemon's verifier runs the same `verify_aggregate_impl` network check.
- History receipts: `FoldVkFor` empty returns `HISTORY_VK_UNAVAILABLE`. The ABI re-runs `verify_aggregate_impl` and checks `network_of_genesis` (rc 5) (`node_context.cpp` 5261-5279; code-locations l.766).
- Builds without a fold verifier: InitError on a value-bearing network (`init.cpp` 514-520). Mock verifiers are refused off regtest (525-534).
- Light-serve verifies nothing itself. It serves stored aggregates; whether it serves only verified ones is a separate filed issue (`aggregate-serving-selects-by-store-presence-not-verification`), not an absent-pin path.
- Table well-formedness: `network_of_genesis` calls `genesis_network_table_is_well_formed().expect(...)` at runtime, and `c_pin_network_from_genesis` checks it at build. A malformed shipped table fails loudly rather than resolving wrongly. Failure mode l.252, "checked only in CI", does not apply.

Failure-mode cross-check: l.251 (fallback for mainnet): `live_genesis_id(false)` maps non-regtest to testnet's id, but its only callers are in `testkit.rs` fixtures (passing `true`), so there is no production fallback. l.253 (cross-language drift): checked for genesis ids and R_genesis. l.255 (debug-assert only): `verify_aggregate_impl`'s all-zero genesis guard is a `debug_assert!`, but an all-zero gid fails `network_of_genesis` (rc 5) and the node passes constants, so it is not load-bearing. l.256 (network from chain type with default): the fold derives the network from genesis, and the node never passes a network id. l.259 (ring depth): known issue.

Settle or confirm: (i) an ABI test with the mainnet chainparams genesis id (or any unpinned id) must return rc 5. `an_unknown_genesis_authenticates_as_no_network` covers the native resolver, not the ABI end to end. (ii) A node unit test constructing `FoldVerifier(5)` must get rc 2 and a blocked gate. (iii) The existing CI `check_genesis_network_pins.py` covers (a)'s cross-language agreement. Running it at build or startup is in Enforced freshness checks (l.129), not here.

## Issues filed

- None. Every gap found in B-D is already filed: `genesis-state-root-not-pinned-in-fold-circuit`, `fold-nbits-decode-omits-max-target-bound`, `fold-genesis-table-not-filtered-by-ring-depth`.

## Unanchored findings

- None.

## Out-of-batch findings

These are observations, not filed:
- Stale design record: `node/specs/FOLD-PRODUCER-STATE-MACHINE` (spec-statements l.859) describes `work_proofs` as "proof-of-work target wraps, cached by nBits", and the file has three related leftovers. `FoldCore::new` still bakes a work wrap, used only for row bounds and the fixed-point cache's dummy candidates. `ClassSet.work_wrap_vd` is populated but unread by the classed builder (`_work_common`). `work_proof_for` is dead code. None of this affects soundness today, but it points reviewers at a path that does not run.
- `docs/spec/network-parameters.json` carries a single `max_target` (testnet/mainnet value) and a dummy `publication_genesis`. The testnet and regtest network definitions that the spec says "MUST fix the exact genesis header and identifier, MAX_TARGET, ring depth and VK" exist only in code (`chainparams.cpp`, `network_pins.rs`, `fold_vk.gen.h`) and partly in `verifier-profile.json`. Regtest's MAX_TARGET 0x207fffff appears in no normative artifact. This is a documentation and normativity gap, not an acceptance bug.

## Missing from targets

- Same as the existing `missing.md` entries; no new ones. Still needed for A: advisory exports (Plonky3/Plonky3, telosnetwork/plonky3, 0xPolygonZero/plonky2, Telos plonky2_goldibear) or the operator's `ADVISORIES.md`, the Plonky3 log after cf7bd91 and the plonky2 log after 0.2.2, and the pristine bases, under `targets/specie/deps/`.
- A cargo toolchain (`nightly-2026-10-08`) to run the negative tests proposed in B, C and D. This is an environment requirement.

## Items to add to enumeration lists

- **To `failure-modes.md`**: "Dead or bake-only component-proof caches (work wraps, samples) described in design records as part of the proving path, so a later change re-enables a cache keyed by fewer parameters (nBits only, not fri_mode or ring depth) than the circuit it feeds." (Variant of l.247.)
- **To `failure-modes.md`**: "Base-case value fixed only on the base branch by `select(condition, inner, const)`, with no every-step constant assertion, where a later step could re-enter the base branch." (Variant of l.175-176. Today the selector is height-tied, a ticked sibling, but the base-fee row relies on it.)
- **To `spec-statements.md`**: the FOLD-PRODUCER `work_proofs` row (l.859) should be marked informative or stale, since the code inlines work24 per block. Alternatively, extract the inline-work statement if a node spec states it.
- **To `security-properties.md`**: none new. The Inside-D sub-leaf `Absent-pin fail-closed per entry point` overlaps l.116 (Absent-pin behaviour), which should be labelled separately.
- **To `code-locations.md`**: `node/src/node/node_run_main.cpp` l.71 — a second `NodeContext::Create` caller, hard-coded to regtest, relevant to the runnable-network set.

## Ambiguities / uncertainties

- D's wording "every network a node can run (including mainnet)" can be read two ways. I read it as "mainnet, if runnable, must be pinned". Mainnet is not runnable, and all verifiers fail closed on it, so the claim holds under that reading. Under a stricter reading ("mainnet must have a pin now"), it fails by design until launch. The spec intentionally withholds the operational genesis.
- C: I treat id_genesis pinned to the genesis set {testnet, regtest} plus an exact external check as satisfying "fixes id_genesis". If the strict reading requires a single per-key constant, that is the known ring-depth table issue.
