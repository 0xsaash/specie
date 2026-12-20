# Sub-property Audit Run: verdict independence / Rust mirrors / Lean premises / conformance constants

**Batch**: `security-properties.md` lines 180, 184, 185, 191 (Native entry points → Verdict independence; Mirror and reference faithfulness → Rust native mirrors, Lean model and premise inventory, Conformance vectors and generated constants)

**Items audited**:
- A (Verdict independence from local configuration and host): the argument closes on value-bearing networks (mainnet, testnet). Every consensus-relevant flag is either forced (`-aggproof`, `-provefri=0`, release verifier required, fold build required) or affects only policy or liveness. The weak-subjectivity checkpoint gate is a shipped chain parameter, currently unset (0) on every network. Native hashing is host-independent: BLAKE3 SIMD is compiled out, picosha2 masks to 32 bits, and codecs use explicit shifts. Residuals are recorded, none filed: the compile-time CPU profile of the linked verifier and of the `-prove` daemon (equivalence of packed and scalar arithmetic is test-evidenced only), and regtest config dependence.
- B (Rust native mirrors): the argument closes on values. The Rust `state_machine` matches C++ `ledger.hpp` and the AIR for emission, sec-fee table, release fee and range, capacity load and class, base fee and vsize. I checked these side by side and found no divergence. One fragility was filed as `state-machine-rs-declares-test-only-but-feeds-air-and-node-release-screen` (Info): the header says "test-only", but the module is the AIR's and the node-linked release screen's single source.
- C (Lean model and premise inventory): gap filed as `fold-weld-evidence-for-extractor-gap-targets-legacy-flat-fee-release-composition` (Info). Of the 21 NativeChecks premises, the production node discharges 20 at least as strongly. The 21st, `size`, is discharged only at `SubmitBlock` (already filed: `rule-bodysize-enforced-only-at-submit-gate-not-at-connect`). Decoder scope was already filed (`formal-body-decoder-correspondence-targets-legacy-net-release-decoder`). The fold connect/split gap is covered only by evidence for a retired flat-fee release composition.
- D (Conformance vectors and generated constants): three gaps filed. (1) `conformance-release-envelope-dims-stale-legacy-84-215-vs-source-57` (Low): normative export and generated header give 84/215, while source and spec give 57/936. (2) `bridge-mint-kats-min-release-amount-uses-flat-fee-21002` (Info). (3) `release-vk-size-cap-hand-copies-without-cross-implementation-tie` (Info). The class set {128,256,512} and the release fee formula agree in node, Rust, AIR, fold, Lean, spec, papers and docs.

**Items deferred**: none at the labelled level. Grandchildren of C not argued are listed under Notes.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Verifier-implementation selection is host-independent — the linked fold library's CPU profile (baseline/avx2/avx512, chosen at build) and the -prove daemon's per-machine profile compute the same accept/reject for every aggregate and release proof`. Outcome: holds by design. Profiles differ only in compile-time packed KoalaBear arithmetic. Equality rests on upstream Plonky3 packed/scalar equivalence plus test-only `poseidon2_packed` checks, and no gate runs the KAT corpus across profiles. Not filed; recorded as a residual.
- Inside A: `Regtest verdicts depend on node flags — on regtest without -prove/-aggproof no release verifier is installed and require_verify=false, so release proofs are not verified at connect`. Outcome: true, regtest-only (non-value-bearing). Recorded as out-of-scope.
- Inside D: `Committed conformance export is regenerated from current source before it counts as normative` — fails today (issue 1).

**Context loaded**:
- Docs: AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (first part), SECURITY-ISSUE-TEMPLATE, TARGET.md, security-properties.md in full.
- failure-modes.md lines 378-420 ("Native verdict depends on node-local configuration", "host", the whole "Model or reference drift" subtree).
- code-locations.md entries: blake3_dispatch, picosha2, chainstate_manager gates, state_machine.rs, screen.rs, vk.rs, transaction.hpp caps, consensus_constants generator, proverd_profile, Rust.cmake.
- Prior run `arith-reject-entrypoints-mirror-parents.md` and the plausible issues on Lean accept KATs, the body decoder, body size and the PI-weld gate.
- Code read: `node/src/node/init.cpp` (args, 330-600), `node_context.cpp` (160-195, 545-560, 700-790), `chainstate_manager.cpp` (735-800), `chainparams.hpp/.cpp`, `bridge_state.cpp` (600-700), `consensus_graft.cpp`, `cmake/Rust.cmake`, `cmake/with-cpu-profile.sh`, `cmake/gen_consensus_constants.py`, `ci/constants_equivalence.sh`, `ci/conformance.sh`, `ci/check_fold_weld_faithfulness.sh`, `ci/prover_checks/test_source_guards.py` (proof-cap guard), `node/consensus/ledger.hpp` (1-222), `node/src/consensus/base_fee.h`, `node/src/ledger/ledger_abi.cpp` static_asserts, `prover/validity/src/state_machine.rs` (1-400), `bridge_verify.rs` (40-70, 140-155, 377-384, 455-530), `bin/gen_conformance.rs` (195-280), `air/block_tx24.rs` (286-310), `prover/fold/specie-fold/src/testkit.rs` (2928-3076), `sample_cache.rs` (40-60), `pipeline.rs` (function list), `proverd_profile.hpp`, `prover_client.cpp` (60-100), `formal/Specie/Block/BlockComposition.lean` (NativeChecks, ValidParent), `formal/Specie/Protocol/ValidBlock.lean` (seed/message), `formal/Specie/Block/BridgeReleaseSeam.lean`, `formal/docs/{nativechecks-inventory,bridge-fold-bindings}.md`, `conformance/{consensus_constants,fee_model_kats,bridge_mint_kats,bridge_release_kats,parse_boundary_kats,registration_kats}.json`, `docs/spec/generated/profile-consts.tex`, spec Def. release (847-859) and lines 901-935.

## Argument summary

### A — Verdict independence from local configuration and host
**Claim (strongest reading).** On every network, the native verdict (accept, reject or park) and the post-state for a block are a function of (block, parent chain, `ChainParams` of that network) only. Two honest nodes on different hosts, builds of the shipped configuration, or command lines reach the same verdict, and it is the circuit's. Adversary: a block producer who can choose inputs whose handling might depend on host or flags.

1. **Consensus parameters are per-network constants, not flags.** `ChainParamsFor(net)` (`init.cpp:213-230`) selects `CreateMainNet/TestNet/RegTest`. No CLI arg writes `ConsensusParams`. `nBaseFeeTargetPayload` changes only under the `SPECIE_FEE_TEST_NODE` compile flag, which refuses non-regtest (`init.cpp:247-253`). `nAnchorFloorHeight` / `anchorFloorRoot` come only from chainparams. A grep finds no assignment, so the value is 0 on all networks.
2. **Weak-subjectivity checkpoint gate** (`node_context.cpp:719-767`; `chainstate_manager.cpp:778`). It is installed only if `nAnchorFloorHeight > 0`, a shipped parameter, so it is uniform across nodes of one release. It returns INVALID only for the block at exactly that height whose `root_at` differs from the shipped root. This is a per-release consensus rule, not a local one.
3. **Persisted finality floor and anchor conflicts** (`RaiseFinalityFloor*`, `SPECIE_SET_FLOOR` in the regtest harness `node_run_main.cpp:100`). These restrict reorgs, which is fork choice (out of scope). They are not a per-block validity verdict.
4. **Flags that could change a verdict are forced on value-bearing networks.**
   - `-aggproof=0` → InitError on mainnet/testnet (`init.cpp:355-362`).
   - `-provefri≠0` → InitError (`:365-369`).
   - `-provemock`/`-verifymock` → regtest-only (`EnableMockVerifier`).
   - A build without `SPECIE_HAVE_FOLD` → InitError on value-bearing networks (`:566-575`).
   - `m_require_release_verify = (chain != REGTEST)` (`node_context.cpp:477-480`), and `want_release_verify` always installs `MakeFoldReleaseVerifier` there (`init.cpp:425-427, 503-506`).
   - Release FRI mode is selected and asserted deterministically through the ABI (`SelectAndAssertReleaseFriMode(prove_fri)`), not from the environment.
5. **Flags that remain are policy or liveness only.** `-minreleasebatchfee` reaches only `ReleaseAdmission` (mempool). `-maxmempool`, `-mempoolexpiry`, `-servemembership`/`-servehistory` (serving), `-checkblockindex`/`-checkstatedb` (debug or fsck), the P2P flags, and `-btcanchor*` (anchoring, fork choice) do not touch block verdicts.
   - Environment variables read in production code: `SPECIE_FOLD_*` (caches, debug), `SPECIE_PROVERD*` (daemon binary, profile, socket, timeout), `SPECIE_GPU_MERKLE` (proving), `SPECIE_FOLD_PROD` (consulted only when the FRI mode is unset; the node always sets it). None selects a rule.
   - A daemon verify timeout maps to `VERIFIER_UNAVAILABLE` (`prover_client.cpp:737-801`): transient, never invalid.
6. **Host: hashing.** The node's BLAKE3 is built with `BLAKE3_NO_SSE2/SSE41/AVX2/AVX512` (`node/CMakeLists.txt:16`), so the portable path always runs. The fold uses `blake3` with `features=["pure"]`. `picosha2` (payloadRoot) uses `unsigned long` but masks every add and rotate with `mask_32bit`, giving the same result for 32-bit and 64-bit `long`. Bitcoin's `SHA256AutoDetect` backends are output-equivalent.
7. **Host: byte order and widths.** Specie-native codecs build limbs with explicit shifts (`state_engine.hpp:119`, `xmss_w24.hpp:229`, `wallet_abi.hpp:37`). No `memcpy` of multi-byte integers into consensus values appeared in `node/consensus`, `src/{tx,ledger,chainstate,consensus}`; the `memcpy`s found copy byte arrays. Consensus arithmetic uses fixed `uint64_t` / `unsigned __int128`. The fold build is restricted to x86_64/aarch64 (`with-cpu-profile.sh`), and value-bearing networks require the fold build, so in practice the node is 64-bit.
8. **Host: verifier implementation.** The linked fold library is compiled for one `SPECIE_FOLD_CPU_PROFILE`. With `-prove`, aggregates are verified by a daemon whose profile is picked per CPU at run time (`proverd_profile.hpp`). Profiles differ only in packed KoalaBear arithmetic (`-Ctarget-cpu`, `simd-avx512` → `p3-koala-bear/nightly-features`). Agreement rests on packed/scalar equivalence. This holds by upstream design and test evidence; no in-tree gate checks it across profiles. **Residual, not filed** (no concrete divergence; overlaps the deferred node-prover-trust "designated build" leaf).

**Gaps:** none filed. Residuals: step 8, and regtest config dependence (Notes).

### B — Rust native mirrors
**Claim.** Every Rust function the node (through the linked fold) or the prover uses to make a native decision computes the same value as the C++ node and the AIR.

1. **Inventory of production consumers.** `grep state_machine::` across `prover/fold/specie-fold/src` and `prover/validity/src`:
   - release screen: `check_release_amount` (`screen.rs:100`);
   - fold parse/rule screen: `emission`, `AGG_LAG`, `MAXCB`, `release_fee`, `release_net`, `FLOOR`, `MAX_RELEASE_AMOUNT` (`prove.rs`);
   - fold classes: `SIG_CLASSES`, `TOP_SIG_CLASS`;
   - AIR: `SEC_FEE_BPS`/`SEC_FEE_BPS_MAX`/`HALVING_INTERVAL` (`block_tx24.rs:4351`), `realized_fee`/`vsize`/`BASE_FEE_GENESIS` (`:19`).
2. **Side by side with C++ `ledger.hpp`:**
   - `emission`: identical.
   - `sec_fee_bps`: tables equal; `k>=11` vs `k>=len(=11)`.
   - `sec_fee`, `release_fee`: u128 vs `__int128`, `max(F_FEE, ·)`.
   - `check_release_amount` vs `release_net`: AmountRange `>u32::MAX` vs `>A_MAX` with `A_MAX = 2^32-1` (`poseidon2.hpp:87`). Same accept set; codes differ only in diagnostics.
   - `block_load`: ceil on both sides. `block_capacity_load`: `s_real/8+1` on both sides. `block_capacity_class`: first fit; `None` vs `0`.
   - `base_fee_next`: identical, including min step 1 and the `saturating_sub` vs `delta>=bb?0` equivalence for `delta <= bb/8`.
   - `vsize` / `payload_vbytes` / `VSIZE_REF` / `RELEASE_VBYTES`: identical constants. `WIRE_V2_EXTRA == WIRE_LOCK_EXTRA`.
3. **Against the AIR.** The AIR imports the Rust sec-fee table, so Rust and AIR cannot differ on it. AIR RELF = `floor(2 bps gross/1e4)` without `max(F_FEE)`. This is safe because `2*bps*FLOOR/1e4 >= F_FEE` for every era (const-asserted, `block_tx24.rs:294-310`), and any release with `net >= FLOOR` has `gross > FLOOR`. The C++ `BaseFeeNext` (generated constants) and `specie_core::base_fee_next` (hand constants) coexist. Production networks use the latter (`target == TARGET_PAYLOAD_BYTES`, `node_context.cpp:191-194`), and the values are equal.
4. **Ties keeping C++ and Rust equal.**
   - `static_assert`s against the generated header for F_FEE, FLOOR, VSIZE_REF, REGISTRATION_FEE, MIN_LOCK, MAX_RELEASE_AMOUNT, RELEASE_VBYTES, AGG_LAG, EMISSION_INITIAL, HALVING (`ledger_abi.cpp:17-32`, `transaction.cpp:26-42, 506-508`).
   - `fee_model_kats` (sec-fee heights cover epochs 0..12).
   - `diff_consensus` `CheckMathSample` (emission, base fee, sec fee, release fee and net, at edges and random).
   - `check_capacity_class` hand vectors.
   - **Gap (fragility):** `SEC_FEE_BPS`, `SIG_CLASSES`, `BASE_FEE_MAX`, `BASE_FEE_MAX_CHANGE_DENOM` and `MAX_PAYLOAD` in `ledger.hpp` have no compile-time tie, and the Rust header calls the live source "test-only". Filed Info.
5. Other mirrors (release screen PI binding, `tx_wire` parse, fold pre-screens) were argued by earlier runs (release binding, body parse, pre-check children). I did not redo them.

### C — Lean model and premise inventory
**Claim.** Each premise the Lean soundness theorem assumes natively is a check production performs on the same values. The model's bindings match production. The gates the model reasons about are the production circuit's, with uncovered parts identified and covered.

1. **NativeChecks (21 fields, `BlockComposition.lean:326-363`) against production:**
   - `height`, `prev`: index-derived.
   - `version`: exact natively. The inventory text calling it "a minimum" is stale doc, recorded by an earlier run.
   - `pow`, `difficulty`: native `RequiredBitsForHeader` gives powLimit for parent height < 1 (anchor height 1 on main/test, `chainparams.cpp:148,181`) and ASERT from height 2, matching Lean `height<2 → MAX_TARGET_NBITS`. Regtest natively uses powLimit at every height, which is narrower than Lean's ASERT premise, but regtest is non-value-bearing.
   - `time`: MTP.
   - `parses`: decoder scope already filed.
   - `payload`.
   - `size`: SubmitBlock only, already filed.
   - `capacity`: class ≠ 0 ⇔ load ≤ 512.
   - `ring_root`, `execution_root`: `DeriveV9Transition`; a mismatch at connect parks rather than rejects, but the block is never connected.
   - `release_height`, `bridge_ops`: production is stronger (adds contiguity and batch cap).
   - `release_amounts`: CheckRelease.
   - `tx_nonempty`.
   - `wire_sig`: abstract `SigVerify`. `message` binds `netId`/`forkIdAt` (`ValidBlock.lean:166-176`).
   - `head_rules`: PrescreenBody expiry plus ledger fee ceiling.
   - `lock_chain`, `register_chain`: derivation by construction. The inventory cites a non-existent `Reject::RegParamsChainId`, already noted.
   - `lock_amount`: production `MIN_LOCK > FLOOR` is stronger.
2. **Extractor coverage.** `formal/extracted/` holds block AIR, WOTS, ring, registry, nullifier, chain-id and balance components. No fold, wrap, canonicity or bridge-block circuit is extracted. `bridge-fold-bindings.md` names the fold `connect`/`split_le` gap and covers it with marker tests. **Gap:** those tests (`release_bridged_component`, `_effect_binding`) build `testkit::wrap_composed_release_bridged`, which constrains `gross = net + F_FEE` with a single burn proof and 84-PI layout. Its only production hook (`sample_cache::load_bridge`) has no callers. Production uses the batch-burn and bridge-block circuits with the ad-valorem fee. `BridgeReleaseSeam.NodeReleaseValidFull` omits the fee relation and the cap. Filed Info.
3. Not argued here (see Notes): completeness-corollary premises (`WitnessComplete.lean`) and the model bindings for `root(F_1)` and PI count.

### D — Conformance vectors and generated constants
**Claim.** Each consensus number has one source. Generated artifacts (JSON export, C++ header, spec macros) equal it, and documentation agrees.

1. **Pipeline.** Rust source → `gen_conformance` → `consensus_constants.json` → `gen_consensus_constants.py` → `consensus_constants.h` (build-time drift check) and `gen_spec_consts.py`/`gen_spec_artifacts.py` → `consts.tex`/`profile-consts.tex`. Gates: `ci/constants_equivalence.sh` and `ci/conformance.sh` step 1 (regenerate and diff).
2. **Class set.** `[128,256,512]` in JSON, generated header, `ledger.hpp`, `state_machine.rs`, fold `SIG_CLASSES` (test-equal), `fold_vk.json` `classes`, Lean `ClassShape.lean:88`, spec `\valSIGCLASSES`, SPEC-COMPANION, papers. Consistent.
3. **Release fee.** `max(F_FEE, ⌊2 r_bps a/1e4⌋)` in spec Def. release, SPEC-COMPANION, REJECT-REASON-CHANNELS, papers, C++, Rust and AIR. Consistent. **Gap:** `bridge_mint_kats.json` `min_release_amount = 21002` comes from a flat-fee formula; the true value is 21016. Filed Info.
4. **Bridge-proof limits.** 2^19/2^18 in C++, `tx_wire`, `vk.rs`, relayer and spec macros. They are not in the JSON export. The proof cap has a regex guard. The VK cap has no C++-to-prover tie. Filed Info.
5. **Release envelope dimensions.** The committed JSON, generated header and `profile-consts.tex` say `release_num_pis` 84 / width 215. The generator now emits 57 / 936. The spec says 57. The only consumer self-compares. **Gap**, filed Low. The committed export would fail its own regeneration gate, which suggests it predates the source. These are not the recursion-profile values recorded as known.
6. **Known item.** The checked-in fold VKs, `verifier-profile.json` and derived fixtures predate the 23/59/62 recursion raise. This is recorded once as known and not pursued.

**Issues filed**:
- `/workspace/audits/native-circuit/issues/plausible/conformance-release-envelope-dims-stale-legacy-84-215-vs-source-57.md` (Low)
- `/workspace/audits/native-circuit/issues/plausible/bridge-mint-kats-min-release-amount-uses-flat-fee-21002.md` (Info)
- `/workspace/audits/native-circuit/issues/plausible/release-vk-size-cap-hand-copies-without-cross-implementation-tie.md` (Info)
- `/workspace/audits/native-circuit/issues/plausible/state-machine-rs-declares-test-only-but-feeds-air-and-node-release-screen.md` (Info)
- `/workspace/audits/native-circuit/issues/plausible/fold-weld-evidence-for-extractor-gap-targets-legacy-flat-fee-release-composition.md` (Info)

Referenced, not re-filed: `rule-bodysize-enforced-only-at-submit-gate-not-at-connect`, `formal-body-decoder-correspondence-targets-legacy-net-release-decoder`, `lean-release-accept-evidence-targets-legacy-single-release-gate`, `production-fold-compositions-outside-graph-pi-weld-gate`, `daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs`.

**Unanchored findings**: none.

**Out-of-scope observations**:
- Regtest: without `-prove`/`-aggproof`, `require_verify = false` and no release verifier is installed, so a regtest validator connects release blocks without verifying proofs (`bridge_state.cpp:625, 653, 693`). The verdict depends on flags, but only on the non-value-bearing network.
- `testkit` is a public, non-`cfg(test)` module of the production `specie-fold` crate. The production `prove.rs` imports `testkit::{signed_spend, xmss_fixture_*}` in some functions (lines 1481, 1536, 1755). This was not traced further. It is likely test helpers compiled into the cdylib.

**Notes (unlabelled items, not ticked)**:
- C grandchildren: "Soundness premises are discharged by production" was argued (step C.1; holds apart from the filed size issue). "Decoder correspondence scope" was already filed. "Extracted gate coverage" was argued (C.2; gap filed). "Completeness premises cover the node's domain" was **not** argued; re-dispatch on `formal/Specie/Machines/WitnessComplete.lean` and the corollary's hypotheses. "Model bindings and residual hypotheses" was argued only for network id in the digest; `root(F_1)` and PI count were **not** argued.
- A grandchildren: "Configuration independence" and "Host independence" were both argued in A.1-8. They could be ticked after a focused re-dispatch confirms step 8 (CPU profile equivalence).

**Items to add to enumeration lists** (proposed only):
- **To `security-properties.md`**: under Verdict independence → Host independence: `Verifier build selection is host-independent — every CPU-profile build of the linked fold library and of the prover daemon returns the same verdict for every aggregate and release proof`.
- **To `failure-modes.md`**:
  - `Normative export committed from an older source (export fails its own regeneration gate) while consumers compare the export to headers generated from it`.
  - `Conformance generator emits a derived field (minimum amount) from a retired formula while sibling fields use the live rule`.
  - `Extractor-gap evidence (marker tests, binding tables, Lean seams) built on a retired testkit composition whose only production hook is dead code`.
  - `Source-of-truth module documented as test-only while production circuits and node-linked verifiers import it`.
- **To `code-locations.md`**:
  - `prover/fold/specie-fold/src/sample_cache.rs:load_bridge` (dead hook to `make_one_composed_release24_bridged`).
  - `prover/fold/specie-fold/src/testkit.rs:wrap_composed_release_bridged` (flat-fee constraints).
  - `formal/Specie/Block/BridgeReleaseSeam.lean:NodeReleaseValidFull`.
  - `ci/check_fold_weld_faithfulness.sh`.
  - `ci/prover_checks/test_source_guards.py` (proof cap guard).
  - `node/src/tx/release_batch.hpp:46` (static_assert 791548).
  - `node/test/equivalence/diff_consensus/diff_consensus_test.cpp:CheckMathSample`.
  - `node/src/chainstate/consensus_graft.cpp:RequiredBitsForHeader` (regtest powLimit).
  - `node/src/node/init.cpp:330-600` (flag gating).
- **To `spec-statements.md`**:
  - spec lines 901-904 and 935: "wrapper ... $57$ public inputs"; "PI[49:57] = D_release".
  - `docs/spec/spec-artifacts.json` registration_kats normative_scope: "release_trace_width and release_num_pis normative".

**Missing from targets**: none needed. No toolchain is available, so `ci/conformance.sh`, `ci/constants_equivalence.sh` and the cross-profile KAT runs could not be executed.

**Ambiguities / uncertainties**:
- Whether the stale 84/215 export is part of the operator's pending rebake. The values are not recursion-profile values, so I filed them. The validator may merge them into the known item if the operator confirms.
- Tests that would settle the residuals: (a) run `specie_verify_aggregate` and `specie_accept_batch_release_stateless` from baseline, avx2 and avx512 builds over the aggregate and release KAT corpora plus mutants, and compare rc vectors; (b) `ci/conformance.sh` on this tree (expect a step 1 diff); (c) change `tx_wire::MAX_RELEASE_VK_BYTES` and confirm no non-relayer gate fails.
