# Sub-property Audit Run: depth-1 A-D (fork integrity, verifier reproducibility/designation, regression guards, wire-format canonicity)

**Batch**: security-properties.md#verifier-designation-and-build-integrity/vendored-proof-system-fork-integrity (placed under Proof-system soundness in the file), #verifier-designation-and-build-integrity/verifier-reproducibility-and-designation-consistency, #verifier-designation-and-build-integrity/soundness-regression-guards-fail-closed, #verifier-input-handling-and-node-acceptance/wire-format-canonicity-and-parsing. Each item is argued on its own claim. Children were read and argued as part of the item, but they are not ticked from this run.

**Items audited**:
- B (Verifier reproducibility and designation consistency): **gaps filed** (two Info issues):
  - `linked-fold-verifier-not-bound-to-designated-profile`: nothing ties the library the node links to the profile's source trees, settings or reference binary.
  - `release-record-allow-dirty-yields-complete-verdict`: a record assembled on a dirty tree still gets `COMPLETE` and validates.
  The "spec, profile and code agree on acceptance-affecting values" half closes for every value checked (MAX_AGG_SIZE, PI counts 587/57, D_release, release degree, entry points, outer FRI from pinned common) except the known stale set (23/59/62), recorded once below.
- C (Soundness regression guards fail closed): **gap filed** as `native-cyclic-vd-pin-check-has-no-negative-evidence` (Info). The release-time guard chain is fail-closed:
  - `release.sh` → record verdict requires `gate_full` (`fold_vk_pin` and `fold_heavy` markers), the prover suite, release acceptance (prod-FRI marker), mutation matrices at HEAD and executed node evidence;
  - the CMake configure drift checks;
  - the startup pin checks.
  But the single most critical native check (cyclic VD pin in `verify_aggregate_impl`) has no rejecting test or mutation row. Pins are checked only against their own generator (design; recorded).
- D (Wire-format canonicity and parsing): **argument closes** for the in-tree verifier paths:
  - aggregate: `encoding.rs decode_aggregate` (size → magic → version → decode-then-re-encode equality);
  - release proof and VK: `vk.rs deserialize_wrap_proof`, `decode_verifier_only_canonical` plus the cap-height prefix check;
  - release batch: `tx/release_batch.cpp DeserializeUnplaced`; the body release section in `tx/transaction.cpp ReadBridgeInSections`; Rust `tx_wire` trailing checks;
  - receipt: `abi.rs word12_from_bytes_le`, `history_w24.rs verify_leaf_at` path length = k;
  - bundle: `bundle.rs decode_bundle` and node `DecodeWitnessBundle`;
  - P2P framing: AGGPROOF trailing-byte check.
  Plonky2 shape validation fixes every stream-read count (`validate_shape.rs`).

**Items deferred**:
- A (Vendored proof-system fork integrity): deferred a fourth time; the claim cannot be judged from the tree. **Settled in-tree:**
  - (i) every `p3-*` and `plonky2*` crate in `prover/fold/Cargo.lock` and `prover/validity/Cargo.lock` is a path dependency (no registry or git `source`), so the linked code is the vendored tree;
  - (ii) the marker and record inventory, six advisory dispositions and the #7 canonical-bit fix, as in `depth1-A-B-C-D.md` (re-confirmed, not re-derived);
  - (iii) the GoldiBear fork's Polygon base is around plonky2 0.2.2 (the vendored `CHANGELOG.md`'s last entry is `[0.2.2] - 2024-03-21`; the crate is versioned 0.3.9). So the post-base window for upstream plonky2 fixes spans 0.2.3 → current, more than a year of upstream changes.

  **Not settled:**
  - (a) that the tree differs from Telos Plonky3 @ cf7bd91 and GoldiBear @ 3244adf7 only by the recorded patches (no pristine bases);
  - (b) the Telos forks' own divergence from Polygon (undocumented by design per PATCHES.md);
  - (c) whether every advisory or soundness fix after the bases is applied (no advisory list).

  Suggested narrower re-dispatch, unchanged: once the bases, Polygon plonky2 ≥ 0.2.2 history and an advisory export are under `targets/specie/deps/`, dispatch A's two children separately. Start with `diff -r` of `plonky2/src/{recursion,fri,gadgets,plonk/validate_shape.rs,util/serialization}` and `plonky3/{fri,merkle-tree,challenger}`, `p3-uni-stark`.

**Items skipped with reason**: none.

**Sub-leaves identified** (each argued in this run):
- Inside B: `Linked-verifier artifact identity`: the library linked or loaded by `specied` is the designated reference binary, or a reproducible build of the designated source, lockfile, toolchain and settings, checked at build or startup. **Gap (filed).**
- Inside B: `Release-record source cleanliness`: a COMPLETE record implies the lanes ran on exactly the named commit. **Gap (filed).**
- Inside B: `Acceptance-value agreement`: spec, profile, conformance and code agree on MAX_AGG_SIZE, PI counts, D_release, release degree, entry points and outer FRI. **Closes**, except the known stale 23/59/62 set.
- Inside C: `Native verifier check coverage by negatives`: every check in `verify_aggregate_impl` has a rejecting test that fails if it is removed. **Gap (filed)** for the cyclic VD pin. The network-PI and history-anchor checks also lack isolating negatives, but they are defence in depth (the circuit derives both from `id_initial`, which the gid comparison pins), so not filed.
- Inside C: `Skip-as-pass in gated tests`: no gated test returns early and counts as passed while the check it guards did not run. **Recorded, not filed.** `aggregate_kats.rs:56-64` returns early with "NOT a pass" when the fixture's rulesVersion differs; currently unreachable (both fixtures are rulesVersion 1 = `RULES_VERSION`), and the node consumer `fold_aggregate_kat_test.cpp` has no such skip. `release_accept_kats_reproduce_prod` skips without `SPECIE_FOLD_PROD`, but the node's `release_accept_kat_test.cpp` replays the same vectors in prod mode and fails closed.
- Inside D: `Single encoding per accepted object`. **Closes:**
  - every untrusted proof or VK byte string that reaches verification is accepted only if `to_bytes(from_bytes(b)) == b`, so `b` is the unique encoding of the parsed object;
  - every C++ or Rust envelope reader rejects trailing bytes and non-canonical Words;
  - optional sections have a unique form (body bridge-in section absent vs `nrel ≥ 1`; bundle flag 1 vs 2 with count ≥ 2).

## Context loaded

- Process docs: AUDIT-GUIDE, SECURITY-ISSUE-TEMPLATE, AVOIDING-FALSE-POSITIVES (headings and the configuration and Info rules). `context/specie/TARGET.md`; `security-properties.md` in full; `missing.md`. Research input: `runs/sub-properties/depth1-A-B-C-D.md` and `depth1-forks-intarith-vkpin-prodbuild-A-B-C-D.md` in full, and the head of `issues/plausible/fold-cdylib-shared-target-dir-admits-test-seams-build.md`.
- failure-modes.md: "Production verifiers not built, keyed or configured as designated, or a soundness regression not caught" (all subsections, lines 304-375); "Aggregate, wrap or release-batch deserialization accepts a malformed proof or more than one encoding…" (lines 377-391).
- spec-statements.md: #chainagg-public-input-layout, #chainagg-pi-count-and-vk-pin, #aggwire-format-and-limits, #aggwire-vk-pin-sha256, #aggwire-canonical-proof-bytes, #verifying-key-designation, #envelope-profile-selection, #envelope-canonical-encoding, #release-pi-count-57-and-encoding, #release-pi-suffix-d-release, #fpi-consumers-pin-fold-vk, #fpi-designated-profile-table, #phs-adopt-table.
- code-locations.md: node `consensus/fold` (lines 5-126), p2p/rpc (651-685), prover/fold C-ABI section (726-833), repo-level cmake/conformance/ci (2031-2331).
- Code read:
  - prover: `encoding.rs` (whole); `abi.rs` 1-300; `vk.rs` 1-330; `screen.rs` 88-175; `server.rs` 100-200; `bundle.rs` 330-600; `specie-fold/Cargo.toml`; `validity/src/history_w24.rs` 60-126; `validity/src/config.rs` 35-65, `poseidon2.rs` 160-185; plonky2 fork `plonk/validate_shape.rs`, `fri/validate_shape.rs` (grep), `util/serialization/mod.rs` 150-170 and 400-416, `recursion/cyclic_recursion.rs` 120-232, `recursion/dummy_circuit.rs` 132-157; `fold/vendor/PATCHES.md`, `CHANGELOG.md`, `FORK_COMMIT`; both `Cargo.lock` package tables.
  - node: `tx/release_batch.{hpp,cpp}`; `tx/transaction.cpp` 600-760; `p2p/net_processing.cpp` 3355-3470; `consensus/fold/cum_work.hpp`.
  - build, spec, ci: `cmake/Rust.cmake`, `cmake/with-cpu-profile.sh`, `rust-toolchain.toml`; `docs/spec/verifier-profile.json`; `docs/spec/tools/check_release_profile.py`; `ci/release_scope.py`, `ci/release_record.py` 40-142, 208-340, 501-665; `ci/release.sh`; `RELEASING.md` (grep); `ci/prover-gate.sh` 120-210, 290-380, 500-600; `ci/rebake_land.sh` 55-120; `ci/check_wrap_matrix_fresh.sh`; `ci/mutants_fold_step.py` head, `mutants_fold_release.py` rows; `ci/binding_coverage.tsv` (grep).
  - tests: `fold_vk_pin.rs`, `aggregate_kats.rs`, `release_accept_kats.rs`, `consensus_gate.rs` 1950-2020, greps over all `specie-fold/tests`; `node/test/consensus/fold_aggregate_kat_test.cpp` 150-310 and `release_accept_kat_test.cpp` (grep).
  - conformance: both `aggregate_kats/vectors.json`.

## Argument summary

### B: Verifier reproducibility and designation consistency

**Claim (strongest reading).** Two parts:
- (B-i) The designated profile (`docs/spec/verifier-profile.json`: source trees, lockfile, toolchain and build settings, entry points, reference binary) names the verifier that is actually built and linked into every production `specied` and `specie-proverd`. A different verifier cannot be linked without a check failing at build, startup or release-record time.
- (B-ii) The spec, the profile and the code agree on every value that affects acceptance.
- Child: the release record binds source, VK digests, toolchain, FRI and features of what was built, and says COMPLETE only when every required lane ran and passed on that source.

**B-ii argument (closes except known):**
1. Aggregate PI count. Spec 587 (#chainagg-pi-count-and-vk-pin) = profile `aggregate.public_inputs` 587 = pinned common's `num_public_inputs`, enforced by `validate_proof_with_pis_shape` (`plonk/validate_shape.rs:21-24`) under the pinned VK (`abi.rs:115-129`).
2. MAX_AGG_SIZE. Spec `\valMAXAGGSIZE` = 524,288 = `consensus_constants.json` = `consensus_constants.h:103` = `encoding.rs:17`, with a unit test tying Rust to the export.
3. Release. Profile 49/57 PIs, degree 15 and D_release equal the code: `verify_batch_burn_wrap` requires `pis.len() == BATCH_WRAP_NUM_PIS` and the suffix equal to `batch_release_preproc_commitment()`; `check_release_profile.py` cross-checks D_release with `release_accept.json`. The frozen common comes from `include_bytes!` of `release-common.bin` (`pipeline.rs:1138`); the node compares its SHA-256 at startup via `CheckReleaseProfilePin`.
4. Entry points. The profile names `specie_verify_aggregate`, `specie_accept_batch_release_stateless`, `specie_verify_history_receipt` and the mode setter/getter. These are the functions the node calls (`aggregate_verifier_fold.cpp`, `release_verifier_fold.cpp`, `history_receipt_verifier_fold.cpp`). `specie_verify_history_receipt` is `cfg(feature="history")`, which is a default feature.
5. Outer FRI and gates are not separate values: they come from the pinned VK bytes' common data. The inner FRI triple and recursion profile are the **known stale set** (below).

**B-i argument (gaps):**
1. *Source identity at build.* `Rust.cmake:11-38` forces the fold and validity sources to be this checkout's in-tree directories. Every proof-system crate is a path dependency (lockfile check above). `--locked` uses the pinned `Cargo.lock`. So a CMake source build compiles the in-tree vendored code with the pinned lockfile. **But** nothing compares the built tree with the profile's `source_tree_objects`: `check_release_profile.py` does that only in CI against `HEAD`. Settings also differ from the profile's: `--bin specie-proverd` instead of `export_verifier_profile`, no `-C linker=gcc-13`, no `--remap-path-prefix`, optional `simd-avx512`/`x86-64-v4`. And `cargo` is whatever `find_program` found.
2. *Prebuilt.* `SPECIE_FOLD_PREBUILT` links any path with no comparison to `reference_binary.uncompressed_sha256` → **gap**.
3. *Runtime.* The startup checks identify the node's embedded fold VK (self-consistency), the library's release common and D_release (an independent derivation, fail closed), and the FRI mode. Nothing identifies the aggregate verifier code. Fail-closed for what they cover; they do not identify the verifier → **gap**.
4. *Release record.* It binds the commit (`validate` requires head = HEAD and the trees hash; RELEASE_TREES omits `docs/`, but the head equality covers `docs/` at validate time), the VK pin digests and bytes-vs-digest, and step logs with markers. **But**:
   - `build_info()` takes toolchain and features from the environment, `Cargo.toml` text and constants, as the filed cdylib issue already says;
   - `fold_lib_sha256` and `proverd_sha256` are format-checked only (`release_record.py:286-288`);
   - `--allow-dirty` records still reach COMPLETE and validate (`finish_record` and `validate` ignore `dirty_files`) → **gap (filed separately)**.
   - The `attach()` path checks only RELEASE_TREES equality between `here` and the source head, so `docs/` changes in between are not detected. But node evidence must name `node_commit == source_head`, so this is weaker than the dirty-tree gap; recorded only.
5. *SIMD profile.* `simd-avx512` and target-cpu change only the inner STARK's packed Poseidon2 MMCS (`validity/src/config.rs:43-58`, `poseidon2.rs:167-177`). That is the prover side; the node's native verifier is plonky2-only. The full tier checks packed against scalar equality per profile (`prover-gate.sh:302-325`). Not acceptance-affecting for the native verifier; recorded.

**Failure-mode cross-check.**
- "Designated reference verifier binary, prebuilt library or daemon binary linked or spawned from a path with no hash or profile check": present (filed). The daemon binary is also from `SPECIE_PROVERD`/profile table with no hash; its VK is digest-checked by `CheckVerifyVk`, but its verify code is not identified (same root cause, covered in the filed issue's recommendation).
- "Build features or toolchain of the linked verifier differ from those the profile designates": present (settings differ; toolchain is enforced only via rustup).
- "Release-trees hash omits directories…": confirmed (`docs`), but mitigated by head equality in `validate`. Recorded, not filed.
- "Dirty working tree recorded but not counted against a COMPLETE verdict": confirmed, filed.
- "Build configuration in the record … hard-coded": confirmed, already filed (cdylib issue).

**Confirm/refute.**
- Configure with `SPECIE_FOLD_PREBUILT` pointing at a modified library and start a regtest node: expect no failure.
- Run `finish_record` on a synthetic record with non-empty `dirty_files` and all PASS: expect COMPLETE.
- Compare `sha256(target/release/libspecie_fold.so)` from a CMake build with the profile's `uncompressed_sha256`: expect them to differ (different flags and bin), showing that the reference binary is not what nodes run.

### C: Soundness regression guards fail closed

**Claim (strongest reading).** For each way the verifier can be weakened (native verifier code, vendored verifier, circuit, pinned key or profile, build features), some mechanism on the path to shipping or running (build, startup, the release gate and record) rejects the weakened artifact. A check that did not run is never reported as passed.

**Guard chain that holds (fail-closed, cited):**
1. **Pinned key drift**: configure-time regeneration and comparison of `fold_vk.gen.h` and `release_profile_pin.gen.h` (`GeneratedHeaders.cmake`); a mismatch fails the build. At startup, `CheckFoldVkDigest` checks embedded bytes against the embedded digest; `CheckReleaseProfilePin` checks a library-derived common/D_release against the compiled pin (an independent derivation, fatal in production mode).
2. **Circuit drift relative to the pin**: `fold_vk_pin.rs` bakes both production circuits and compares bytes and full metadata. `prover-gate.sh:329-340` requires `2 passed; 0 failed; 0 ignored` and sets `VK_PIN_OK`. `:578-581` fails the full tier without it. `release_record.py` requires the `fold_vk_pin: PASS 2/2` marker in the `gate_full` log (`REQUIRED_OUTPUT`). A pin left stale after a circuit change therefore blocks release.
3. **Test execution integrity**: `run_cargo_tests` and `par_tests` fail on non-zero exit, a missing summary or zero passes. `release_record.validate` re-checks log hashes and markers. Heavy lanes are required through the `fold_heavy` marker.
4. **Circuit weakening with regenerated pins**: only negatives and mutation matrices can catch this. The record requires every runner (requirements, block_tx24, fold_bridge, fold_release, fold_step, fold_wrap, registry_index) to be fresh at HEAD with no survivors (`finish_record` counts MISSING, STALE and INCOMPLETE as missing).
5. **Release verifier**: `node/test/consensus/release_accept_kat_test.cpp` sets prod FRI mode and replays every `release_accept.json` row through the C ABI, failing closed (return 2 on setup faults).

**Gaps:**
- **Native aggregate verifier checks lack isolating negatives (filed).** The cyclic VD pin (`abi.rs:128`) is the one native check on which cyclic soundness rests (`cyclic_recursion.rs:120-126`, #fpi-consumers-pin-fold-vk). There is no test whose input passes `vk.verify` but fails the VD check, and no mutation runner touches it. Every other native comparison (genesis root and id, cum work, height, header fields, padding, non-canonical) has node-KAT negatives (`fold_aggregate_kat_test.cpp:180-260`).
- **Generator-coupled pins (design; recorded, not filed).** Every pin check compares an artifact with the output of its own generator: `fold_vk_pin`, `check_vk_fresh.sh`, `rebake_land` mixed-set, `vendor_integrity --regen`, and `circuit.sh finish`, which regenerates the profile and prover pin inside the checking flow. Only the `EXPORT_VERSION` bump on VK rotation makes a rotation visible. This is inherent (the pin *is* the circuit's output); the independent guard is negatives and mutation matrices, so gap 1 is where this design leans hardest.
- **Skip-as-pass (recorded).** `aggregate_kats.rs` early return (latent, backstopped by the node consumer); `release_accept_kats_reproduce_prod` (backstopped by the node test).
- **`|| true` patterns outside the release path (recorded).** `rebake_land.sh:95-99` (spec-artifacts check passes on a crash) and `check_wrap_matrix_fresh.sh` (empty evidence hash skips; non-strict drift is a note). Neither is the release gate's binding guard: the record independently requires a fresh `fold_wrap` matrix at HEAD, and `spec-artifacts.json` is not on any acceptance path.
- **Freshness only at release, not at build or startup.** The child's wording "run at build or startup" is stricter than the design: a ~470 s bake cannot run at startup. Recorded as an ambiguity.
- **Known stale set (operator, recorded once):** checked-in fold VKs, `verifier-profile.json`, the wrap-matrix pin and derived fixtures predate the source's 23/59/62 raise. As a result, `fold_vk_pin`, `check_release_profile.py` and `check_wrap_matrix_fresh.sh` would all currently be red. That is fail-closed behaviour; the guards are working.

**Failure-mode cross-check.** Each item in "Assurance mechanisms that would catch a soundness regression are weaker than presented" was checked:
- "not run / SKIP counted": recorded (two instances, both backstopped).
- "errors suppressed": `rebake_land`; not on the release path.
- "scripts not invoked": `check_spec_artifact_pins.py` and `constants_equivalence.sh` per code-locations; not re-verified, not on the acceptance path.
- "change routing": `test_map.txt` routes `prover/validity/` to prover-fast. This is caught at release by `fold_vk_pin`, because any AIR change changes the wrapper VD, hence the fold constants and VK.
- "pinned artifact and generator in lockstep": design (above).
- "negatives missing": filed.
- "negative-control harness counts crash": `prover_checks/negative_controls.sh` per code-locations; it guards lint scripts only.
- "release record": covered under B.

**Confirm/refute.** Apply the mutation from the filed issue and run the full gate, the node KATs and all mutation runners: everything is expected to stay green. Also inject `return;` at the top of `aggregate_kats::replay` to confirm that the gate cannot see an early return, while `fold_aggregate_kat_test` still exercises the vectors.

### D: Wire-format canonicity and parsing

**Claim (strongest reading).** For every object an untrusted party can supply that reaches a verifier (aggregate SAGG envelope, release wrap proof and VK, unplaced release batch and the body release section, history receipt path and header, witness bundle), the following hold:
- (i) size, magic and version are checked before parsing;
- (ii) every field element, Word limb and hash limb must be canonical;
- (iii) there are no trailing bytes;
- (iv) decode-then-encode is the identity, so an accepted object has one encoding;
- (v) every stream-supplied count is checked against the expected shape before use;
- (vi) public inputs use one encoding across circuit, native verifier and node;
- (vii) C-ABI statement buffers have fixed, checked lengths.

1. **Aggregate.** `decode_aggregate` (`encoding.rs:41-56`): `len > MAX_AGG_SIZE` → TooLarge, then magic, then version, then `decode_proof_canonical`. That calls `from_bytes` inside `catch_unwind` and requires `proof.to_bytes() == bytes` (`:62-72`). Since `to_bytes` is a function, equality means the input is *the* encoding of the parsed proof (iv). This also rejects trailing bytes (iii) and limbs ≥ p that the plain reader reduces (ii), as shown by the in-file tests (`decode_aggregate_refuses_a_trailing_byte`, `…v_plus_p_in_a_cap_limb`, `…v_plus_p_in_a_public_input`) and the node KAT (`padded_agg`, `non_canonical_agg_field` → rc 3). Size precedes parsing in Rust; the P2P layer also drops `agg.size() > MAX_AGGPROOF_BYTES` before verification and penalises trailing bytes after the AGGPROOF payload (`net_processing.cpp:3361-3389`) (i).
2. **Counts (v).** Stream-read counts are the Merkle path length (`read_merkle_proof` reads a u8, `serialization/mod.rs:406-416`) and the PI count. `vk.verify` first runs `validate_proof_with_pis_shape`: caps at the designated height; opening-set lengths from common data; `public_inputs.len() == num_public_inputs` (`plonk/validate_shape.rs`). FRI shape (`fri/validate_shape.rs`) covers `merkle_proof.len() + cap_height == lde_bits`, per-step arity and `final_poly_len`. `check_cyclic_proof_verifier_data` runs before `vk.verify`, but `from_slice` on a short PI vector errors or panics inside `catch_unwind`, giving rc 4. Compressed proofs are not decodable on any path (only `ProofWithPublicInputs::from_bytes` is called).
3. **Release proof and VK.** `deserialize_wrap_proof` applies the size cap, then `decode_proof_canonical` against the frozen canonical common (`vk.rs:138-146`). The VK goes through `verify_supplied_wrap`: length bounds, the 8-byte cap-height prefix equal to the common's, `decode_verifier_only_canonical` (re-encode equality), then the commitment over the parsed value (`vk.rs:54-90`). Because the parse is canonical, the commitment covers exactly the supplied bytes (#envelope-canonical-encoding). The PI count must be exactly 57 (`vk.rs:203-205`; #release-pi-count-57-and-encoding). The fold side uses the same canonical decoder (`fold_core.rs:389`, `prove.rs:833`).
4. **Release-batch envelope.** `DeserializeUnplaced`:
   - size cap before allocation; `1 ≤ b_cnt ≤ MAX_BRIDGE_PROOFS`;
   - canonical Words (`IsCanonicalWord`); `1 ≤ plen ≤ MAX_RELEASE_PROOF_BYTES`; `1 ≤ vlen ≤ MAX_RELEASE_VK_BYTES`;
   - five canonical param Words; `r.done()` (no trailing bytes).
   `batch_id` is SHA-256 of the raw bytes, which equal `SerializeUnplaced(parsed)` by strictness. The C ABI then requires `releases_len == 4 + n_rel*156` and canonical Words (`abi.rs:687-722`). In block bodies, `ReadBridgeInSections`:
   - the section is either absent or has `nrel ≥ 1`, giving a unique form;
   - it enforces canonical Words, index bounds and gross ≤ MAX, and `1 ≤ nwit ≤ MAX_RELEASE_BATCHES`;
   - Σ b_cnt must equal nrel, and `DeserializeBlockBody` ends with `r.done()`.
   The Rust `tx_wire` readers reject trailing bytes (`tx_wire.rs:501, 562, 637, 679`).
5. **Receipts.** C ABI: `path_len ≤ HIST_PEAKS`, each sibling decoded by `word12_from_bytes_le` (limb ≥ p → rc 8), fixed 292-byte headers. Rust `verify_leaf_at` requires `path.len() == k` for the covering peak (`history_w24.rs:111`). `verify_receipt` recomputes the id with `pow_hash`, which rejects non-canonical roots (`NonCanonicalHeader`). The node pre-gate `CheckHistoryReceipt` repeats the size and canonical checks.
6. **Bundle.** `decode_envelope`: size cap, magic `SWBN`, version, exact state and ring depth. `decode_bundle`: bounded counts, canonical Words, unknown tags rejected, flag 2 requiring ≥ 2 ops (a unique encoding), no trailing bytes. The node's `DecodeWitnessBundle` mirrors it.
7. **PI encoding (vi).** Identifiers are `id_groups_kb` (16 LE 16-bit groups, `pipeline.rs:185-187`), matching #chainagg-public-input-layout. Cumulative work is node big-endian (`CumWorkBE`) reversed to little-endian and then grouped (`abi.rs:156-160`). Roots are compared as canonical little-endian bytes (`word_bytes12_kb`), so a non-canonical node-side root fails closed. Height is `as_canonical_u32`.
8. **C-ABI lengths (vii).** `specie_verify_aggregate` reads fixed-size arrays from raw pointers; every node caller pre-checks sizes (`AggregateInputsWellSized`, `CheckHistoryReceipt`, `FoldReleaseVerifier::VerifyBatch`). The daemon builds exact-length `Vec`s (`server.rs:134-157`).

**Failure-mode cross-check** (deserialization group, item by item):
- reducing decoder: re-encode check on every path;
- check on one path only: all paths (aggregate, release proof, release VK, fold release witnesses) use the canonical decoders;
- trailing bytes: rejected everywhere untrusted;
- inner STARK proof via CBOR: no untrusted inner STARK proof is decoded natively. Inner proofs are prover-internal and verified in-circuit; `serde_cbor` is used only for the local sample cache;
- optional fields: unique forms;
- element counts: shape validation;
- compressed format: not reachable;
- size after parse: no, size comes first;
- gate serializer widening: only pinned VKs carry common data; supplied release VKs are verifier-only;
- panic mapped to accept: every `catch_unwind` maps to a reject code.

All closed.

**Confirm/refute.** The existing negatives already exercise points 1, 3 and 5 (`encoding.rs`, `vk.rs` tests, node KAT `padded_agg` / `non_canonical_agg_field`, `release_accept.json` rows `padded_proof` / `non_canonical_proof_field`). For point 4, a fuzz of `DeserializeUnplaced` ∘ `SerializeUnplaced` round trip (`ci/chainindex_fuzz.sh`-style) would confirm the strict inverse.

### A: Vendored proof-system fork integrity (deferred; see above)

New in-tree evidence this run:
- Lockfile sources: no `p3-*` or `plonky2*` package in either lockfile has a `source`, so all are path dependencies on the vendored trees. This rules out the failure mode in which an unreviewed crates.io or git copy shadows the vendored fork.
- Polygon base point: the vendored `CHANGELOG.md` stops at `[0.2.2] - 2024-03-21`.
- `plonky2_goldibear/audits/` holds only the upstream Least Authority report (pre-fork).

## Issues filed

- `/workspace/audits/aggregate-soundness/issues/plausible/native-cyclic-vd-pin-check-has-no-negative-evidence.md` (Info; violates `#verifier-designation-and-build-integrity/soundness-regression-guards-fail-closed`)
- `/workspace/audits/aggregate-soundness/issues/plausible/linked-fold-verifier-not-bound-to-designated-profile.md` (Info; violates `#verifier-designation-and-build-integrity/verifier-reproducibility-and-designation-consistency`)
- `/workspace/audits/aggregate-soundness/issues/plausible/release-record-allow-dirty-yields-complete-verdict.md` (Info; violates `.../verifier-reproducibility-and-designation-consistency/release-record-binding`)

## Unanchored findings

None.

## Out-of-scope observations (not filed)

- The daemon's `OP_VERIFY` parser (`server.rs:134-149`) ignores bytes after the aggregate and ignores `rules_version`. The client is the node over a local socket, so this is not an untrusted wire. The `rules_version` point is already recorded in an earlier run.
- The block-body release section accepts `plen == 0` / `vlen == 0` (`transaction.cpp:723-741`), while the unplaced batch requires ≥ 1. An empty proof is always rejected later (verifier rc 1, fold decode failure), so this is a parser asymmetry only.
- `CheckFoldVkDigest` passes an empty regtest VK, and `fold_aggregate_kat_test` SKIPs regtest when no regtest VK is embedded (`:310`); the prior code-locations note stands. The regtest network only.
- Known (operator), recorded once: the checked-in fold VKs, `docs/spec/verifier-profile.json`, the wrap-matrix pin and derived fixtures predate the recursion-profile raise in the source (23/59/62); one rebake is pending.

## Items to add to enumeration lists (proposed only; none applied)

- **To `security-properties.md`** (under verifier-reproducibility-and-designation-consistency): `Linked-verifier artifact identity — the fold library and daemon binary a node links or spawns are the designated reference binary or a reproducible build of the designated profile, checked at configure time or startup (prebuilt paths hash-checked, build identity exported and compared).`
- **To `security-properties.md`** (under soundness-regression-guards-fail-closed/negative-evidence-per-check-class): `Native aggregate-verifier check isolation — each check in the native aggregate verifier (cyclic verifier-data pin, genesis root/id, cumulative work, height, tip id, network, history anchor) has a negative whose input passes every other check, plus a mutation row in a release-required runner.`
- **To `failure-modes.md`**: `A test prints "SKIPPED … NOT a pass" and returns, so the cargo summary counts it passed (fixture/version mismatch arms).`
- **To `failure-modes.md`**: `Native check that anchors a witnessed in-circuit value (cyclic verifier data) has only positive tests, because every existing negative fails at an earlier or independent check.`
- **To `failure-modes.md`**: `Release tooling flag (--allow-dirty) admits a run on uncommitted sources and the verdict logic does not count it, so a COMPLETE record names a commit that was not tested.`
- **To `code-locations.md`**:
  - `prover/fold/specie-fold/src/encoding.rs decode_proof_canonical`;
  - `prover/fold/specie-fold/src/vk.rs deserialize_wrap_proof / decode_verifier_only_canonical / verify_supplied_wrap` (canonical decoders);
  - `node/src/tx/release_batch.cpp DeserializeUnplaced`; `node/src/tx/transaction.cpp ReadBridgeInSections`;
  - plonky2 fork `plonk/validate_shape.rs`, `util/serialization/mod.rs read_merkle_proof`;
  - `cmake/with-cpu-profile.sh`; `ci/receipt_capture.py`;
  - `prover/fold/specie-fold/tests/fold_vk_pin.rs`, `aggregate_kats.rs` (skip arm), `node/test/consensus/fold_aggregate_kat_test.cpp` (negative list);
  - `prover/fold/vendor/plonky2_goldibear/CHANGELOG.md` (Polygon base point).
- **To `spec-statements.md`**: none new. #aggwire-*, #envelope-canonical-encoding, #release-pi-count-57-and-encoding and #fpi-consumers-pin-fold-vk cover what was cited. RELEASING.md's "binds one clean source commit" is already under the release-record section header.

## Missing from targets

- Pristine Telos Plonky3 @ cf7bd91, plonky2_goldibear @ 3244adf73897aad38a038531fe2d00168ded50d8, Polygon plonky2 history from 0.2.2 (2024-03-21) to current, Polygon Plonky3 at the Telos branch point, and an advisory export (GHSA list or the operator's `ADVISORIES.md`). Needed for A, both children. Still absent (`targets/upstream/` does not exist). Already in `missing.md`. New detail for the entry: the Polygon base point is plonky2 0.2.2 per the vendored CHANGELOG.
- A cargo toolchain (`nightly-2026-10-08`), to run the mutation and negative described in `native-cyclic-vd-pin-check-has-no-negative-evidence` and to hash a CMake-built `libspecie_fold.so` against the profile's reference binary. This is an environment requirement, not a target dependency.

## Ambiguities / uncertainties

- **C's child "run at build or startup".** I read the parent claim as "before it ships or runs" and accepted release-time guards (full-tier `fold_vk_pin`, record markers) as satisfying it for shipped artifacts. If the coordinator intends per-build or per-startup freshness, the VK-versus-circuit check never meets it by design (a ~470 s bake).
- **B's "identifies the verifier actually built".** I read this as requiring a machine-checked link between the profile and the linked artifact. If the profile is meant only as a reference implementation for third-party verifiers, with nodes free to build from source, then B-i reduces to "the source build is from the designated trees", which holds only for HEAD-at-CI, not for the artifact.
- **The filed C issue's attack step 3** relies on the base-step VD tail being a free witness (dummy branch). This matches upstream plonky2's documented design and the fork's code (`dummy_circuit.rs:147-156`, `cyclic_recursion.rs:120-126`). The issue is a missing-negative/assurance finding; it does not claim a live bypass.
