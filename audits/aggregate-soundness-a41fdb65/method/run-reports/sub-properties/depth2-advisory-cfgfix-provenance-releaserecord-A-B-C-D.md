# Sub-property Audit Run: depth-2 A-D (advisory coverage, verifier configuration fixation, pinned-artifact provenance, release-record binding)

**Batch**: `security-properties.md` l.50 (Proof-system soundness / Vendored proof-system fork integrity / Upstream advisory coverage); l.117 (Verifier designation and build integrity / Verifying-key and parameter pinning / Verifier configuration fixation, children l.118-120 read as composition only); l.121 (… / Pinned-artifact provenance, children l.122-124 read as composition only); l.127 (… / Verifier reproducibility and designation consistency / Release-record binding).

## Items audited
- B (Verifier configuration fixation: the compile-time and runtime configuration each verifier runs under is the designated one and cannot vary with input, environment, thread order or cached state): the argument closes for every in-tree production verifier. The aggregate, daemon-verify and history-receipt verifiers take all configuration from the pinned VK bytes and do not depend on the FRI mode. The release screen depends on the process FRI mode, which `specied` and `specie-proverd` fix explicitly before first use, failing closed on conflict. One fragility gap, filed at Info: the library's exported release screen falls back to the dev FRI parameters when no caller fixed the mode. See `release-screen-abi-runs-under-process-fri-mode-defaulting-to-dev`.
- C (Pinned-artifact provenance: pinned keys, profiles and baked constants correspond to the current designated circuit source and cannot be changed by regeneration inputs outside it): the argument closes on mechanism. Production bake inputs (durable fold cache, class samples, env-selected FRI mode) are all anchored to the pinned fold VK digest or checked at startup. Regeneration inputs outside the source (`SPECIE_FOLD_PROD`, `--full`, `RING_DEPTH`, GPU Merkle) are caught by the full-tier `fold_vk_pin` metadata and VK equality check, which is a required release-record marker. The known stale pins (23/59/62 rebake pending) are recorded once as known and not filed. A residual, already covered by an existing issue, is in the argument below.
- D (Release-record binding: the release record of a shipped artifact binds the source tree, fold VK digests, toolchain, FRI parameters and features actually built, and reports a complete verdict only when every required soundness lane ran and passed): there is a gap. The verdict counts absent lanes as passed, and `validate` neither re-derives the verdict nor checks the lane set or the mutation evidence. Filed at Info as `release-record-verdict-counts-absent-lanes-as-passed`. The other D gaps (dirty tree; toolchain, features and artifact not measured) are already filed. They are cited below and not re-filed.

## Items deferred
- A (Upstream advisory coverage: each published advisory against Plonky3 or plonky2 is patched or genuinely unreachable in the production configuration): deferred again. `targets/upstream/` still does not exist, and the container has no network. The tree holds no GHSA or RustSec export and no upstream changelog after the bases (`prover/validity/vendor/PATCHES.md` records six dispositions: GHSA-m23j, -3g92, -hj49, -vrmm, -f69f, -vj64; `prover/fold/vendor/PATCHES.md` records none). The "each published advisory" quantifier therefore cannot be closed, and I did not fill it from memory. A re-dispatch needs:
  - (1) GHSA advisory exports for `Plonky3/Plonky3`, `0xPolygonZero/plonky2`, `telosnetwork/plonky3` and the Telos `plonky2_goldibear` fork, plus RustSec entries for `p3-*` and `plonky2`;
  - (2) the pristine bases `plonky3-telos-cf7bd91` and `plonky2_goldibear-3244adf7`;
  - (3) upstream history after those bases, to map each fix commit to a file and function.
  
  With those inputs a narrow dispatch can be a pure mapping exercise: for each advisory, the patched or unreachable site in the vendored tree.

## Items skipped
- None.

## Sub-leaves identified
- Inside B: `Exported verifier entry points fail closed on an unset or non-production mode`. The library ABI (`specie_accept_batch_release_stateless`) refuses, rather than defaults, when the process FRI mode is unset or is dev for a value-bearing network id. Outcome: does not hold (dev default). Filed at Info.
- Inside B: `Verifier implementation selection is not environment-controlled`. The daemon binary that does all aggregate verification for a `-prove` node is chosen by `SPECIE_PROVERD`, or by CPU detection plus `SPECIE_PROVERD_PROFILE`, and is identified only by the VK it self-reports. Outcome: an environment-controlled verifier choice. It is covered in substance by the filed `linked-fold-verifier-not-bound-to-designated-profile` and `aggregate-serving-selects-by-store-presence-not-verification`, so it is not re-filed.
- Inside C: `Gate-semantics rotation`. A change to a custom gate's native constraint code (or a constant table inside it) changes the relation the node verifies without changing the pinned VK bytes, because the VK names gates by serializer tag only. Outcome: true by plonky2 construction for native-only edits. Covered by the filed `vendored-proof-system-forks-have-no-content-pin` (native verifier code moves no pinned artifact). Edits to `eval_unfiltered_circuit` do move the fold VK through the cyclic in-circuit verifier.
- Inside D: `Verdict completeness over the required lane set`. Outcome: does not hold. Filed.

## Context loaded
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (skimmed), SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; the property paragraph and full tree; `missing.md`.
- Code:
  - `prover/fold/specie-fold/src/{config.rs, abi.rs, fold_cache.rs, sample_cache.rs, fold_core.rs (FoldCore::new), pipeline.rs (OnceLock caches 420-860, 1110-1160, 1540-1700), vk.rs (fold_verifier_bytes/fold_vk_digest), server.rs (verify paths), native.rs (fri_params use), encoding.rs (decode_aggregate), gate_serializer.rs, bin/gen_fold_vk.rs, bin/specie-proverd.rs, tests/fold_vk_pin.rs}`;
  - `prover/validity/src/{signing_domain.rs, bridge_verify.rs (burn_domain)}`;
  - vendored plonky2 `circuit_data.rs` (`standard_recursion_config_kb`), a sweep of vendored verifier code for globals and env reads;
  - `node/src/node/init.cpp:330-560`, `node/src/consensus/fold/{fold_vk.hpp, aggregate_verifier_fold.cpp, release_verifier_fold.cpp, release_verifier.hpp, prover_client.cpp (daemon_path, CheckVerifyVk, PreflightVkDigest, spawn)}`;
  - `cmake/gen_fold_vk.py`, `cmake/GeneratedHeaders.cmake`;
  - `ci/{release_record.py (all), release.sh, release_scope.py, prover-gate.sh (cache env, fold_vk_pin stage), check_vk_fresh.sh, vendor_integrity.sh, rebake_land.sh, mutants_lib.py (EVIDENCE_PATHS)}`; `RELEASING.md`.
- Spec: `#verifier-profile-fri-params`, `#verifier-profile-designation-requirements`, `#verifier-profile-no-test-modes`, `#verifier-profile-vk-trust`, `#vp-entry-points`, `#vp-runtime-fri-mode-and-inner-fri`.
- Failure modes: l.308, 313-314, 322-332 (runtime FRI mode, memoized caches, stale pins, unbound binaries/features), l.355-364 (gating checks), l.373-377 (release record not binding the artifact).
- Prior runs consulted as research only: `depth1-forks-intarith-vkpin-prodbuild` (C.6 runtime FRI mode), `depth4-advisory-releaseverify-grossamount-frontier` (frozen release common), and the A-deferral history. Every step below was re-read in code.

## Argument summary

### B. Verifier configuration fixation

Claim (strongest reading): for each untrusted-proof verifier (node aggregate verification, history receipts and light-serve via the same path, the release screen, the prover-daemon client), every configuration input is fixed to the designated value. That covers the proof-system types, the recursion config, the FRI parameters, the key and common data, the preprocessed pins, and any process-global derived state. No input byte, environment variable, thread interleaving or cached artifact can change it.

1. **Compile-time types.**
   - The aggregate verifier is `VerifierCircuitData<KoalaBear, C = Poseidon2KoalaBearConfig, D = 8, NHO = 8>` (`config.rs:69-73`, `abi.rs:116`).
   - The inner wrap config is `MyConfig2` with `Challenge2 = BinomialExtensionField<_, D_INNER = 8>` (`config.rs:155-162`).
   - The alternative `MyConfig` (degree-4 challenge) is used only in `testkit.rs:304`, not on any verifier path.
   - The recursion config `standard_recursion_config_kb` is constant (vendored `circuit_data.rs:135-156`) and is used by every wrap builder.
   - Children l.119 composes.
2. **Aggregate verification is mode-independent and key-fixed.**
   - `specie_verify_aggregate` → `verify_aggregate_impl` decodes the VK from the caller's bytes (`abi.rs:115-120`). It decodes the proof against that VK's common data (`encoding.rs:42-56`), then runs `check_cyclic_proof_verifier_data` and `vk.verify` (`abi.rs:127-130`).
   - FRI parameters, gates, challenge counts and PI count all come from the VK bytes. Nothing on this path calls `fri_params()`/`active_fri_mode()` (the only readers in the crate are config.rs, native.rs, pipeline.rs and sample_cache.rs, none on this path).
   - Every node caller passes `FoldVkFor(rules_version, ring_depth)` (`aggregate_verifier_fold.cpp:34`, `fold_vk.hpp:52-61`). Input can only select "no key" (rulesVersion ≠ 1 → `VK_UNAVAILABLE`).
   - The embedded bytes are digest-checked at startup (`CheckFoldVkDigest`, `init.cpp:443-446`).
   - The daemon path verifies with its baked VK (`server.rs:122-160, 279-306`). The node accepts that VK only if its SHA-256 equals the pin, at connect and on reconnect (`prover_client.cpp:390-411, 805-818`).
   - Network: `network_of_genesis(gid)` uses node-supplied pins. The domain used by the screen is the explicit `network.domain_limbs(height)` (`screen.rs:161`), not the thread-local trace domain (`signing_domain.rs:91-104`, which is used only for trace generation).
3. **Release screen: FRI-mode dependent, fixed at init.**
   - `canonical_batch_burn_common()` selects PROD (the pinned `release-common.bin`) or DEV (built from source) by `active_fri_mode()` (`pipeline.rs:1130-1150`).
   - `batch_release_preproc_commitment()` is a `OnceLock` derived with `make_config2()` → `fri_params()`, which freezes the mode on first use (`pipeline.rs:565-576`, `config.rs:212-228`).
   - `set_fri_mode` is compare-and-swap once and returns `Err` on conflict (`config.rs:179-191`).
   - `specied`: `SelectAndAssertReleaseFriMode(prove_fri)` runs whenever a release verifier is installed. It runs before `MakeFoldReleaseVerifier` (`init.cpp:424-440, 507-509`), and it fails start-up on conflict or read-back mismatch. `prove_fri ≠ 0` is refused on value-bearing networks (`:365-371`). `CheckReleaseProfilePin` then compares SHA-256 of the source-derived common and the same `OnceLock` `D_BATCH_RELEASE` with the compiled-in pin (`release_verifier_fold.cpp:76-87`, `abi.rs:762-790`). The check and the later use therefore share the `D_release` instance.
   - The pinned `release-common.bin` that the screen actually uses is tied to the same pin at build time by `gen_release_profile_pin.py` (sha(bin) == JSON). So startup-check(source-derived) == pin == include_bytes(file), except with a prebuilt library (filed: `linked-fold-verifier-not-bound-to-designated-profile`).
   - `specie-proverd`: `FoldCore::new` calls `set_fri_mode(fri_mode)` first and panics on conflict (`fold_core.rs:242-246`). Children l.118 composes for these two processes.
4. **Memoized state** (child l.120).
   - Verifier-path `OnceLock`s: `D_RELEASE`, `D_BATCH_RELEASE`, `D_BRIDGE_BLOCK`, `PROD_COMMON`, `DEV_COMMON`. Each depends only on the FRI mode. Each `make_config2`-derived lock freezes the mode as it initialises, so it cannot be read under another mode. PROD and DEV commons are separate statics.
   - The shape-dependent caches (`class_circuit_slot` C128/C256/C512 keyed by NTX only; `try_wrap_real_bridge_block_cached`, `wrap_real_batch_burn_cached` built from the first bundle's builder) are prover and bake-side only. A mis-keyed entry yields a non-verifying proof or a bake that fails the VK anchor, never an acceptance.
   - Vendored verifier code has no env reads or globals on verify paths. The exceptions are the GPU Merkle callback and env, which apply to tree building only, and `SPECIE_FOLD_DEBUG_ROWS` (logging).
5. **Environment reads on verify paths.** `SPECIE_FOLD_DEBUG`, `WRAP_PROFILE` and `SPECIE_RELEASE_PROFILE` only log. `SPECIE_FOLD_PROD` is read only as the fallback in `active_fri_mode`/`fri_params`. That fallback is the gap below.

**Gap (filed, Info).** The fallback makes the library's exported release screen fail-open. With the mode unset and `SPECIE_FOLD_PROD` unset, the screen verifies against the dev common and dev `D_release` (28 queries, log-blowup 2, 8 grinding bits) even for `network_id = 1`. It holds today only because every in-tree process calls the setter first. The spec requires "The verifier initializes FRI mode 0 before constructing common data or verifying a proof" (`#verifier-profile-fri-params`) and "Verifiers MUST use the designated profile and key rather than library defaults" (`#verifier-profile-vk-trust`). The library default contradicts the latter.

Fault-injection/tests that would confirm or rule out:
- (i) A unit test calling `specie_accept_batch_release_stateless(1, …)` in a fresh process without the setter, asserting refusal; today it would screen under dev.
- (ii) A node test that moves a `fri_params()` call ahead of `SelectAndAssertReleaseFriMode`; expect start-up refusal (fail-closed, already true).
- (iii) A test asserting `dummy_batch_burn_wrap().0.common == canonical_batch_burn_common()` in production mode, as proposed earlier.

### C. Pinned-artifact provenance

Claim: the pinned fold VKs (`conformance/{mainnet,regtest}/fold_vk.{bin,json}` → `fold_vk.gen.h`), the release profile (`verifier-profile.json`, `release-common.bin` → `release_profile_pin.gen.h`) and baked constants (class VDs and preprocessed commitments, work/ring/bridge VDs, batch common) equal what the current designated source generates. No cache file, environment setting or generator flag outside the source can change them.

1. **Runtime baking is anchored.**
   - The durable fold cache is keyed by (ring depth, FRI mode, pinned digest) (`fold_cache.rs:72-80`).
   - In production mode a loaded or freshly baked circuit must satisfy `sha256(fold_verifier_bytes(cyc)) == pinned` (`fold_cache.rs:487-503`). A mismatch is rejected on load, and a fresh bake that mismatches panics.
   - `fold_verifier_bytes` serializes verifier-only data (circuit digest, constants/sigmas cap) plus the full common data (`vk.rs:312-323`). So every baked constant, gate list, config and PI count is under the digest. The unanchored parts (`tgts`, prover-only data, class sample proofs) affect only proving.
   - Class samples are self-verified on load (`sample_cache.rs:151-192`). That check is circular, since the proof is checked against its own VD (Guide §8). The production relation they feed is nevertheless anchored by the fold-VK check above.
   - So in production no cache file or env setting can change the baked relation (child l.123 composes). Dev mode is unanchored by design and is refused on value-bearing networks.
2. **Regeneration is guarded by an independent re-bake.**
   - `gen_fold_vk` takes its FRI mode from `SPECIE_FOLD_PROD`, its class ladder from `--full` and its depth from `RING_DEPTH`. It writes the pin unconditionally, marked `"status": "provisional"` when not production (`gen_fold_vk.rs:13-22, 112-160`).
   - `cmake/gen_fold_vk.py` does not inspect `status` or `fri`.
   - The guard is `tests/fold_vk_pin.rs`. It bakes with `FoldProver::new_with_ring_depth(0, …)`, i.e. production mode set explicitly, and requires byte equality with the pin. It also requires exact metadata: `"status": "production"`, `classes == SIG_CLASSES`, `fri == fri_params()` and the outer config (`fold_vk_pin.rs:19-64`).
   - The full-tier gate runs it with `SPECIE_FOLD_CACHE_DIR` unset (`prover-gate.sh:45, 329-340`; the proof cache is activated later at `:393`), so it is a genuine re-bake. It is a required `gate_full` marker in the release record.
   - A dev, fast-set or GPU-divergent regeneration therefore cannot ship in a COMPLETE release (child l.122 composes on mechanism).
3. **Release profile.**
   - `check_release_profile.py` compares profile runtime FRI against the `PROD_*` constants (`:141-148`). It runs in the prover gate (`prover-gate.sh:215`).
   - The node re-derives the common and `D_release` at startup (B.3).
4. **Rotation** (child l.124). A circuit change moves the VK digest, because the digest covers the cap and all of common data. Gate-semantic edits made only in native `eval_unfiltered` do not move it (sub-leaf above; covered by the existing content-pin issue).

Residuals (not filed):
- (a) Known: the checked-in VKs, `verifier-profile.json` and fixtures predate 23/59/62. Recorded once as known.
- (b) Fragility: run by hand with `SPECIE_FOLD_CACHE_DIR` set (which `ci/README.md:52` suggests for test builds), `fold_vk_pin` takes a durable-cache HIT. That HIT is anchored to the *pin* itself, so the freshness test becomes circular and passes on stale source. The fold cache, unlike the sample cache, carries no build/source id. The gate avoids this by unsetting the variable. Proposed as a failure mode below.
- (c) `rebake.sh` unsets `SPECIE_FOLD_SAMPLE_CACHE` but not `SPECIE_FOLD_CACHE_DIR` for `gen_aggregate_kats`. A stale cache would produce KATs under the old VK, but `rebake_land.sh` refuses a set whose `aggregate_kats/vk.bin` ≠ `fold_vk.bin` (fail-closed).

Tests to confirm: run `fold_vk_pin` with `SPECIE_FOLD_CACHE_DIR` pointing at a cache baked before a one-gate circuit edit, and expect a false PASS. Then run it with the variable unset, and expect FAIL.

### D. Release-record binding

Claim: `RELEASE-RECORD.json` binds (i) source, (ii) fold VK digests, (iii) toolchain, (iv) FRI parameters, (v) features actually built; and (vi) `COMPLETE` iff every required lane ran and passed. `validate` lets a consumer check this.

- (i) `source.head` plus `release_trees_hash`. `validate` requires head == HEAD, so content is commit-bound.
  - `release_trees_hash` omits `docs/` and `rust-toolchain.toml`, although `docs/spec/verifier-profile/release-common.bin` is `include_bytes!`d into the release screen and `verifier-profile.json` feeds `release_profile_pin.gen.h`. They are bound transitively: the generated header is under `node/` and the CMake drift check fails on mismatch. The omission matters only where trees-hash equality substitutes for head equality (`attach`, receipt capture, formal evidence). Not filed. It matches the existing failure mode at l.375.
  - `--allow-dirty` is filed (`release-record-allow-dirty-yields-complete-verdict`).
- (ii) `vk_info()` reads the tree. `bytes_match_digest` feeds the verdict, and `validate` compares the digests with the tree. Holds.
- (iii)/(v) `rustc --version` from the recording environment; features parsed from `Cargo.toml`; `"SPECIE_FOLD_PROD": "1"` hard-coded (`release_record.py:128-140`). None of these is measured from the artifact. Already filed (`linked-fold-verifier-not-bound-to-designated-profile`, `fold-cdylib-shared-target-dir-admits-test-seams-build`).
- (iv) `fri` is copied from `fold_vk.json` and ignored by the verdict, but `gate_full`'s required marker (`fold_vk_pin: PASS 2/2 production circuits and metadata`) enforces production metadata (C.2). Holds through the marker.
- (vi) **Gap, filed.**
  - `finish_record` computes `COMPLETE` when no *listed* lane is FAIL/MISSING. It never checks that every `STEPS`/`RUNNERS` entry is present, and it honours the stored `required` flag (`release_record.py:539-552`). `attach*` recompute it from the JSON on disk.
  - `validate` (`:598-683`) neither recomputes nor checks the verdict or the lane set. It never looks at mutation matrices, whose evidence is not in `release-evidence/<tag>/`.
  - The repository's own selftest asserts `finish_record(...) == 0` and `validate(...) == 0` for a record with `"steps": {}, "mutation_matrices": {}` (`:877-889`).
- Mutation evidence reuse by `evidence_hash` across commits (`mutants_lib.py:41-62`) omits `docs/spec/verifier-profile/release-common.bin`. The fold runners appear to run in dev mode (DEV common is built from source), so this is not filed.

Confirming test: delete `steps.gate_full` from an assembled record, run `attach`, then `validate`. Today both report COMPLETE / "bindings hold".

## Issues filed
- `/workspace/audits/aggregate-soundness/issues/plausible/release-screen-abi-runs-under-process-fri-mode-defaulting-to-dev.md` (Info; B)
- `/workspace/audits/aggregate-soundness/issues/plausible/release-record-verdict-counts-absent-lanes-as-passed.md` (Info; D)

## Unanchored findings
- None.

## Out-of-batch findings
- `fold_vk_pin` freshness test becomes circular when `SPECIE_FOLD_CACHE_DIR` is set (C residual b). This bears on l.129/l.130 (enforced freshness checks; generator-independent pin checks), which are not in this batch. Not filed. Recommended for the dispatch of l.129.
- The single-burn `release_preproc_commitment()` (`D_RELEASE`, `pipeline.rs:433-446`) is used by `screen::accept_release_stateless` and `vk::verify_and_apply_wrap_release`, but no startup pin covers it (only `D_BATCH_RELEASE` is pinned). I found no C-ABI export of the single-release screen, so it is not on a production untrusted path today. Noted for l.115 (release-envelope pinning).
- `specie-proverd` accepts `fri_mode = 1` with `network_id = 1` from argv without refusal (`bin/specie-proverd.rs`, `server.rs:343-347`). The node catches the result through `CheckVerifyVk`/`PreflightVkDigest`, so it is fail-closed for node use. This is failure mode l.325; worth a tick-check by its own dispatch.

## Missing from targets
- (A) GHSA/RustSec advisory exports for `Plonky3/Plonky3`, `0xPolygonZero/plonky2`, `telosnetwork/plonky3`, Telos `plonky2_goldibear`; pristine bases `plonky3-telos-cf7bd91` and `plonky2_goldibear-3244adf7`; upstream history after those bases. Needed to close Upstream advisory coverage (l.50), which has now been deferred in every advisory-bearing run. Public upstream repos; could go under `targets/specie/deps/` or `targets/upstream/`.
- The `nightly-2026-10-08` cargo toolchain and a Python environment able to run `ci/release_record.py selftest` against a git checkout. Needed to run the three confirming tests named above (release screen without setter; `fold_vk_pin` with a stale cache; record with a deleted required lane). An environment requirement, not a target dependency.

## Items to add to enumeration lists
- **To `security-properties.md`** (under l.117): `Exported verifier entry-point fail-closed defaults — every exported verifier entry point refuses, rather than defaults, when the process FRI mode is unset or non-production for a value-bearing network.`
- **To `security-properties.md`** (under l.127): `Verdict completeness over the required lane set — the release verdict and its consumer-side validation require every lane the code designates as required to be present and passing, and re-derive the verdict rather than trusting the stored field.`
- **To `failure-modes.md`** (under "Checks that cannot detect the weakening they guard against"): `Pin-freshness test that loads the circuit through a durable cache anchored to the same pin it checks (cache keyed by the pin, not by source), so with a cache directory set it passes on stale source.`
- **To `failure-modes.md`** (under "Release record does not bind the shipped artifact"): `Verdict computed only over lanes listed in the stored record and validation that never recomputes it, so a record with required lanes removed or marked not-required reports and validates as COMPLETE.`
- **To `failure-modes.md`** (under "Runtime FRI mode or configuration selectable outside the designated profile"): `Verifier implementation (daemon binary or CPU-profile variant) chosen by environment variable or CPU detection and identified only by the key it self-reports.`
- **To `code-locations.md`** (prover / fold): `prover/fold/specie-fold/tests/fold_vk_pin.rs` (the only generator-independent production-pin freshness check; production mode set explicitly; metadata equality); `prover/fold/specie-fold/src/bin/gen_fold_vk.rs` (writes pins unconditionally with a status field; FRI mode from env).
- **To `code-locations.md`** (ci): `ci/release_scope.py` (`RELEASE_TREES`, excludes `docs/` and `rust-toolchain.toml`); `ci/mutants_lib.py:41-62` (`EVIDENCE_PATHS`/`evidence_hash` used to accept mutation runs from other commits).
- **To `spec-statements.md`**: `RELEASING.md` "Verifying a release" steps 1-2 (the consumer procedure: read `verdict`, run `validate`) as an informative statement of what the record promises.

## Ambiguities / uncertainties
- B: I read "cannot vary with environment" as covering library-level defaults, not only the configured processes. Under the narrower reading (only `specied`/`specie-proverd` as configured), B holds outright and the filed issue is a fragility hint.
- D: the record is unsigned, so anyone who can edit it can also fabricate logs that match their recorded digests. The filed gap is that the tool's own verdict and validator do not enforce lane completeness. A validator would reasonably lower severity because of that baseline.
- C: I took "regeneration inputs outside the designated source" to be checked at release (gate full tier), not at every commit. Between releases, a provisional or dev pin can be committed and built into a node without any build-time check of the `status`/`fri` fields.
