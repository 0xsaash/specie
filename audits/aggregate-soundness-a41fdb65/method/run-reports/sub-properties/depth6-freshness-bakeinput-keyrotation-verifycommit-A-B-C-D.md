# Sub-property Audit Run: depth 6, pinned-artifact freshness, bake-input integrity, circuit-change key rotation, verify-to-commit re-check

**Batch**: `security-properties.md` l.122-124 (Verifier designation and build integrity / Verifying-key and parameter pinning / Pinned-artifact provenance / {freshness, bake-input integrity, key rotation}) and l.154 (Verifier input handling and node acceptance / Check-use identity across copies / Concurrent-access consistency / Verify-to-commit re-check).

Items audited:
- A (Pinned-artifact freshness): For shipped artifacts the argument closes on the release-gated re-bake (`fold_vk_pin` full tier, `check_vk_fresh.sh` prelaunch). Every derived artifact is mutually consistent (one coherent old set). The known 23/59/62 staleness is recorded once and not filed. Gap filed (Info): a verify-only node has no runtime pin-vs-library check, and today's startup refusal comes only from the stale release-common pin: `stale-fold-vk-pin-accepted-at-startup-refusal-only-via-release-pin`.
- B (Bake-input integrity): The argument closes at the consumer. Every verifier that uses a baked key (daemon verify socket) is checked byte-for-byte against the pin (`CheckVerifyVk` on every connect, `PreflightVkDigest`). The node's own verifiers never use baked data. Class VDs and preprocessed commitments enter the fold as constants under the digest. The library-side anchor is conditional on `SPECIE_FOLD_CACHE_DIR` and a pin; that gap is already filed (`daemon-production-fold-bake-skips-pin-anchor-without-cache-dir-or-pin`), and I did not re-file it.
- C (Circuit-change key rotation): Closes for circuit, gate-list, recursion-config and in-circuit constant changes. The VK digest covers verifier-only data plus the full serialized `CommonCircuitData`, and the cyclic fold verifies itself and every wrapper and release proof in-circuit, so a symmetric gate or constant change moves its constants cap on re-bake. Residual: gate encodings omit compile-time parameters (subextension `DS`, Poseidon2/MDS tables), so the *old* pinned bytes decode with the new native semantics until re-bake. That is caught at release by `fold_vk_pin`. Native-only edits are covered by the existing `vendored-proof-system-forks-have-no-content-pin`. No new issue.
- D (Verify-to-commit re-check): Closes for aggregates: every verification input is a pure function of an immutable `CBlockIndex`, commit re-checks byte identity under `cs_main`, and adoption re-reads the live tip. For release batches it does not close: an rc==0 verdict computed at the snapshot height is committed at a moved tip without comparing the signing domain. That is already filed (`release-admission-commits-snapshot-height-verdict-on-stale-tip`), re-confirmed here and not re-filed.
Items deferred:
Items skipped:

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Runtime staleness detection: a node consuming a pinned key fails closed when the pin no longer matches the linked library's recursion profile` — gap, filed (Info).
- Inside A: `Cross-artifact consistency: the fold VK bins, gen header, KAT vk.bin, verifier profile key list, spec-artifacts and rebake stamp name the same digests` — holds (checked by hashing, below).
- Inside B: `Consumer-side anchoring of baked keys` — holds (`CheckVerifyVk` and `PreflightVkDigest`).
- Inside B: `Library-side bake anchoring independent of environment` — gap, already filed (not re-filed).
- Inside C: `Gate encoding completeness: the serialized gate fixes its constraint semantics` — does not hold by itself, because `DS` and constant tables are type or compile-time parameters. Rotation rests on re-bake plus release-gated re-derivation. Not filed; recorded under the content-pin issue.
- Inside D: `Aggregate verify-to-commit` — holds.
- Inside D: `Release-batch verify-to-commit (all height-derived proof inputs re-checked)` — gap, already filed.
- Inside D: `Producer top-verify flag without byte re-read` — holds by writer analysis.

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; TARGET.md; research.md; missing.md.
- security-properties: the property paragraph; l.95-166.
- failure-modes l.300-370 (pinning, configuration, freshness and assurance) and l.430-468 (coverage, concurrency, restart).
- code-locations: fold_core, fold_cache, sample_cache, release_admission, release_mempool, node_context and ci/cmake entries (l.35-90, 496-566, 685-706, 960-1000, 2040-2190).
- spec-statements l.320-360, 460-510, 640-680, 819-903, 1437-1443 (fold VK pins, rung-1 parameter table, relayer Phase C, FPSM I7, P2 rebake rule).
- Prior research (not relied on): runs `depth2-advisory-cfgfix-provenance-releaserecord`, `depth4-checkuse-anchoring-chainview-concurrency-storedrecord`, `depth2-advisory-freshguards-genindep-negevidence`. Issues `daemon-production-fold-bake-skips-pin-anchor…`, `release-admission-commits-snapshot-height…`, `producer-stores-and-folds-on-unverified-aggregates`, `release-screen-startup-pin-hashes-a-different-common…`, `vendored-proof-system-forks-have-no-content-pin`, `linked-fold-verifier-not-bound-to-designated-profile`.
- Code read directly:
  - `prover/fold/specie-fold/src/{fold_cache.rs 1-140, 440-505; sample_cache.rs 60-200; vk.rs 280-330; abi.rs 95-195; fold_core.rs 241-320; canonicity.rs 640-760; gate_serializer.rs; config.rs 60-280; pipeline.rs 1110-1151, 1575-1620}`;
  - plonky2 `util/serialization/{mod.rs (common/config/fri/verifier-only writers), gate_serialization.rs}`, `gates/arithmetic_subext.rs`, `plonk/circuit_data.rs:120-160`;
  - `node/src/consensus/fold/{fold_vk.hpp, fold_vk.gen.h, aggregate_verifier_fold.cpp, release_verifier.hpp, release_verifier_fold.cpp:60-83}`;
  - `node/src/node/init.cpp:347-372, 405-500`;
  - `node/src/node/node_context.cpp:770-800, 2700-2750, 3975-4000, 4080-4120, 4240-4275, 4355-4700, 4860-4940, 5195-5300`;
  - `node/src/mempool/{release_admission.cpp 260-976, release_mempool.cpp 140-215}`;
  - `node/src/chainstate/bridge_state.cpp:650-730`.
- Artifacts decoded or hashed: both `fold_vk.bin`, both `aggregate_kats/vk.bin`, `release-common.bin`, `verifier-profile.json`, `rebake_provenance.json`, `spec-artifacts.json`, `fold_vk.gen.h`, `release_profile_pin.gen.h`, `network_pins.rs`.

## Argument summary

### A. Pinned-artifact freshness

**Claim (strongest reading).** At every point where a pinned VK, the verifier profile or a derived fixture is relied on (node startup, every verification, every shipped release), it equals what the current designated circuit source and recursion profile produce. If it does not, the consumer fails closed instead of verifying under the stale artifact. Adversary: a prover who can produce proofs for whatever relation the pin describes, including a superseded one. Ambiguity: "correspond to the current source" could mean "at release" (the weaker reading, satisfied) or "wherever the node runs" (the strong reading, gap below).

1. **What the node verifies under.**
   - `FoldVerifier::Verify` → `FoldVkFor(rules_version, ring_depth)` → embedded `FOLD_VK` bytes (`aggregate_verifier_fold.cpp:25-46`).
   - `verify_aggregate_impl` decodes `VerifierCircuitData` from those bytes and uses `vk.common` (config, FRI params, gates, PI count) for decoding and verification (`abi.rs:113-131`).
   - So the enforced profile is the pin's, not the library's.
2. **Consistency among artifacts (holds).** I hashed and decoded:
   - `fold_vk.gen.h` bytes: mainnet sha256 `e1582045…`, regtest `060db026…`. These equal `conformance/*/fold_vk.bin`, `*/aggregate_kats/vk.bin`, the `verifier-profile.json` key list, `spec-artifacts.json` and the `rebake_provenance.json` stamp.
   - `release_profile_pin.gen.h` equals sha256(`release-common.bin`) = `2606d318…`.
   - `baked_genesis_network_bindings` in the profile equal `network_pins.rs` and the KAT genesis ids.
   - So there is no partial staleness among derived artifacts: they form one coherent pre-raise set.
3. **Staleness versus source (known).**
   - Every pinned key carries 21 challenges, 54 outer queries and PoW 22. `release-common.bin` carries the same.
   - The source has 23/59 (`circuit_data.rs:125,132`) and inner 62 (`config.rs:170`).
   - The rung-1 spec table (spec-statements l.903) and `soundness-calc.py:129` call 23/62/59 "deployed".
   - `verifier-profile.json` `runtime.inner_fri` says 57.
   - This is the operator's known pending rebake. Recorded once, not filed.
4. **Which checks catch staleness.**
   - Release: `fold_vk_pin.rs` re-bakes with the cache disabled and requires byte and metadata equality. It is a required `gate_full` marker. `check_vk_fresh.sh` runs at prelaunch. These fail closed for shipped artifacts (prior run; I re-read the gate wiring through code-locations l.2119-2188 and did not re-run it).
   - Prover nodes: `PreflightVkDigest` at startup and `CheckVerifyVk` on every verify connect compare the daemon's baked key with the pin (`init.cpp:476-485`, `prover_client.cpp:805-830`). A stale pin therefore fails closed: the daemon bakes the 23/59 circuit and the digest differs. The daemon's own anchor panics on a fresh bake when the cache directory is set (`fold_cache.rs:494-500`).
   - Verify-only nodes: `CheckFoldVkDigest` is self-referential (bytes vs digest from the same files), and the CMake drift check ties the header to the conformance files only.
   - The node refuses to start on value-bearing networks today, but only because `CheckReleaseProfilePin` hashes a circuit-built batch-burn common (23/59) against the stale release pin (`init.cpp:433-438`, `pipeline.rs:1115-1128`). This is incidental to the fold VK.
   - Sibling contrast: `sample_cache::decode` rejects samples whose config differs from `standard_recursion_config_kb()`. The aggregate verifier has no such check.
   - **Gap → filed (Info)**: `stale-fold-vk-pin-accepted-at-startup-refusal-only-via-release-pin`.
5. **Failure-mode cross-check.**
   - l.332 (stale pins): known.
   - l.355 (freshness checks run only in CI, not at startup): matches the gap for the fold VK.
   - l.359-360 (change routing: `prover/validity/` → prover-fast): this is the path by which a fold-only staleness arises between releases. It is caught at release.
   - l.362 (lockstep regeneration): `fold_vk_pin` re-bakes from source, so it is not lockstep, but it uses the same generator code. That was argued in the prior run.

Confirming tests: (i) start `specied` on testnet at this tree and expect the release-pin InitError. (ii) Refresh only the release profile and expect the node to start and accept the 21-challenge KAT aggregate.

### B. Bake-input integrity

**Claim.** The constants baked into the fold circuit (class-sample VDs and preprocessed commitments, work and ring VDs, burn common, dummy and bridge aggregate, the cached `CircuitData`) come from the designated source and are anchored to the pinned key, so no cache file or environment variable changes the relation any verifier checks. Adversary: the prover, plus anyone who influences the daemon's environment or cache directory (the latter is local and out of threat, but in scope as "regression guard").

1. **What the relation is.**
   - A verifier's relation is (verifier-only data, `CommonCircuitData`, native gate semantics).
   - `fold_vk_digest = sha256(verifier_data().to_bytes(SpecieGateSerializer))` (`vk.rs:312-323`) covers the cap and circuit digest plus the full common data: config, FRI params, selectors, constraint/constant/PI counts, `k_is`, partial products, lookups and gates with their serialized parameters (`serialization/mod.rs:1743-1911`).
2. **Class samples enter as constants.**
   - `FoldCore::new` loads `sample_cache::load_class` (`fold_core.rs:256-262`).
   - Class VDs go through `lab_selected_block_key` → `builder.constant_verifier_data` and are muxed by one-hot `select` (`canonicity.rs:650-672`). The bridge aggregate VD also uses `constant_verifier_data` (`canonicity.rs:821`).
   - Constants land in the constants polynomials → `constants_sigmas_cap` → digest. A drifted sample therefore changes the baked VK.
3. **Prover-only bake products** (generators, dummy-proof generators, `tgts`, wrap-circuit `OnceLock`s, class sample proofs) do not enter the verifier relation. They can only make proving fail (`fold_cache.rs:1-8`; spec `#fpi` l.899).
4. **Anchoring at every consumer.**
   - (a) Node verifiers (aggregate, history receipt) use `FoldVkFor` pinned bytes, never baked data.
   - (b) The daemon verify socket uses its baked key. `ProverClient::CheckVerifyVk` hashes the `OP_VK` bytes (the same `Arc` it verifies with) against `FoldVkFor` on every connect and reconnect, and refuses on an empty pin (`prover_client.cpp:404, 618, 805-818`). `PreflightVkDigest` runs at startup.
   - (c) The release screen uses `include_bytes!` frozen common in production (`pipeline.rs:1130-1145`), with no cache or environment dependency except FRI mode, which the node fixes before use.
5. **Environment inputs enumerated.** I searched for every `env::var` in the fold/validity crates (non-test).
   - `SPECIE_FOLD_CACHE_DIR` and `SPECIE_FOLD_SAMPLE_CACHE` gate caches. Sample decode checks build id, config and self-verify. The fold cache is keyed by the pin and anchored in production, but only when the directory is set and a pin exists: already filed.
   - `SPECIE_FOLD_WRAP_CACHE` only toggles in-memory reuse of the same build.
   - `SPECIE_GPU_MERKLE` (gpu feature) could alter commitments, but that is caught by (b) or the bake anchor.
   - `SPECIE_FOLD_PROD` is used only when no explicit mode was set. The node always sets it explicitly via `SelectAndAssertReleaseFriMode`.
   - Debug and profiling variables are print-only.
   - **Closes at the consumer.** The library-side guard is conditional (filed issue, not re-filed).
6. **Failure-mode cross-check.**
   - l.313 (cache anchored only when an env var is set): matches the filed issue.
   - l.60 (canonical preprocessed commitment baked from a sample of different shape): `fresh()` asserts that the sample's exposed commitment equals its inner proof's, and the fold VK digest anchors the result.
   - l.175 (dummy proof and VD are free witnesses): this is a circuit-binding question, not a bake-input one. Out of B, argued elsewhere.

Confirming test: bake `FoldProver::new_with_ring_depth(0, 7)` with `SPECIE_FOLD_CACHE_DIR` unset after a one-gate drift, and connect `ProverClient`. Expect `CheckVerifyVk` refusal (consumer anchor) and no bake panic (conditional library anchor).

### C. Circuit-change key rotation

**Claim.** Any change to a circuit, gate set, constant table or recursion parameter changes the pinned VK digest, so no previously pinned key verifies proofs under changed semantics.

1. **Config and recursion parameters.** These are all serialized in common data: `CircuitConfig` (wires, routed wires, constants, security bits, `num_challenges`, max quotient degree, base-arith, zk, `FriConfig` including reduction strategy) and `FriParams` (arity bits, `degree_bits`, hiding) (`mod.rs:1743-1801`). Any change moves the digest. The inner FRI triple (62/16/4) is verified inside the wrap circuits, so it changes wrapper VDs → fold constants → digest.
2. **Circuit and constant-table changes used in-circuit.** The fold verifies its predecessor cyclically and verifies wrapper, work, ring, bridge and release proofs in-circuit (`canonicity.rs:703`, `verify_proof`). Every gate type those proofs use is evaluated in-circuit (`eval_unfiltered_circuit`), so a symmetric change to a gate's constraints or constant table changes the fold's constants and wiring → digest. This includes the subextension gates with `DS = D_INNER`, which occur in `release-common.bin` (tags 21/22 decoded) and in the class wrappers.
3. **Where rotation is not automatic.**
   - Gate serialization writes only the tag and a few parameters. For example, `ArithmeticSubextGate::serialize` writes `num_ops` and omits `DS` (`arithmetic_subext.rs:97-111`), and the Poseidon2 round constants and MDS are source constants. So the *old* pinned bytes, in a node built from changed source, decode to changed native semantics with an unchanged digest.
   - Rotation then rests on re-bake plus the release-gated `fold_vk_pin` re-derivation, which fails for any symmetric change.
   - Native-only edits (verifier code or `eval_unfiltered` without the circuit twin) move nothing. They are covered by the existing `vendored-proof-system-forks-have-no-content-pin` (point 3).
   - For `release-common.bin`, a `D_INNER` change is visible only through `num_ops = 64/(4·DS)` and `64/(3·DS)`. I checked that both are 2 at `DS = 8`, which matches the file, and that every nearby `DS` changes at least one count. So the release common pin catches it incidentally, and the fold VK catches it structurally.
4. **The current tree.** The fold VK contains no subextension gates (decoded tags 0,1,2,3,4,8,9,12,13,14,15,17,18,19 present; no 21/22). A stale fold VK under the new source therefore keeps its old semantics apart from native gate code. This matters to A, not C.
5. **Spec.** `#p2-vk-rebake-rule` (l.1439) and the rung-1 table (l.903: "changing any of them changes the VK and requires a rebake plus a pin update") agree with this argument when "VK" means the re-baked key.

**Closes** at release. The residual is covered by existing issues. Proposed failure mode below.

Confirming test: change one Poseidon2 KoalaBear round constant in both the native and circuit eval, keep the old pin, and run (i) `fold_vk_pin` (expect FAIL) and (ii) `specie_verify_aggregate` on the old KAT under the new build (expect rc 4). This shows that the old pin no longer verifies honest old proofs, so semantics moved under an unchanged digest.

### D. Verify-to-commit re-check

**Claim (strongest reading).** For each asynchronous verification, at commit, cache or count time under the commit lock, the code re-checks that every verification input is unchanged (the tip, where the tip is an input). Otherwise it discards the result without caching a verdict. Ambiguity: the relayer spec (`#relayer-phase-c-stale-tip-recheck`, l.833) itself prescribes "if rc==0 and the tip moved, re-check cheap state at the live tip" rather than discarding. D is stronger than the spec. I judged the code against "every input it was computed against".

**Aggregates.**
1. **Inputs are immutable per block.** `DeriveAggVerifyInputs(A)` = header bytes, `rulesVersion`, `nHeight`, `nChainWork − genesis.nChainWork`, pinned genesis root, `GetAncestor(0)` hash (`node_context.cpp:4360-4378`). All are fixed when the `CBlockIndex` is created. `rulesVersion` is header data (`chain.h:90-108`). No code path erases a block-index entry (searched). The verifier pointer is set only in `init.cpp` before threads start (`SetAggregateVerifier` 3979-3985).
2. **Peer path (`VerifyStoreAggImpl`, 4507-4610).**
   - Lock 1 derives the inputs. Verification runs off-lock.
   - Lock 2 commits only if (`!Has` → `Write`) or (`held == agg`). The re-adopt path requires `now_held == held_agg` or that the flag still holds.
   - It flags `adopted_idx` (the same index as A) and calls `NoteAggregateAdopted`, which re-reads `ActiveTip()` and `BlockingBranchRef()` under the same lock (4088-4114).
   - rc≠0 writes nothing and flags nothing. The `AGG_ALREADY_HELD` returns flag nothing.
   - **Closes.** The tip is not a verification input. The tip-dependent decision is made at commit time on the live tip.
3. **Producer top-verify (4884-4925).**
   - It reads bytes under lock 1, verifies off-lock, and flags under lock 2 without re-reading.
   - Writers for the same id are `CommitAggregate` (the same thread, so not concurrent) and the peer path (needs `!Has` plus its own verify). The erase path (gate) erases only bytes that fail verification and is followed by `Has == false`, while the gate's fast path requires `Has`.
   - **Closes.** Committing producer output *before* verification is by design (`#fpsm` I7, l.653) and is already filed for the separate "verified-only" rule.
4. **Gate (`AggproofVerdict`).** Read, verify and flag happen under one `cs_main` hold. `LatestAggregateTip` and receipts re-verify per use and cache nothing.

**Release batches.**
5. **Phase B inputs** (`RunPhaseB`, release_admission.cpp:418-437): `network_id` (constant), `snap_tip_height + 1`, the immutable job batch (records, proof, vk, params), `reg_words.{vk_commit, burn_contract}`, `live_anchor`.
6. **Phase C (783-927) under `with_tip_lock` (`cs_main`).**
   - rc>0 with a stale tip: no cache and no penalty.
   - rc==0: no `stale_tip` check. It re-checks ramp, registration, `cur_rw == job.reg_words`, the anchor (re-verifying once at `next_h`), nullifiers, `CheckRelease(next_h)` and balance.
   - Height enters the proof verdict through `check_release_amount(height)` (re-checked natively) and `network.domain_limbs(height)` (the signing domain, **not** re-checked).
   - **Gap**, safe only while every `fork_schedule()` has one entry. Already filed: `release-admission-commits-snapshot-height-verdict-on-stale-tip`. Re-confirmed, not re-filed. `RevalidateAgainstTip` (release_mempool.cpp:146-212) has the same shape for pooled entries.
7. **Downstream.**
   - Connect-time `BridgeState::ApplyBlock` re-verifies every batch at the block's height (`bridge_state.cpp:683-701`). No verified-batch cache exists: I searched for verified-set structures, and `mempool.cpp m_verified` is the tx-signature cache under `cs_main`, not release batches.
   - So an incorrectly pooled batch cannot become an accepted block, and the fold verifies batches in-circuit at the authenticated height.
   - Single worker: `WorkerLoop` drains RPC then P2P. `SubmitFromReorg` re-enters the same queue and re-runs Phase B. The verifier pointer is init-only.
8. **Failure-mode cross-check.**
   - l.456: matches the filed release gap.
   - l.457 (several commit paths): excluded, since there is one worker and aggregates have two `cs_main` writers.
   - l.440 (in-flight fold committed across a reorg): by design, keyed by hash, never counted without a later verify.
   - l.459 (verifier swap not atomic with cache invalidation): init-only, so fragility only (prior note).
   - l.461 (pooled objects retained without proof re-run): covered by the filed issue.

Confirming tests:
- The mock-`ReleaseVerifier` stale-tip test with a two-entry test schedule (from the filed issue).
- A `VerifyStoreAggImpl` hook between verify and lock 2 that (i) reorgs A away (expect a flag and no `m_agg_active` move) and (ii) `CommitAggregate`s other bytes for A (expect `adopt == false`).

## Issues filed

- `/workspace/audits/aggregate-soundness/issues/plausible/stale-fold-vk-pin-accepted-at-startup-refusal-only-via-release-pin.md` (Info; A). PoC/evidence: `/workspace/audits/aggregate-soundness/poc/stale-fold-vk-pin-accepted-at-startup-refusal-only-via-release-pin/`.

## Unanchored findings

None.

## Out-of-scope / out-of-batch observations (not filed)

- `LatestAggregateTip` (node_context.cpp:5197-5222) selects candidates on the active chain under lock 1 and verifies off-lock. It returns a candidate without re-checking that it is still active, so after a concurrent reorg it can name a verified aggregate for a now-stale block as the "latest". The aggregate is still true for its block, so this is a serving-currency issue (Light-serving verification, l.142), not D.
- Admission verifies a batch with `EncodeAbiReleases(records)` (unplaced) and connect with `EncodePlacedAbiReleases(slice)`. Connect re-verifies, so admission can only be over-permissive for pooling. I noted it and did not trace it further.
- `FoldCore::new` on a durable-cache HIT pairs the pinned `cyc` with *current-source* class commons, samples and burn common. Under the current staleness, proving fails (liveness only).

## Items to add to enumeration lists

- **To `security-properties.md`** (under Pinned-artifact freshness): `Runtime pin-profile agreement — every node that consumes a pinned fold VK checks at startup that the key's common data (config, FRI parameters, degree, PI count, gate set) matches the linked library's designated recursion profile, and refuses to start otherwise.`
- **To `failure-modes.md`**:
  - Under l.332: `Stale pinned key fails closed only incidentally (through an unrelated pin baked at the same time), while the check that names it (digest self-check, header drift) compares the pin only with itself.`
  - Under the key-selection block: `Gate encoding omits compile-time type parameters or constant tables (subextension degree DS, Poseidon2 round constants/MDS), so the pinned key bytes keep their digest while their decoded native semantics change with the source.`
  - From the prior run (still unlisted): `Regeneration-based freshness check run with a durable cache that is keyed and anchored only by the pin itself, so a cache hit makes the check circular.`
- **To `code-locations.md`**:
  - `prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/arithmetic_subext.rs` `serialize`/`deserialize` (writes `num_ops` only, not `DS`), and the same in `multiplication_subext.rs`.
  - `prover/fold/vendor/plonky2_goldibear/plonky2/src/util/serialization/mod.rs` `write_common_circuit_data`/`write_circuit_config`/`write_fri_params` (what the VK digest covers).
  - `node/src/consensus/fold/fold_vk.hpp` `CheckFoldVkDigest` (self-referential).
  - `prover/fold/specie-fold/src/sample_cache.rs` `decode` config equality (the sibling that checks).
- **To `spec-statements.md`**: none new. l.903 and l.1439 already cover the rotation rule, and l.833 the Phase C rule.

## Missing from targets

- The `nightly-2026-10-08` cargo toolchain and a CMake/GCC build, to run the confirming tests: release-profile-only refresh with a stale fold VK, the two-entry fork-schedule release-worker test, the `VerifyStoreAggImpl` interleaving hook, and the Poseidon2-constant rotation check. This is an environment requirement, not a target dependency.

## Ambiguities / uncertainties

- D's wording ("tip … unchanged, and otherwise discarded") is stronger than the normative relayer spec, which allows rc==0 commits at a moved tip after cheap re-checks. I judged against "every input the verdict depended on". Under the literal reading the release worker deviates whenever the tip moves, and that is already captured by the filed issue.
- A's strong reading (freshness wherever the node runs) versus its weak reading (freshness for shipped artifacts): the weak reading closes. The filed Info issue concerns the strong reading.
- I decoded the gate tags in the pinned fold VK by hand. The absence of tags 21/22 is reliable, but the per-gate parameter boundaries in my reading are approximate.
