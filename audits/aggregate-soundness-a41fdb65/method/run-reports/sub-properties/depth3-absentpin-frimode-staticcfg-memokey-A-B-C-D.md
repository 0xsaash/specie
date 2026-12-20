# Sub-property Audit Run: depth-3 A-D (absent-pin behaviour, runtime FRI mode fixation, static configuration designation, memoized verifier-state keying)

**Batch**: `security-properties.md` "Verifier designation and build integrity → Verifying-key and parameter pinning": l.116 (child of Key-pin enforcement at verification), l.118, l.119, l.120 (children of Verifier configuration fixation).

Items audited:
- A (Absent-pin behaviour): the argument closes on outcome for every in-tree verifier of untrusted proofs. A missing or unrecognised key, genesis, network or release-profile pin never yields acceptance. One gap filed at Info: the daemon's production fold bake skips the pinned-VK anchor when the ring depth has no pin, or when `SPECIE_FOLD_CACHE_DIR` is unset. Only the node's `CheckVerifyVk` closes this. Issue: `daemon-production-fold-bake-skips-pin-anchor-without-cache-dir-or-pin`.
- B (Runtime FRI mode fixation): the argument closes for `specied`, `specie-proverd` and the relayer. Each fixes the mode explicitly before any fold-library use and refuses a conflicting mode. The aggregate, receipt and light-serve paths do not read the mode at all. The library-level gap (an unset mode defaults to dev in the exported release screen) is already filed as `release-screen-abi-runs-under-process-fri-mode-defaulting-to-dev` and is not re-filed.
- C (Static configuration designation): the argument closes. There is one outer degree (`D = 8`), one inner config type (`MyConfig2`, `D_INNER = 8`) on every fold and wrap path, and one `CircuitConfig` constructor (`standard_recursion_config_kb`) in every builder. Verify paths take common data from pinned bytes, so a compiled-in alternative (`MyConfig`/degree 4, `GenericConfig<4>` for `Poseidon2KoalaBearConfig`, `standard_recursion_config`, `specie_profile_reference`, dev triple, `make_config2_with_pow_bits`) cannot be selected on a production path.
- D (Memoized verifier-state keying): the argument closes. Every process-global cache on a verifier path is either mode-split (`PROD_COMMON`/`DEV_COMMON`) or derived through `make_config2()`, which freezes the mode during its first derivation, so later readers cannot observe another mode. None depends on ring depth or network. The shape-unkeyed prover-side caches are checked against baked verifier data in-circuit (class VDs, uniform bridge VD), and in production against the pinned fold VK.

Items deferred:
- (none)

Items skipped:
- (none)

## Sub-leaves identified
- Inside A: `Key-pin absence fails closed`. Covers `FoldVkFor` returning empty (rulesVersion ≠ 1, unpinned depth, zero-length regtest VK), a zero-length mainnet bin, and undecodable bytes. Each gives `VK_UNAVAILABLE` / `HISTORY_VK_UNAVAILABLE`, or a verify socket refused by `CheckVerifyVk`. **Holds.**
- Inside A: `Genesis-pin absence fails closed natively and in-circuit`. Native: `network_of_genesis` returns None → rc 5. In-circuit: one-hot `sel_sum == 1` over only the rows that exist, so mainnet (None) has no satisfiable base step. A zero gid is caught only by `debug_assert!`, but the table lookup then returns None → rc 5. **Holds.**
- Inside A: `Network-pin absence fails closed`. The release ABI `Network::from_id` returns None → -1. On a value-bearing network, connect maps any negative rc to `VerifierUnavailable`. `SigningNetworkId` comes from a closed enum. Mainnet `-chain=main` is refused at init. **Holds.**
- Inside A: `Absent verifier is not a skipped check on value-bearing networks`. `NullReleaseVerifier` (-100) is skipped only when `!require_verify`, and `require_verify` is true on every non-regtest chain. Startup refuses a missing release verifier (`node_context.cpp:477-484`), a non-fold build (`init.cpp` `#else`) and mocks. **Holds (regtest skip is by design; the fold still checks in-circuit).**
- Inside A: `Release-profile pin absence`. `gen_release_profile_pin.py` calls `sys.exit` on any missing or ill-formed field, and the CMake drift check is FATAL. **Holds.**
- Inside A: `Daemon-side pin anchor on unpinned depth or unset cache dir`. **Does not hold in the library; holds at the consumer.** Filed (Info).
- Inside A: `Daemon ignores the ruleset selector (verifies under its baked v1 key rather than reporting the key unavailable)`. **Holds on outcome.** Headers with `rulesVersion ≠ 1` are rejected at header validation (`chainstate/validation.cpp:35`), and the circuit pins rulesVersion = 1. A same-root issue appears to exist in another audit (`native-circuit/issues/plausible/daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs.md`, filename seen only); not filed here, see Ambiguities.
- Inside B: `Mode selection read is non-freezing`. `active_fri_mode()` (used by `canonical_batch_burn_common` and the ABI getter) reads the environment without freezing, whereas `fri_params()` freezes. In a process that never called the setter, the PROD/DEV common selection can therefore flip if a later `set_fri_mode` succeeds. This can happen only before the first `make_config2()` call, for example after a screen call that returned `Malformed` before reaching `batch_release_preproc_commitment()`. **Not reachable in-tree** (every process sets the mode first). Covered in substance by the filed dev-default issue; recorded, not filed.
- Inside D: `Prover-side caches keyed by class only, or by nothing, while depending on inner proof shape` (`class_circuit_slot`, batch-burn `CACHE`, bridge-block `CACHE`). The first bundle wins. A later mis-shaped bundle yields a failed prove or a non-verifying fold, never an acceptance, because of in-circuit VD equality and the production fold-VK pin. **Holds as "checked against".**

## Context loaded
- Docs: AUDIT-GUIDE, SECURITY-ISSUE-TEMPLATE, AVOIDING-FALSE-POSITIVES (first half); TARGET.md; `security-properties.md` (property paragraph, l.110-124); `missing.md`.
- Prior research (consulted, every cited step re-read in code): `depth2-advisory-cfgfix-provenance-releaserecord`, `depth2-advisory-histencoding-archivebranch-keypin` (D, key-pin), `depth1-forks-intarith-vkpin-prodbuild` (C); issues `release-screen-abi-runs-under-process-fri-mode-defaulting-to-dev`, `fold-genesis-table-not-filtered-by-ring-depth`.
- Code:
  - fold crate: `config.rs` (all), `pipeline.rs` (all `OnceLock`s: 433-446, 565-576, 680-860, 1030-1150, 1553-1650), `abi.rs` (95-330, 660-800), `fold_cache.rs` (20-110, 414-503), `sample_cache.rs` (1-200), `fold_core.rs:240-320`, `prove.rs:448-476, 1040-1075`, `server.rs` (122-170, 270-420), `bin/specie-proverd.rs`, `native.rs` (1-140, 300-335), `network_pins.rs`, `canonicity.rs:46-100`, `Cargo.toml` features;
  - validity: `signing_domain.rs`, `digest_w24.rs:35-50`, `poseidon2.rs:155-175`;
  - vendored: plonky2 `plonk/config.rs:170-230` (`koalabear-ext8`), `plonk/circuit_data.rs:120-160`, a sweep for statics, lazy_static and thread_locals in the vendored trees;
  - node: `init.cpp:330-560`, `consensus/fold/{fold_vk.hpp, aggregate_verifier.hpp, aggregate_verifier_fold.cpp, release_verifier.hpp, release_verifier_fold.cpp, history_receipt_verifier.hpp, history_receipt_verifier_fold.cpp, specie_fold.h}`, `prover_client.cpp:395-412, 795-830`, `node_context.cpp:460-484, 2690-2760, 5237-5280`, `chainstate/bridge_state.cpp:615-700`, `chainstate/chainparams.hpp:20-40`;
  - relayer: `main.rs:180-196`;
  - build: `cmake/Rust.cmake` (features), `cmake/gen_fold_vk.py`, `cmake/gen_release_profile_pin.py`, `cmake/GeneratedHeaders.cmake`.
- Spec: `#verifier-profile-fri-params`, `#verifier-profile-no-test-modes`, `#verifier-profile-vk-trust`, `#vp-entry-points`, `#vp-runtime-fri-mode-and-inner-fri`, `#vp-aggregate-key-and-outer-fri`.
- Failure modes: l.304-339 ("Verifier key or parameters selectable by the prover", "Runtime FRI mode or configuration selectable", "Mock or null verifier selectable"), l.251-256 (missing genesis/network pins), l.210, l.454.

## Argument summary

### A. Absent-pin behaviour

**Claim (strongest reading).** For every verifier of untrusted proofs (in-process `FoldVerifier`, daemon `VerifierClient` → `serve_verify`, history-receipt / light-serve, release screen at connect, relay and staging), and for every pin it consults (fold key per (ruleset, depth), genesis id → network, signing network id, release registration words, release profile pin), the following must hold when the pin is absent, empty or unrecognised:
- the verdict is never acceptance, coverage, relay or store;
- the verifier neither substitutes a default value nor skips the check.

1. **Fold key.**
   - `FoldVkFor(rules_version, ring_depth)` (`fold_vk.hpp:52-61`) returns empty unless (1,7), or (1,3) with `FOLD_VK_REGTEST_LEN > 0`.
   - `FoldVerifier::Verify` returns `VK_UNAVAILABLE` on empty (`aggregate_verifier_fold.cpp:34-36`).
   - `VerifyHistoryReceiptForTip` returns `HISTORY_VK_UNAVAILABLE` on empty and remaps ABI rc 2 (`node_context.cpp:5262-5280`).
   - The daemon client's `CheckVerifyVk` returns false on an empty pin and closes the socket (`prover_client.cpp:805-818`), at connect (`:404`) and on reconnect (`:618`).
   - A zero-length mainnet `.bin` with a JSON of sha256("") passes `CheckFoldVkDigest`, but `FoldVkFor` then returns an empty span, so `VK_UNAVAILABLE` (fail closed).
   - Undecodable bytes → rc 2 (`abi.rs:115-120`) → the unavailable class. No path supplies a default key.
   - Rust `verify_aggregate_impl` takes the key from its caller. Every in-tree caller passes pinned bytes (key-instance identity child, ticked).
2. **Genesis / network.**
   - Native: `network_of_genesis(gid)` → None → rc 5, in both `verify_aggregate_impl` (`abi.rs:166`) and the receipt ABI (`:275-278`). The all-zero check is a `debug_assert!` only (failure mode l.255), but a zero gid matches no table row, so the result is still rc 5.
   - In-circuit (`canonicity.rs:56-100`): `filter_map` drops `None` rows; an `assert!` requires a non-empty table; each row has a boolean selector; `connect(sel_sum, one)`. An id matching no row is unsatisfiable, so the circuit does not skip the check (spec #verifier-profile-vk-trust; failure mode l.251).
   - Mainnet: no row, and `-chain=main` is refused at `init.cpp:256-257`.
3. **Signing network id.**
   - `SigningNetworkId(ChainType)` is total over a closed enum.
   - The release ABI returns -1 for a non-designated id (`abi.rs:688-690`).
   - Connect (`bridge_state.cpp:691-697`): any rc < 0 is `VerifierUnavailable`, except -100 when `!require_verify`.
   - `require_verify` is true on every non-regtest chain (`node_context.cpp:477`).
4. **Registration words / anchor.** Absent → `LocalStateMissing` at connect (`bridge_state.cpp:670-674`) and `RELEASE_VERIFIER_UNAVAILABLE` at staging (`node_context.cpp:2711-2715`). Never zero-filled (failure mode l.283).
5. **Absent verifier.**
   - A value-bearing chain installs `FoldVerifier` or the daemon client (`want_verify = value_bearing && !mock`). Mocks are refused off regtest after install (`init.cpp:540-548`). A fold-free build is refused (`#else`). A missing release verifier is refused at startup (`node_context.cpp:480-484`).
   - Null verifiers return the unavailable sentinels, which are never acceptance (verdict-mapping child, ticked).
6. **Release profile pin.** The generator exits on any missing or ill-formed field (`gen_release_profile_pin.py:22-47`), and `GeneratedHeaders.cmake` is FATAL on drift. `CheckReleaseProfilePin` runs whenever `(want_verify || prove) && prove_fri == 0`, which is always the case on value-bearing chains.
7. **Gap (filed).**
   - `fold_cache::load_or_bake_fixed_point` applies `anchor_or_reject` only on the durable-cache path. `cache_key` is None for an unpinned depth, and `SPECIE_FOLD_CACHE_DIR` unset gives `path = None`. Both reach `return bake()` with no anchor (`fold_cache.rs:461-483`).
   - The daemon then serves `OP_VERIFY` under that key. `specied` produces the cache-unset case itself under the `SPECIE_FOLD_SAMPLE_CACHE=0` opt-out.
   - The consumer check (`CheckVerifyVk`) closes it, so the outcome is fail-closed today; the library's own guard is not. This contradicts the earlier depth-2 C step "runtime baking is anchored", which only examined the cache branch.
   - Confirming test: bake with a drifted sample and the cache directory unset; expect no panic (today), against a panic with the directory set.
8. **Daemon ruleset selector.** `serve_verify` ignores `_rules_version` and verifies under its baked key instead of reporting the key unavailable (failure mode l.310, l.314). The outcome is a reject, never an accept: header validation rejects rulesVersion ≠ 1 (`validation.cpp:35`), and the circuit pins rulesVersion = 1. Not filed (see Ambiguities).

**Conclusion:** the argument closes on outcome; one library-level fail-open guard is filed at Info.

### B. Runtime FRI mode fixation

**Claim.** In every process that verifies untrusted proofs, mode 0 is fixed before any common-data construction or verification that depends on it, it never changes afterwards, and no input selects it (spec #verifier-profile-fri-params: "initializes FRI mode 0 before constructing common data or verifying a proof and keeps that mode fixed for its lifetime"; #vp-runtime-fri-mode-and-inner-fri: "prohibit subsequent mode changes").

1. **Mechanism** (`config.rs:173-228`).
   - `set_fri_mode` compare-and-swaps from 0 once. An idempotent repeat returns Ok; a conflict returns Err.
   - `fri_params()` freezes on first read (env fallback).
   - `active_fri_mode()` reads without freezing.
   - Every mode-dependent derivation goes through `make_config2()` → `fri_params()`, except the PROD/DEV selection in `canonical_batch_burn_common()` (`pipeline.rs:1131`).
2. **Which verifiers depend on the mode.**
   - Only the release screen (`canonical_batch_burn_common`, `batch_release_preproc_commitment`) and the producer's self-cert screen.
   - `verify_aggregate_impl` and the receipt ABI read no mode: FRI configuration comes from the pinned VK bytes. `light_serve.cpp` calls no fold ABI (grep).
   - `native.rs` `fri_params()` users are prover-side witness generation.
3. **`specied`.**
   - No fold-library call precedes `SelectAndAssertReleaseFriMode(prove_fri)` (`init.cpp:424-428`). It sets the mode, reads it back, and refuses to start on rc ≠ 0 or a read-back mismatch.
   - It runs whenever a release verifier will be installed (`want_release_verify`), which is always the case on value-bearing chains.
   - `prove_fri ≠ 0` is refused on value-bearing chains (`:365-371`).
   - No other call site of `specie_fold_set_fri_mode` exists in the node (grep). Hence the mode is fixed before first use and immutable thereafter.
   - When `want_release_verify` is false (plain regtest), no mode-dependent verifier is installed.
4. **`specie-proverd`.**
   - `FoldCore::new` calls `set_fri_mode(fri_mode)` first and panics on conflict (`fold_core.rs:242-246`). The panic is caught by the ABI and yields a null handle, after which the daemon exits.
   - Nothing precedes it in `new_with_ring_depth` or `server::run`.
   - The mode comes from argv supplied by the node (`prove_fri`).
   - The daemon does not refuse dev mode for network 1 (failure mode l.325), but the node refuses the result via `CheckVerifyVk`/`PreflightVkDigest`. Already noted by an earlier run.
5. **Relayer.** It refuses `--prove-fri ≠ 0` off regtest and sets the mode first (`relayer/src/main.rs:184-196`). It is a prover, not a verifier.
6. **Input.** No ABI argument or proof byte reaches the mode. The release screen's `network_id` only selects the signing domain.
7. **Gaps.**
   - Unset-mode dev default in the exported screen: already filed, not re-filed.
   - Non-freezing `active_fri_mode()` read: sub-leaf above, unreachable in-tree.
   - Confirming tests: (i) a fresh process calling `specie_accept_batch_release_stateless(1, …)` without the setter (expect dev today); (ii) `SPECIE_FOLD_PROD=1`, a screen call returning `Malformed`, then `specie_fold_set_fri_mode(1)` (expect rc 0, and the screen now on DEV common).

**Conclusion:** the argument closes for in-tree processes.

### C. Static configuration designation

**Claim.** Every verifier and wrap uses the production config types and parameters: outer `D = 8`, `NHO = 8`, `C = Poseidon2KoalaBearConfig`, inner `Challenge2` degree 8, `standard_recursion_config_kb` (23 challenges, rate 4, cap 4, 22 PoW, 59 queries, arity (2,5)), and the production inner triple. No compiled-in alternative is selectable on a production path.

1. **Type level** (`config.rs:57-63, 69-73, 155-162`).
   - The outer `D`/`NHO` and inner `D_INNER` are single constants.
   - `MyConfig` (degree-4 `Challenge`) is instantiated only in `testkit.rs:304`.
   - `make_config2_with_pow_bits` is used only in testkit.
   - plonky2 implements `GenericConfig` for `Poseidon2KoalaBearConfig` at both 4 and 8 (`plonk/config.rs:207-226`, the 8 impl behind the `koalabear-ext8` feature that the fold crate enables). No fold type uses 4 (grep for `KoalaBear, 4`, `C, 4`: none).
2. **Recursion config.**
   - Every builder in the fold crate uses `CircuitConfig::standard_recursion_config_kb()`. Grep shows no `standard_recursion_config()`, `specie_profile_reference()` or literal `CircuitConfig {` use outside it.
   - `sample_cache::decode` additionally rejects a loaded sample whose config differs (`sample_cache.rs:156`).
3. **Verify paths take configuration from pinned data, not types.**
   - Aggregate and receipt: `VerifierCircuitData::from_bytes(pinned)`. The config, FRI parameters and gates are those in the bytes. The bytes are digest-checked at startup, and the production metadata is checked by `fold_vk_pin` at release.
   - Release: `verify_supplied_wrap` decodes only the verifier-only part and uses the canonical common (production: `include_bytes!` of `release-common.bin`, tied to `RELEASE_COMMON_SHA256` by the generator) (spec #verifier-profile-vk-trust).
   - A compiled alternative could therefore change acceptance only by changing pinned bytes, which the pin checks catch.
4. **Build features.**
   - CMake builds default features plus at most `simd-avx512` (`cmake/Rust.cmake:89-95, 117`).
   - `gpu` (which swaps `ValMmcs2` for `CudaMmcs2`, whose `verify_batch` delegates to the CPU MMCS) is not enabled.
   - `test-seams` comes only through dev-dependencies (already filed elsewhere: `fold-cdylib-shared-target-dir-admits-test-seams-build`).
5. **Known (operator), recorded once:** the checked-in fold VKs, `verifier-profile.json` (57/54 queries) and derived fixtures predate the source's 23/59/62 recursion profile. One rebake is pending. Not investigated further.

**Conclusion:** the argument closes.

### D. Memoized verifier-state keying

**Claim.** Every process-global cache in the linked library (circuit data, common data, dummy proofs, derived pins) is keyed by, or checked against, every parameter its contents depend on (FRI mode, ring depth, network, capacity class, inner proof shape).

Inventory (grep `OnceLock|static|thread_local|lazy_static` over the fold crate, validity and the vendored trees):

| Cache | Used on | Depends on | Keying / check |
|---|---|---|---|
| `PROD_COMMON` (`pipeline.rs:1132`) | release screen, self-cert, bake | nothing (`include_bytes`) | mode-split static; bytes tied to pin by generator |
| `DEV_COMMON` (`:1147`) | same, dev only | FRI mode | mode-split; its derivation freezes mode = dev via `make_config2` |
| `D_BATCH_RELEASE` (`:566`) | release screen, self-cert, bridge bake | FRI mode | derivation freezes the mode; checked at startup against `RELEASE_D_RELEASE` (`CheckReleaseProfilePin`) |
| `D_RELEASE` (`:434`) | `screen::accept_release_stateless`, `vk::verify_and_apply_wrap_release` (no C-ABI export) | FRI mode | freezes mode; no runtime pin (noted earlier for l.115) |
| `D_BRIDGE_BLOCK` (`:702`) | bridge bake only | FRI mode | freezes mode; anchored through the fold VK |
| batch-burn `CACHE` (`:684`), `DUMMY` (`:803`) | bake, relayer prove | mode, inner shape (fixed `BATCH_BURN_ROWS`) | first bundle wins; in-circuit VD equality and fold VK |
| bridge-block `CACHE` (`:763`), `UNIFORM` (`:840`), `COMPRESSED` (`:1031`), `DUMMY_COMP`/`DUMMY` (`:1087-1108`) | bake, prove | mode, fixed `TOTAL_ROWS`; dummy carries the bake trace domain (Mainnet) | gated by `bridge_sel` in-circuit; anchored through the fold VK |
| `class_circuit_slot` C128/C256/C512 (`:1555-1557`) | prove | class, mode, inner shape (fixed per class) | keyed by class; checked against baked class VD in-circuit |
| Poseidon2 `FROZEN`, `Consts24` caches (validity) | everywhere | nothing | parameter-free |
| plonky2 `GPU_MERKLE_CB`, field `tests_non_rand::value`, p3 FRI forge thread-local, validity `FORGE_*` | — | — | gated by `gpu` / `disable-randomness` / `test-forge` / `test-fixtures` features |

Argument:
1. Nothing on the aggregate or receipt verify path reads any of these caches. `verify_aggregate_impl` uses only the caller's bytes, `Consts24::frozen()` and `network_of_genesis` (a pure table).
2. On the release-screen path, the common is selected by the current mode from mode-split statics. Every other cache it uses is derived through `make_config2()`, and that derivation freezes the mode first, so its content always matches every later `fri_params()`/`active_fri_mode()` read. Mode is the only parameter these caches depend on: none of them depends on ring depth, and the network enters only as a public input.
3. Prover-side shape-unkeyed caches cannot produce acceptance. A mismatched cached circuit yields a failed prove, or a wrap that the fold's in-circuit VD equality rejects. In production the resulting fold key is checked by the node (`CheckVerifyVk`). The library-side anchor is conditional, as filed under A.
4. The disk caches are keyed by (depth, mode, pinned digest) (`fold_cache.rs:72-80`) and by `m{mode}-r{depth}/{BUILD_ID}-{class}` (`sample_cache.rs:93-101`). Bridge sample ids 0/1/2 do not collide with class ids 128/256/512.
5. Several handles in one process: a second `FoldCore::new` with another mode panics, which gives a null handle. A different depth shares only depth-independent caches; the ring wrap is rebuilt per core, and the work proofs are a per-core map keyed by nBits.

**Conclusion:** the argument closes. Failure mode l.328 does not manifest on a verifier path.

## Issues filed
- `/workspace/audits/aggregate-soundness/issues/plausible/daemon-production-fold-bake-skips-pin-anchor-without-cache-dir-or-pin.md` (Info; A)

## Unanchored findings
- None.

## Out-of-batch findings (not filed)
- The issue filed under A also bears on l.123 (Bake-input integrity, unticked). It corrects the depth-2 C step "runtime baking is anchored", which holds only on the cache branch. The l.123 dispatch should cite it.
- `verify_aggregate_impl` checks the all-zero genesis root and id only by `debug_assert!` (failure mode l.255). It is harmless for the id, which goes through the table lookup. A zero `groot` is compared with `pis[0..12]`, and that value is pinned in-circuit, so it is also fail-closed. Recorded.
- The daemon does not refuse `fri_mode = 1` for `network_id = 1` (failure mode l.325). The node refuses the result via `CheckVerifyVk`. Already recorded by an earlier run.

## Missing from targets
- The `nightly-2026-10-08` cargo toolchain, to run the confirming tests: production `FoldProver` bake with `SPECIE_FOLD_CACHE_DIR` unset and a drifted sample; `FoldProver::new_with_ring_depth(0, 5)`; the release screen called without the setter and after a `Malformed` early return followed by `set_fri_mode(1)`. This is an environment requirement, not a target dependency (same class as existing `missing.md` entries).

## Items to add to enumeration lists (not applied; coordinator decides)
- **To `failure-modes.md`** (under "Native key-pin checks missing, weak or applied to a different copy"): `Library-side pin anchor applied only on one return path (cache hit / store) of a bake or load routine, so the uncached or unpinned path returns an unanchored key and only a consumer-side check stands.`
- **To `failure-modes.md`** (under "Runtime FRI mode or configuration selectable"): `Mode getter used for selection reads the environment without freezing while the parameter accessor freezes, so a selection made before the first freeze can be flipped by a later setter call.`
- **To `security-properties.md`** (under l.116): `Library-side pin anchoring — every production bake or load in the linked library is checked against the pinned digest on every path, independent of cache configuration, and an unpinned parameter set is refused.`
- **To `code-locations.md`** (prover / fold): `prover/fold/specie-fold/src/fold_cache.rs` `load_or_bake_fixed_point` (cache-disabled and no-pin return paths, l.461-483); `chainstate/validation.cpp:35` (header rulesVersion gate that makes the daemon's ignored selector unreachable).

## Ambiguities / uncertainties
- A: I read "verifying under a default" as forbidding the daemon's ignored `rules_version`. Its outcome is a reject and the path is unreachable, so I did not file it. A same-root issue may already exist in another audit; I saw only its filename, `native-circuit/.../daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs.md`. The coordinator should decide whether this audit needs its own copy.
- B: under the narrower reading (only the configured in-tree processes), B holds outright. Under the library-level reading, the gap is the already-filed dev default.
- D: I read "checked against" as satisfied by in-circuit VD equality plus the node-side fold-VK check for prover-only caches. A stricter reading, requiring a library-side check, would also count the filed A issue against D.
