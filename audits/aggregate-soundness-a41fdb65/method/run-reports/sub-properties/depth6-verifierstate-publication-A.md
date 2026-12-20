# Sub-property Audit Run: Verifier-state publication ordering

**Batch**: `security-properties.md` → Node aggregate verification under pinned keys and parameters / Check-use identity across copies / Concurrent-access consistency / Verifier-state publication ordering (l.155)

Items audited:
- A (Verifier-state publication ordering): the argument closes for the designated processes (`specied`, `specie-proverd`). Every flag, pointer and lazily initialised global on a verification path is written before the threads that read it are created, or is a SeqCst/`OnceLock`-published value derived after the mode freeze. On the aggregate and receipt verify paths, nothing is cached on first use. Two gaps remain. One is new and filed at Info: the C++ verifier pointers and enforcement switch are correct only because of undocumented init ordering. The other is the Rust library-level default FRI mode for an embedder that never calls the setter; it was already filed and is not re-filed.

Items deferred:
- None.

Items skipped:
- None.

**Sub-leaves identified** (argued individually below):
- Inside A: `A1 Node verifier selection and enforcement switch publication` (C++ `m_agg_verifier`, `m_release_verifier`, `m_history_verifier`, `m_aggproof_enforce`, `m_require_release_verify`, `BlockCommit` copies, coverage-gate install). Holds through thread-creation happens-before. The fragility is filed.
- Inside A: `A2 Fold-library FRI-mode freeze precedes every mode-dependent derivation and verification` (Rust `FOLD_FRI_OVERRIDE`, `fri_params`, `active_fri_mode`). Holds in `specied` and the daemon. The library-level gap is already filed (`release-screen-abi-runs-under-process-fri-mode-defaulting-to-dev`).
- Inside A: `A3 Lazily initialised verification data is keyed by, or derived after freezing, every parameter it depends on, independent of which thread initialises it` (`OnceLock`s in `pipeline.rs`, `Consts`, plonky2 `lazy_static`s). Holds.
- Inside A: `A4 Verdict and latch bits are written and read under the lock that orders them with the verification they record` (`m_agg_verified_ancestors`, `m_admission_matched`, `m_coverage_latched`, memo epochs, `m_cached_finished_ibd`, producer atomics). Holds. The producer flag-insert interleaving under a hypothetical runtime swap is part of the filed issue.
- Inside A: `A5 Daemon verifier state published before verify threads exist, and the node's key check is on the same object the daemon verifies with` (`vk_cached` `Arc`, verify-socket reconnect `CheckVerifyVk`, `m_verify_mu`). Holds.

**Context loaded**:
- Code:
  - `node/src/node/init.cpp:310-560` (whole install sequence);
  - `node/src/node/node_context.hpp:290-470, 805-885`;
  - `node/src/node/node_context.cpp`: `Startup` 416-620, 856-912; setters 3975-4085; `DeriveAggVerifyInputs`/`VerifyAggregateWithInputs` 4359-4385; memos 4410-4470; producer thread and `ProduceBundleUpTo` 4780-4975;
  - `node/src/chainstate/chainstate_manager.{hpp,cpp}` (gate, latch, atomics, test-skip setters);
  - `node/src/consensus/fold/{aggregate,release,history_receipt}_verifier_fold.cpp`, `prover_client.{hpp,cpp}` (reconnect, VK check, shutdown);
  - `node/src/consensus/genesis_roots.h`;
  - `prover/fold/specie-fold/src/{config.rs 160-285, abi.rs 62-290 and 670-790, screen.rs 85-215, server.rs 120-420, pipeline.rs 425-446, 560-580, 676-712, 1120-1151}`;
  - a full grep inventory of `OnceLock|static|thread_local|Atomic*|lazy_static` over the fold crate, validity and vendored plonky2;
  - `validity/src/poseidon2_w24.rs` (`Consts24::frozen`).
- Spec: `#vp-runtime-fri-mode-and-inner-fri` (verifier-profile.json "runtime.initialization": call `set_fri_mode(0)` before verification or common-data construction and prohibit later changes); `#vp-entry-points`; `#orch-o3-single-threaded-lifecycle`; `PROOF-HANDLING-SPEC.md` roles table.
- Failure modes: l.454 (relaxed flags, lazy globals by first thread), l.455 (verifier swap not atomic with cache invalidation), l.322-328 (FRI mode defaults, implicit freeze, OnceLock keying), l.339 (null verifier by default), l.367 (assurance scoped to `cs_main` state), l.420 (gate always-true when enforcement off).
- Prior run logs consulted: `depth4-checkuse-anchoring-chainview-concurrency-storedrecord-A-B-C-D.md` (C.4, a short treatment of this item inside its parent, not labelled), `depth3-absentpin-frimode-staticcfg-memokey-A-B-C-D.md` (OnceLock inventory), `depth4-cursor-forkchoice-verdictauth-latchinval-A-B-C-D.md`, `depth6-freshness-...`. I re-derived every step here against the code rather than relying on their conclusions.

## Argument summary

**Claim (strongest reading).** For every process-global or per-node piece of state that selects, configures or records the result of a verifier, three things hold. Here "selects, configures or records" covers the aggregate, release and history verifier pointers, the rule:aggproof enforcement switch, the release-verify requirement, verifier-installed markers (relay enable), the FRI mode, `OnceLock` circuit, common data and commitments, verified flags, latches and memos.
1. Any thread that reads the state to accept or serve an aggregate, release batch or receipt observes a value written after the verifier, key or data it refers to was fully constructed (publication ordering).
2. No reader observes a partially written or stale value that would select a weaker or absent verifier (read ordering).
3. Lazily initialised data is identical whichever thread first triggers it, because every parameter it depends on is fixed before the first trigger (designated-parameter initialisation).

The adversary is any peer or RPC caller that chooses when to deliver aggregates, release batches and requests relative to startup and to other workers. It can therefore make any worker the first verifier.

### A1. Node verifier selection and enforcement switch

1. *Writers.* Grep over `node/src` (excluding tests) shows that every production write is in `init.cpp`, on the main thread:
   - `SetAggproofEnforce` (init.cpp:363);
   - `SetOwnedAggregateVerifier` (499 daemon client / 503 `FoldVerifier`);
   - `SetOwnedReleaseVerifier` (508);
   - `SetOwnedHistoryReceiptVerifier` (512);
   - `EnableMockVerifier` (526/532; returns false off regtest, node_context.cpp:4073-4075).

   `Startup()` itself fills `m_agg_verifier` with the null verifier if unset (434-436) and copies `m_release_verifier` and `m_require_release_verify` into `BlockCommit` (476-478) under `cs_main`. It refuses to start on a value-bearing network without a release verifier (479-484). It installs the coverage gate lambda (553-561) immediately after creating `m_chainstate`, before any block is loaded or connected, so `PassesCoverageGate`'s "no gate, so pass" branch (chainstate_manager.cpp:741) is never observed on a live chainstate. The only post-`Startup` writes are `SetFoldClient`/`BuildProducerEnv`/`SetProve`. They are prover-side, and the producer thread that reads them is created later, by `KickProducerToTip`.
2. *Readers and their threads.*
   - History worker: created at node_context.cpp:615, inside `Startup`.
   - Release-admission worker: created at 911; its `get_verifier` lambda at ~873 returns the raw `m_release_verifier`.
   - Producer thread: 4794, via `KickProducerToTip`, after init.cpp:558.
   - msghand/net: `PeerStack::Start`, init.cpp:591.
   - RPC and light-serve workers: init.cpp:609.

   The only earlier thread, the log-rate-limit scheduler (init.cpp:318), touches no verifier state. The alternate `node_run_main.cpp` is test-only (node/test/CMakeLists.txt:246).
3. *Ordering.* Every write in step 1 is sequenced before the `std::thread` constructions in step 2 on the same (main) thread, and thread creation synchronises-with the thread body. So every reader observes the final pointer and flag values. The objects behind the pointers are fully constructed before the pointer store, because `make_unique` completes before `SetOwned*` is called.
4. *Consistency of selection with enforcement.*
   - On value-bearing networks, `aggproof_enforce` is forced true (355-362).
   - `want_verify` is true unless mock flags are set, and mocks are refused off regtest, so a real verifier is always installed when enforcement is on.
   - `want_release_verify` is true, so the release verifier is installed and the FRI mode is selected first (A2).
   - `AggregateRelayEnabled` / `IReleaseBatchRelay` derive "verifier installed" from the same pointers, so the markers cannot run ahead of the verifier.
5. *Gap (filed, Info).* Nothing but that call order makes steps 1-3 true. The members are plain and unannotated, the setters are public, and no `started` assertion exists. `SetAggregateVerifier` clears the verified set under `cs_main` and then swaps the pointer outside it. `SetOwned*` destroys the previous owned object before redirecting the raw pointer. The off-lock readers are `VerifyAggregateWithInputs` (4380-4382, msghand and producer) and `get_verifier` (release worker). A post-start call would therefore be a data race or use-after-free, or would re-flag under the old verifier (producer insert at 4920 has no generation check). Filed as `verifier-pointers-and-enforce-switch-published-only-by-init-ordering`. It is related to, but distinct from, the native-circuit audit's `agg-verifier-swap-keeps-coverage-cursors-and-latches`, which covers the cursors and latch rather than publication.

### A2. FRI-mode freeze precedes every mode-dependent derivation

1. `FOLD_FRI_OVERRIDE` is an `AtomicU8` written only by `set_fri_mode`, as a SeqCst CAS 0→{1,2} (config.rs:173-191). Once non-zero it never changes, and a conflicting call returns `Err`.
2. `fri_params()` (211-228) freezes the env-derived mode on first use if unset. `make_config2()` reads it twice (blowup/queries and pow), and the value is identical once frozen.
3. `active_fri_mode()` (194-207) reads the env *without* freezing when unset. That is the only divergence window, and only before the first freeze.
4. In `specied`, `SelectAndAssertReleaseFriMode(prove_fri)` runs at init.cpp:428, before any other fold ABI call. The node calls the fold only from the three verifier wrappers and the two init helpers; grep of `specie_fold_|specie_verify_|specie_accept_` confirms this. It reads the mode back and refuses startup on mismatch (release_verifier_fold.cpp:57-71). This meets `#vp-runtime-fri-mode-and-inner-fri` ("call `specie_fold_set_fri_mode(0)` before verification or common-data construction ... prohibit subsequent mode changes"). The same `want_release_verify` condition guards both the setter and the release-verifier install, so a release screen never runs in an unfrozen process. `-provefri≠0` is refused off regtest (init.cpp:365-369).
5. The aggregate and receipt verifiers do not read the FRI mode at all (A3.1), so their correctness does not depend on this freeze.
6. In `specie-proverd`, `FoldCore::new` freezes the mode from argv before `vk_cached` is computed and before the verify listener thread is spawned (server.rs:326-383). The node then checks the daemon VK against its pin (A5).
7. *Gap (known, not re-filed).* At library level, a process that calls `specie_accept_batch_release_stateless` without the setter gets the dev mode (env default). Already filed: `release-screen-abi-runs-under-process-fri-mode-defaulting-to-dev`. A second consequence of step 3 was proposed by an earlier run as a failure mode. A selection made through `active_fri_mode()` before the first freeze (the `canonical_batch_burn_common()` branch choice) can disagree with a later `fri_params()` freeze if a racing setter wins in between. It does not arise in `specied` or the daemon.

### A3. Lazily initialised verification data

1. *Aggregate and receipt path* (`verify_aggregate_impl`, abi.rs:103-205; `specie_verify_history_receipt` 250-286). The VK is deserialised from the caller's bytes on every call, so there is no cached key or common data. `decode_aggregate` uses that per-call common. The globals read are:
   - `Consts24::frozen()`, which builds constants from compile-time tables with no static (poseidon2_w24.rs:70-77);
   - `network_of_genesis`, a pure table;
   - plonky2 `lazy_static` Poseidon2 constant tables (deterministic, `Once`-synchronised);
   - `GPU_MERKLE_CB`, which only exists with the `gpu` feature and is prover-only.

   No first-use cache exists on this path, so "which thread verifies first" cannot matter. The C++ wrappers hold no statics (grep), and `FoldVkFor`/`RGenesisStateRootBytes` are pure functions of compile-time data.
2. *Release screen path* (abi.rs:673-738; screen.rs:88-174; vk.rs `verify_batch_burn_wrap`).
   - The common comes from `canonical_batch_burn_common()`, which re-reads the frozen mode each call and returns `PROD_COMMON` (`include_bytes!`, parameter-free) or `DEV_COMMON` (built under the frozen dev mode).
   - `D_BATCH_RELEASE` (pipeline.rs:565-576) is a `OnceLock` whose initialiser calls `make_config2()` and therefore uses the frozen mode. It depends on nothing else (fixed `BATCH_BURN_ROWS`).
   - `OnceLock::get_or_init` runs exactly one initialiser. Concurrent callers block until it completes and then read the value with acquire ordering. So the release worker (phase B) and a connect-time `BridgeState::ApplyBlock` racing to be first both get the same value, derived under the frozen mode.
   - The signing domain is passed explicitly (`network.domain_limbs(height)`), not read from the `TRACE_DOMAIN` thread-local, so the worker thread's thread-local state is irrelevant.
3. *Prover-only caches* (batch-burn `CACHE` built from the first bundle, bridge-block caches, class slots, dummies). They are first-bundle-keyed, but they feed proving only. A mismatched cache yields a failed prove, or a proof checked by the pinned fold VK or the release screen. They are never consulted by an acceptance decision.
4. *Thread-locals on verifier paths*: `SKIP_NATIVE_FINAL_POLY_CHECK` is constant false without `test-seams`. The forge thread-locals are `test-forge`/`test-fixtures`-gated (prior runs covered cdylib feature contamination, filed as `fold-cdylib-shared-target-dir-admits-test-seams-build`).

### A4. Verdict, latch and memo bits

- `m_agg_verified_ancestors`, `m_admission_matched` and `m_coverage_latched` are `GUARDED_BY(::cs_main)`. Writers hold `cs_main`. Readers are the gate and fork choice under `cs_main`.
- The memos `m_cov_memo_*` and `m_agg_active_neg_*` are plain but read and written only inside `LOCK(::cs_main)` (4413-4470). Their key epoch `m_agg_store_epoch` is a relaxed atomic whose every write (4582, 4628, 4658) is under `cs_main`, so the lock supplies the ordering.
- The verified-flag insert after an off-lock verify (producer 4914-4923) is ordered by the subsequent `LOCK(::cs_main)`. Its inputs come from an immutable `CBlockIndex` (prior runs).
- `m_cached_finished_ibd` uses acquire/release. IBD affects halt reporting only, not gating.
- `test_skip_pow_checks_`/`test_skip_contextual_checks_` are acquire/release and throw off regtest.
- Producer atomics (`m_producer_reorg_lca` relaxed CAS/exchange, `m_producer_cursor_height`, `m_producer_failed_height`) carry single values that guard no other data. They steer the miner's waiting and the prover's rewind. Production output is still verified before it is flagged, and coverage is branch-checked. A missed or late reorg signal can make the producer fold a stale branch, which is a liveness and production concern and not an acceptance one. Recorded below.
- `m_coverage_retry_armed` is a retry hint.

### A5. Daemon verifier publication

- `server.rs:326-383`: the bake (`specie_fold_prover_new_with_ring_depth`) completes, then `vk_cached = Arc::new(vk_bytes())` is created, then the verify listener thread is spawned with an `Arc` clone. Each verify connection thread verifies with, and answers `OP_VK` from, that same `Arc`, so the key the node checks is the key the daemon verifies with.
- Node side (`prover_client.cpp`):
  - `m_verify_sock` is mutated only by `ConnectVerifySocket` (constructor) and by `RequestResilient` while the caller holds `m_verify_mu` (`Verify` 792-793).
  - Every new verify fd passes `CheckVerifyVk` (pinned digest) before it is published to `fd` (618-628).
  - In owned mode, `BeginShutdown` does not close the verify fd, so there is no fd-number reuse under a concurrent verify.
  - `m_ring_depth` and `m_ok` are constructor-only.
  - A daemon respawn rebinds `.verify` only after its own bake (`remove_file`, then `bind` after the bake), so a reconnect cannot reach a half-baked verifier.

**Failure-mode cross-check.**
- l.454 (relaxed flags, lazy first-thread init): no relaxed flag guards verifier data (A4). The FRI mode is SeqCst and frozen before use (A2). `OnceLock`s are synchronised and derived after the freeze (A3). Passes; the library-level default is already filed.
- l.455 (swap not atomic with invalidation): unreachable today. The publication side is filed here.
- l.322-324 (dev default, implicit freeze before setter): `specied` sets the mode first. Already filed at library level.
- l.328 (OnceLock keyed by fewer parameters): no verifier-path cache depends on anything but the frozen mode.
- l.339 (null verifier by default): `Startup` installs Null only when nothing else was installed. On value-bearing networks init always installs a real verifier or refuses. The release check is enforced at two sites (init `#else` branch and `Startup` 479-484).
- l.367 (assurance scoped to `cs_main` state): this applies here. The verifier members are outside thread-safety analysis, which is part of the filed issue.
- l.420 (gate always-true when enforcement off): enforcement cannot be turned off on value-bearing networks at init, and no runtime setter is reachable. Covered by the filed fragility.

**Confirming / refuting tests** (no toolchain available here):
- A TSan build of `specied` running the aggproof functional tests with `-prove` and concurrent `AGGPROOF` floods. Expect no races on the verifier members.
- A fault-injection seam calling `SetOwnedAggregateVerifier` or `SetAggproofEnforce(false)` after `Startup` under TSan/ASan. Expect a race and a use-after-free (filed issue).
- `cargo test` with a harness that spawns N threads calling `specie_accept_batch_release_stateless` simultaneously as the first use after `set_fri_mode(0)`. Assert that all see the same `D_BATCH_RELEASE`, equal to `RELEASE_D_RELEASE`.
- The same harness without `set_fri_mode`, with one thread racing `set_fri_mode(0)` against a screen call. This demonstrates the `active_fri_mode`/`fri_params` divergence window (library-level, already filed).

**Known pending rebake.** The verifier profile's `runtime.inner_fri.num_queries` is 57 against `PROD_NUM_QUERIES = 62` in config.rs. This is the known 23/59/62 recursion-profile raise rebake, recorded once and not pursued.

## Issues filed
- `/workspace/audits/aggregate-soundness/issues/plausible/verifier-pointers-and-enforce-switch-published-only-by-init-ordering.md` (Info, fragility)

## Unanchored findings
- None.

## Out-of-batch findings (not filed)
- `init.cpp` calls `::setenv("SPECIE_FOLD_SAMPLE_CACHE"/"SPECIE_FOLD_CACHE_DIR")` while the log-scheduler thread is already running. `setenv` concurrent with any `getenv` is undefined behaviour in glibc. The Rust `active_fri_mode()` calls `std::env::var` and is not running then (the mode is already frozen), so this is liveness or robustness only.
- The relaxed `m_producer_reorg_lca` exchange can miss a reorg signalled concurrently with `TakePendingProducerReorg`. The producer then folds one pass on the stale trailing replica. Output is still verified before it is flagged and is branch-checked for coverage, so there is no acceptance impact. Production liveness only (node-liveness scope).
- `ProduceBundleUpTo` flag insert without a byte-equality re-check was already noted by the depth-4 run; it is not re-noted as a new item.

## Items to add to enumeration lists (proposals only; coordinator decides)
- **To `security-properties.md`** (under l.155): `Install-before-start invariant — verifier selection, enforcement and release-verify requirement are immutable once the first worker thread exists, and this is enforced (assertion or immutable snapshot), not only implied by init call order.`
- **To `failure-modes.md`** (under l.454): `Owned verifier object replaced (unique_ptr reassignment) before the raw pointer used by off-lock workers is redirected, so an in-flight verification calls through a freed object.`
- **To `failure-modes.md`** (under l.454): `Verified-flag insert after an off-lock verification carries no verifier generation, so a flag computed under a replaced verifier is recorded after the cache clear.`
- **To `code-locations.md`** (node): `node/src/node/node_context.cpp:4380-4382 VerifyAggregateWithInputs (off-lock m_agg_verifier dereference, msghand and producer threads)`; `node/src/node/node_context.cpp ~873 env.get_verifier (raw release-verifier pointer handed to the release worker)`; `prover/fold/specie-fold/src/server.rs:362-383 (vk_cached Arc published to verify threads after bake)`.
- **To `spec-statements.md`**: none new; `#vp-runtime-fri-mode-and-inner-fri` already carries the initialisation rule.

## Missing from targets
- A Rust nightly toolchain and C++ compiler with TSan/ASan, to run the confirming tests above. This is an environment requirement, already recorded in `missing.md` by earlier runs.

## Ambiguities / uncertainties
- I read "published only after ... the verifier they guard" to cover future runtime installs through the public setters, so I filed the fragility at Info. Under a narrower reading limited to the current call graph, A holds outright.
- The native-circuit audit's `agg-verifier-swap-keeps-coverage-cursors-and-latches` overlaps on the swap scenario. This issue is scoped to publication ordering and use-after-free. The validator may decide to merge them.
