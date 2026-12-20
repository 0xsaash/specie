# Sub-property Audit Run: untrusted proof shape / configuration independence / host independence / soundness premises discharged

**Batch**: `security-properties.md` lines 174, 181, 182, 186. These are four depth-2 children, from three different parents: Verdict-kind agreement, Verdict independence from local configuration and host, and Lean model and premise inventory.

**Items audited**:
- A (Untrusted proof shape bounded before use): **the argument closes.** I re-derived it from the vendored plonky2 reader, the shape validator and every untrusted decode site in `specie-fold`. Every count the reader uses to allocate or iterate comes from the node-pinned `CommonCircuitData`, except three, and each of those is bounded: the PI count (iterated without pre-reservation, so bounded by the input bytes); the Merkle-proof lengths (a `u8` from the proof, then checked by `validate_fri_proof_shape`); and the VK cap height (pre-checked equal to the canonical value). Input sizes are capped (512 KiB aggregate and release proof, 256 KiB VK). Every decode and verify runs under `catch_unwind` with `panic = unwind`. `verify` always calls `validate_proof_with_pis_shape` and `validate_fri_proof_shape`. No verify path skips them. No new issue.
- B (Configuration independence): **the argument closes on value-bearing networks.** Every flag that could change a verdict is forced or refused on mainnet and testnet. The anchor-floor and weak-subjectivity checkpoint gate is a shipped chain parameter (0 today). Bridge state is always constructed. The release verifier is always installed in-process. The `-prove` daemon is bound to the pinned VK on every (re)connect. The one config-dependent verdict class is the already-filed `-prove` daemon rc remap. Not re-filed.
- C (Host independence): **closes, with one gap filed at Info**: `fold-blake3-pure-feature-keeps-runtime-simd-dispatch-on-verify-path`. The node's C consensus code is portable: C BLAKE3 portable-only with NEON off, picosha2 width-safe, no intrinsics, no type-punning, no `long`, explicit-shift codecs. Runtime-derived verifier constants that use packed arithmetic (D_release, the circuit-built release common) are pinned and checked fail-closed at startup. The gap: the linked verifier's Rust BLAKE3 header-id recomputation is CPU-dispatched, contrary to the in-tree "portable backend" claim.
- D (Soundness premises are discharged by production): **the argument closes for 20 of the 21 `NativeChecks` fields.** I checked each against the production check on the same values: version, height, prev, pow, ASERT difficulty, MTP median, parses, payload, capacity (including matured and releases), ring and execution roots, release height, bridge-op ceiling, release amounts, tx non-emptiness, signatures, head rules (expiry, fee_max and expiry caps, fee ceiling at the header base fee), lock chain and amount, and register chain-id. `size` is the exception; it is already filed as `rule-bodysize-enforced-only-at-submit-gate-not-at-connect` and not re-filed. The `difficulty` premise is not discharged on regtest (native powLimit at every height), which is non-value-bearing.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Proof-reader counts come from pinned common data, not the proof`. Outcome: holds. The query rounds, arities, opening widths, final-poly length and cap height used to read the proof all come from `common` (`serialization/mod.rs:343-605`). Only the PI length and the Merkle-proof lengths come from the stream, and both are bounded.
- Inside A: `Shape check precedes every acceptance`. Outcome: holds. `verify()` → `validate_proof_with_pis_shape` (`plonk/verifier.rs:29`). FRI → `validate_fri_proof_shape` (`fri/verifier.rs:80`). The PI-count equality `== common.num_public_inputs`. There is no `verify_with_challenges` caller in `specie-fold`.
- Inside A: `Release native and in-circuit verifiers use one common`. Outcome: holds by a startup tie. Native uses the pinned `release-common.bin`. The fold uses `canonical_batch_burn_common()` as well (`fold_core.rs:285`). The node refuses to start unless the circuit-built common's SHA-256 and D_release equal the pins (`init.cpp` `CheckReleaseProfilePin`; `abi.rs:specie_fold_release_profile_pin`).
- Inside B: `Daemon-mode verifier bound to the pinned VK`. Outcome: holds. `CheckVerifyVk` runs on initial connect and on every reconnect (`prover_client.cpp:404, 618`). The daemon's verifier code is not bound; that is a separate unticked item, line 204.
- Inside C: `Packed-arithmetic-derived verifier constants are pinned fail-closed`. Outcome: holds. `batch_release_preproc_commitment()` runs `pcs.commit` (packed DFT and Merkle, which differ per CPU profile at compile time) but is compared with the generated pin at startup. The aggregate VK is embedded bytes checked by digest.
- Inside C: `Verify-side BLAKE3 is host-independent`. Outcome: **gap**. Filed Info.
- Inside D: `Native median-time-past equals Lean median`. Outcome: holds. Lean `median` sorts and takes `[len/2]` over `(parent::older).take 11` (`ValidBlock.lean:325`). Native `GetMedianTimePast` sorts up to 11 timestamps from `pindexPrev` and takes `[(n)/2]` (`chain.h:184-195`). The two agree for every n ≤ 11, including the short early chain.

**Context loaded**:
- Docs: `AUDIT-GUIDE.md`, `SECURITY-ISSUE-TEMPLATE.md`, `AVOIDING-FALSE-POSITIVES.md` (§1 and headings), `context/specie/TARGET.md`, `security-properties.md` in full, `missing.md`.
- failure-modes.md: §Reject-reason and verdict-kind disagreement (361-372, the untrusted-shape leaves), §Native entry points (373-383, configuration and host leaves), §Model or reference drift / formal (384-464, including 461-462 on SIMD backends and the GPU path), 222, 320.
- Prior runs read as research (re-derived, not relied on): `verdict-config-mirrors-lean-conformance-children.md`, `hashsep-rejectcode-precedence-verdictkind-children.md`, `prepin-ambient-bitcanon-blake3-children.md` (BLAKE3 Missing note). The plausible-issue list was scanned for duplicates.
- Code read:
  - Fold: `encoding.rs` (full), `abi.rs` 1-260 and 660-760, `vk.rs` 1-260, `screen.rs` (full), `server.rs` 60-120 and 180-300, `config.rs` 80-230, `pipeline.rs` 565-576 and 1130-1151, `fold_core.rs` (`burn_common` sites), `Cargo.toml` features.
  - Vendored plonky2: `util/serialization/mod.rs` (readers 130-605, 1068-1085), `plonk/validate_shape.rs`, `plonk/verifier.rs` 1-80, `fri/validate_shape.rs`, `recursion/cyclic_recursion.rs:211-232`, `hash/` listing (scalar Poseidon2 permute).
  - Plonky3: `koala-bear/src/lib.rs` and `monty-31/src/monty_31.rs` arch cfgs (packing only).
  - Node: `init.cpp` 240-256 and 320-620, `node_context.cpp` 185-206, 460-495, 700-790, 2225-2245, 2783-2960, 3267-3300, 3855-3945; `chainstate_manager.cpp` 770-790; `block_commit.cpp` 80-200; `block_prescreen.hpp`; `consensus_graft.cpp`; `chain.h:184-195`; `validation.cpp:20-40`; `ledger.hpp` 80-110 and 330-470; `ledger_abi.cpp` 55-115; `block_shape.hpp`; `bridge_op_ceiling.hpp`; `transaction.cpp` (fee_max and expiry caps); `prover_client.cpp` 400-415, 585-630, 720-880; `proverd_profile.hpp`; `release_verifier_fold.cpp`; `aggregate_verifier_fold.cpp`; `node/CMakeLists.txt:1-40`; `third_party/blake3/blake3_impl.h`; `consensus/vendor/picosha2.h`; `consensus/mmr.hpp`; `state_engine.hpp` 200-216.
  - Build: `cmake/Rust.cmake` 60-170, `cmake/with-cpu-profile.sh`, the Cargo profiles (no `panic=abort` anywhere outside vendored Plonky3).
  - Lean: `BlockComposition.lean:326-381` (NativeChecks, ValidParent), `ValidBlock.lean` (median, version, ACCEPTED_RULES), `BridgeShape.lean:33-45`.

## Argument summary

### A — Untrusted proof shape bounded before use
**Claim (strongest reading).** For every verify path whose result can become a verdict or coverage, and for any bytes an adversary supplies as an aggregate, a release batch proof, or a registrant-designated release VK, the code bounds every length, width, degree or count taken from those bytes before it is used to allocate, shift, index or pair. The result is a positive reject, never an abort. Nor can any path accept a proof whose shape differs from the designated common data.

Verify paths: (1) the in-process aggregate verifier `specie_verify_aggregate`; (2) the `-prove` daemon `OP_VERIFY`, which calls the same function; (3) the history receipt; (4) the release screen `specie_accept_batch_release_stateless`; (5) prover-side re-decodes (`fold_core.rs:388`, `prove.rs:832`, `prove.rs:494`).

1. **Input caps.**
   - Aggregate: `MAX_AGG_SIZE = 512 KiB`, checked before parsing (`encoding.rs:46`).
   - Release proof: `MAX_WRAP_PROOF_BYTES = 2^19` (`vk.rs:142`). Release VK: `MAX_WRAP_VK_BYTES = 2^18` (`vk.rs:72`).
   - The C++ wire decode caps the same sizes (already-ticked sibling). The ABI checks `n_rel <= MAX_BRIDGE_PROOFS` and the exact record length before slicing (`abi.rs:706-711`).
   - Daemon frames are capped at 128 MiB. The daemon's peer is the node itself.
2. **Shape source.** `ProofWithPublicInputs::from_bytes(bytes, common)` reads:
   - caps with `1 << common.config.fri_config.cap_height`;
   - openings with `common.num_constants` / `num_routed_wires` / `num_wires` / `num_challenges` / `num_partial_products` / `quotient_degree_factor`;
   - FRI caps per `common.fri_params.reduction_arity_bits.len()`, query rounds per `common...num_query_rounds`, step arities `1 << ar` from common, final poly `final_poly_len()` from common (`serialization/mod.rs:343-605`).

   The `common` used is pinned in every case: the aggregate VK is node-embedded with a digest check (`CheckFoldVkDigest`), and the release side uses `canonical_batch_burn_common()`, which is the pinned `release-common.bin` in production FRI mode. Degree bits are never read from the proof.
3. **Stream-supplied counts.**
   - The PI count `read_usize` feeds `read_field_vec`, a `(0..len).map().collect::<Result<Vec>>()`. `GenericShunt` reports a lower size hint of 0, so `Vec` grows as elements arrive and allocation is bounded by the bytes read. `read_usize_vec` and `read_fri_query_rounds` carry the explicit `/* specie: no reserve */` patch.
   - The Merkle-proof sibling count is a `u8` (≤ 255), checked by `validate_fri_proof_shape` against `lde_bits - cap_height` before `verify_merkle_proof_to_cap`.
   - The release VK's cap height (the first u64) is checked equal to the canonical cap height before decode (`vk.rs:74-76`). The prover-side re-decode of a chain VK has no such pre-check. There, `1 << h` with h ≥ 64 wraps in release builds but does not pre-reserve, the reader stops at EOF, and the call is under `catch_unwind`. That path only runs for node-valid blocks whose VK already passed `verify_supplied_wrap`.
4. **Canonical form.** `decode_proof_canonical` and `decode_verifier_only_canonical` require byte-exact re-encoding. This removes trailing bytes, `v+p` limb aliases and the `1 << h` wraparound, because re-encoding writes `log2(len)`.
5. **Shape validation before acceptance.**
   - `VerifierCircuitData::verify` → `plonk::verifier::verify`, which calls `validate_proof_with_pis_shape` first (caps, all opening widths, PI count `== common.num_public_inputs`).
   - `verify_fri_proof` calls `validate_fri_proof_shape` (cap heights, initial-tree leaf widths, Merkle lengths, step count and arity, final-poly length).
   - No `specie-fold` path calls `verify_with_challenges` directly.
   - `check_cyclic_proof_verifier_data` runs before `verify` in `verify_aggregate_impl`. Its `from_slice` over short PIs returns Err or panics, and either way it is inside the same `catch_unwind` → rc 4.
6. **Panic containment.**
   - VK decode, aggregate decode, cyclic check plus verify, and every release decode and verify each have their own `catch_unwind` (`abi.rs:115-133`, `vk.rs:78-90`, `encoding.rs:65-69`). The whole release ABI body is wrapped too (`abi.rs:687, 743`).
   - No Cargo profile sets `panic = "abort"`, and `cmake/Rust.cmake` builds `--release` with default unwind.
   - Positive rc and verdict codes are block rejects; negative codes are local faults. Rust code outside the catches (`check_release_amount`, `chain_id_12`, `batch_statement_digest`, PI equality loops after `pis.len()` is validated) has no reachable index panic.
7. **Same shape in-circuit.** The fold's in-circuit release verifier is built over `self.burn_common = canonical_batch_burn_common()` (`fold_core.rs:285`). The node refuses to start unless the circuit-built common's SHA-256 and D_release equal the pins. So native and recursive verification fix one shape (but see the known rebake note).

**Failure-mode cross-check:**
- Degree or count from the proof: no.
- Debug-only shape check or `zip_eq`: none in these paths. `ensure!` is a release-mode check.
- Shape validated on only one path: no, every path uses `verify()`.
- Platform-dependent cast: `read_usize` does `u64 as usize`, and the build is 64-bit only. The cap-height wrap is neutralised by step 4.

**Gaps:** none.

### B — Configuration independence
**Claim.** On mainnet and testnet, no command-line flag, environment variable, optional gate or enabled or disabled subsystem changes the verdict (accept, reject, or the local-fault/park classes) or the post-state of a block.

1. **Consensus parameters come from `ChainParamsFor(net)` only.** No flag writes `ConsensusParams`. `SPECIE_FEE_TEST_NODE` is a test-target compile definition (`node/test/CMakeLists.txt:13`) that refuses non-regtest (`init.cpp:247-253`). The base-fee target used by `RequiredBaseFee` is the constant `TARGET_PAYLOAD_BYTES` on production builds (`node_context.cpp:191-194`).
2. **Flags that could change a verdict are forced:**
   - `-aggproof=0` → InitError (`init.cpp:355`).
   - `-provefri≠0` → InitError (`:365`).
   - `-provemock`/`-verifymock` → regtest-only (`EnableMockVerifier`).
   - A fold-less build → InitError.
   - On value-bearing networks `want_verify` is true, so `SelectAndAssertReleaseFriMode(0)`, `CheckReleaseProfilePin` and `CheckFoldVkDigest` always run, and `MakeFoldReleaseVerifier()` is always installed in-process, even with `-prove`.
   - `m_require_release_verify = !regtest`, and startup fails without a verifier (`node_context.cpp:476-484`).
   - `SPECIE_FOLD_PROD` matters only if the FRI override is unset, and the node always sets it before any verify.
3. **Optional gates:**
   - The weak-subjectivity gate is installed only if `nAnchorFloorHeight > 0`, a shipped parameter that is 0 today. It returns INVALID only at that height on a root mismatch (`node_context.cpp:719-765`; `chainstate_manager.cpp:778`). It is uniform across nodes of a release.
   - The persisted finality floor and the `-btcanchor*` SPV checkpoint restrict reorgs only, which is fork choice and out of scope.
   - The coverage gate returns `ABORT_UNCOVERED` (halt, not invalid).
4. **Subsystems.**
   - `BridgeState` is always constructed (`node_context.cpp:206`), so the `!m_bridge` → `RELEASE_VERIFY_UNAVAILABLE` branch (`block_commit.cpp:148`) and the null-registry argument to the ledger gate are unreachable in production.
   - The serving flags (`-servemembership`, `-servehistory`, `-lightserve`), the mempool flags and `-minreleasebatchfee` are policy only.
   - `-checkblockindex` and `-checkstatedb` are fsck only.
5. **`-prove` daemon mode.** The aggregate verifier becomes `VerifierClient` → `specie-proverd`, which runs the same `specie_verify_aggregate` under its own VK. The node checks that VK against the pinned one on every connect and reconnect (`CheckVerifyVk`, `prover_client.cpp:404, 618`). Remaining difference: `Verify` maps daemon rc 1 and all op errors to `VERIFIER_UNAVAILABLE`, whereas in-process rc 1 is Invalid, and it ignores `rules_version`. **Already filed** as `daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs`; not re-filed. The daemon can be replaced through `SPECIE_PROVERD`. That is operator-chosen code, covered by unticked item 204 ("Loaded verifier code is the designated build").
6. **Environment variables read in production** (`SPECIE_FOLD_*` caches and debug, `SPECIE_GPU_MERKLE`, which only matters with the non-default `gpu` feature, `SPECIE_PROVERD*`, `SPECIE_RELEASE_PROFILE`, `FOLD_BUILD_WHY`, `SPECIE_FOLD_DUMP3`, `SPECIE_CHECKSTATEDB`): diagnostics, caching, proving or daemon location. None selects a rule.

**Gaps:** none new.

### C — Host independence
**Claim.** For any block, the consensus values and verdict the node computes natively, including inside the Rust verifier library it links, are identical on every supported host: x86_64 baseline, avx2 and avx512 builds or CPUs; aarch64; and platform widths and byte order.

1. **C++ hashing.**
   - BLAKE3 is built from `blake3.c`, `blake3_dispatch.c` and `blake3_portable.c` with `BLAKE3_NO_SSE2/SSE41/AVX2/AVX512` and `BLAKE3_USE_NEON=0` (`node/CMakeLists.txt:8-17`). This overrides the aarch64 NEON auto-enable (`blake3_impl.h:61-72`), so one code path runs everywhere.
   - SHA-256 (`payloadRoot`, MMR) is `picosha2`. Its `word_t` is `unsigned long`, but every sum and rotate is masked to 32 bits (`picosha2.h:73-136`), the `ch`/`maj` inputs are already masked, and the length counter is four 16-bit digits. Same result for 32-bit and 64-bit `long`.
   - `specie_consensus` defines `DISABLE_OPTIMIZED_SHA256`. Bitcoin-shell SHA-256 is used for anchoring, which is out of scope.
2. **C++ arithmetic and encoding.**
   - A grep over `node/consensus`, `src/{ledger,tx,chainstate,consensus,node}` finds no intrinsics, `__builtin_cpu`, byte-order macros or `reinterpret_cast` of integers. The only `long` is an `fseek` offset.
   - Codecs use explicit-shift LE (`ReadLE32`/`WriteLE32`, `state_engine.hpp`).
   - The `unordered_map`/`unordered_set` containers (`MemBackend`, the LRU index, `m_nullifier_keys`) are used for lookup and membership. The one key enumeration (`bkeys`) feeds counts and storage, not a root.
3. **Rust verifier: scalar paths.** The aggregate and release verifiers use plonky2's scalar KoalaBear Poseidon2 (`permute_mut` on arrays) and scalar Monty-31 arithmetic. In `koala-bear`/`monty-31`, `target_feature` cfgs select only the `Packing` type (`monty_31.rs:216-241`). No floating point appears on verify paths.
4. **Rust verifier: packed paths are pinned.**
   - `batch_release_preproc_commitment()` (D_release) runs a Plonky3 PCS commit: a DFT plus a Merkle MMCS over packed fields, compiled per CPU profile.
   - `build_canonical_batch_burn_common()` builds a plonky2 circuit.
   - Both are compared at startup with generated pins (`CheckReleaseProfilePin`, `release_verifier.hpp:81`), and a mismatch is an InitError. The value used at run time is the same `OnceLock`.
   - The aggregate VK is embedded bytes checked by digest.

   So a packed-versus-scalar divergence fails closed (liveness) rather than splitting verdicts. The GPU Merkle path needs the non-default `gpu` feature, which no node build enables (`Rust.cmake` passes only `simd-avx512`).
5. **Daemon profile selection** (`proverd_profile.hpp`). It picks a per-CPU daemon build. Profiles differ only in compile-time packing, and verify paths are scalar plus pinned constants. A CPU that cannot run the selected profile gets SIGILL, which is liveness.
6. **Rust BLAKE3 on the verify path: gap.** `verify_aggregate_impl` recomputes `tip_id = hdr.pow_hash()` with the crates.io `blake3` crate under `features=["pure"]`. `pure` removes C and asm but, as I understand it, keeps the Rust-intrinsic SSE2/SSE4.1/AVX2 backends with runtime detection on x86_64. I could not confirm this from source, which is not fetched. The in-tree comment ("portable Rust backend … byte-identical") is therefore inaccurate, and host independence of rc 5 rests on upstream SIMD equivalence, which no in-tree gate tests across profiles. The earlier run's step "fold uses blake3 pure ⇒ portable" does not hold as stated. **Filed Info.**
7. **Platform widths.** The fold build is restricted to x86_64 and aarch64 (`with-cpu-profile.sh`), and value-bearing networks require the fold build. `usize` is therefore 64-bit and byte order is little-endian wherever a verdict is produced.

### D — Soundness premises are discharged by production
**Claim.** For every block the production node accepts on a value-bearing network, each field of `NativeChecks Q H … ctx hdr body` (`BlockComposition.lean:326-363`) holds. Each field must be enforced by a production check on the same values: the header fields, the decoded body and the authenticated parent context. A field merely implied elsewhere does not count. The node has no proof-only acceptance path: a grep for assume-valid, fast-sync or skip-validation finds none.

| Premise | Production check (same values) | Verdict |
|---|---|---|
| `height`, `prev` | Index-derived height; `hashPrevBlock` lookup | holds |
| `version` | `validation.cpp:26,35`: `nVersion == BLOCK_FORMAT_VERSION`, `rulesVersion == RULES_VERSION` (exact; Lean `ACCEPTED_RULES=[1]` in `ConcreteBlock`) | holds (native is at least as strong) |
| `pow` | context-free BLAKE3 PoW check, `hashPow <= target(nBits)` | holds (abstract `PoWValid`) |
| `difficulty` | `GetNextWorkRequired`: `parent < nASERTAnchorHeight(=1)` → powLimit; otherwise ASERT from the height-1 anchor (`consensus_graft.cpp:65-85`). Lean: `h<2 → MAX_TARGET_NBITS`, else `asertNbits(anchor.nTime, parent.nTime, parent.height)` | holds on main/test. **Not on regtest** (native powLimit at every height), which is non-value-bearing |
| `time` | `GetMedianTimePast` over ≤11 blocks from the parent, sorted, `[n/2]`; `nTime > MTP` | holds (same median, sub-leaf) |
| `parses` | `DeserializeBlockBody` | holds for the parsed grammar; decoder-scope gap already filed (`formal-body-decoder-correspondence-…`) |
| `payload` | payloadRoot recomputed at submit and connect | holds |
| `size` | `MAX_PAYLOAD` at SubmitBlock only | **already filed** (`rule-bodysize-enforced-only-at-submit-gate-not-at-connect`) |
| `capacity` | `DeriveV9Transition` → `BlockCapacityClass(shape, n_cb, matured.size(), n_rel) != 0` (`node_context.cpp:3293`) on submit, pending and admission. Same seven counts as Lean `blockCapacityLoad`. The SubmitBlock structural pre-gate passes `matured=0` (weaker), but the transition gate covers it | holds |
| `ring_root`, `execution_root` | `DeriveV9Transition` plus header compare (INVALID at submit, Mismatch/LIE at pending and admission; never connected) | holds |
| `release_height` | `PrescreenBody`: `height <= AGG_LAG` → reject (exact complement) | holds |
| `bridge_ops` | `BridgeOpsWithinCeiling`: releases plus lock and register txs `≤ MAX_BRIDGE_PROOFS=32` (equal to Lean `BridgeShape.MAX_BRIDGE_PROOFS=32`; Lean filters ops ≥ 3 = lock, release, register) | holds |
| `release_amounts` | Rust screen `check_release_amount` before verify (AmountRange, AmountLimitExceeded, BelowFloor), and C++ `CheckRelease`. `net` is derived from the wire gross by `release_fee(h, gross)` | holds |
| `tx_nonempty` | `validate_inner`: `inputs.empty()` → MalformedNoInputs (every version); `validate`: v1 `outputs.empty()` → MalformedNoOutputs | holds |
| `wire_sig` | `VerifyBlockBodySignatures(bb, network_id, height)` at submit and connect | holds (abstract `SigVerify`; digest agreement is a ticked sibling) |
| `head_rules` | `PrescreenBody`: `expiry==0 \|\| h > expiry` → reject. `ReadTxFrom`: `fee_max, expiry ≤ A_MAX` for every version (`transaction.cpp:258-262`). `validate_inner`: `realized(base_fee, vsize(version,…)) + sec_fee(h, Σin) ≤ fee_max`, with `base_fee` = header `baseFee`, which is checked equal to `RequiredBaseFee(parent)` on submit, pending and admission (`node_context.cpp:2907, 3868, 3930`) | holds |
| `lock_chain` | The mint commitment is derived natively from wire fields, and Words are canonical at decode | holds by construction |
| `lock_amount` | `a_lock ∈ [MIN_LOCK_AMOUNT, A_MAX]`, with `MIN_LOCK > FLOOR` | holds (native is stronger) |
| `register_chain` | `chain_id` derived from parameters (single source) | holds by construction |

**Gaps:** `size` (already filed). Regtest `difficulty` (out of scope, noted).

## Issues filed
- `/workspace/audits/native-circuit/issues/plausible/fold-blake3-pure-feature-keeps-runtime-simd-dispatch-on-verify-path.md` (Info, C)

Referenced, not re-filed: `daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs` (B), `rule-bodysize-enforced-only-at-submit-gate-not-at-connect` (D), `formal-body-decoder-correspondence-targets-legacy-net-release-decoder` (D).

## Unanchored findings
- None.

## Out-of-batch findings / out-of-scope observations (not filed)
- Known pending rebake, recorded once: the checked-in fold VKs, `verifier-profile.json` and derived fixtures predate the 23/59/62 recursion-profile raise. A's step 7 (native and in-circuit release common tie) and C's step 4 (pins) both depend on those pins being regenerated. Until then the startup pin checks would fail closed rather than diverge.
- Regtest: native difficulty is powLimit at every height, so the Lean `difficulty` premise is not discharged for regtest blocks at height ≥ 2. Regtest also skips release verification without `-prove`/`-aggproof`. Both are non-value-bearing.
- `SubmitBlock`'s structural capacity pre-gate (`node_context.cpp:2869`) passes `n_matured = 0`. It is weaker than the transition gate that follows, which is harmless because the transition gate also runs before INVALID or accept. Ordering note only.

## Notes (unlabelled items, not ticked)
- The sibling "Native and recursive proof-shape agreement" (line 105) is largely argued by A's step 7. The release side takes its shape from the pinned common, not from the proof, so the line-105 wording ("native release verifier, which reads degree bits … from the proof") may be stale. Suggest a dedicated re-dispatch to confirm against `release-common.bin` once the rebake lands.
- "Loaded verifier code is the designated build" (line 204) is the remaining hole in B's daemon mode (`SPECIE_PROVERD` path override; the VK is checked, the code is not).

## Items to add to enumeration lists (proposals only)
- **To `security-properties.md`**:
  - Under Host independence: `Verify-side hashes recomputed inside the linked verifier (BLAKE3 header id, Poseidon2) use a host-independent backend or are tested equal across every shipped CPU profile`.
  - Under Host independence: `Verifier constants derived at runtime with packed arithmetic (D_release, circuit-built common) are compared with pins before first use, failing closed`.
- **To `failure-modes.md`**:
  - `Crate feature named or commented as "portable" (blake3 "pure") still performs runtime SIMD dispatch, so host independence assumed from the comment does not hold`.
  - `Verify-path counts (PI length, Merkle sibling count) read from the stream and used before the shape check, if a future reader patch pre-reserves on them`.
- **To `code-locations.md`**:
  - `prover/fold/vendor/plonky2_goldibear/plonky2/src/fri/validate_shape.rs`.
  - `prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/validate_shape.rs`.
  - `prover/fold/specie-fold/src/pipeline.rs:canonical_batch_burn_common, batch_release_preproc_commitment`.
  - `node/src/consensus/fold/prover_client.cpp:CheckVerifyVk, RequestResilient`.
  - `node/src/chainstate/chain.h:GetMedianTimePast`.
  - `node/consensus/vendor/picosha2.h`.
  - `node/third_party/blake3/blake3_impl.h` (NEON auto-enable).
  - `prover/fold/specie-fold/Cargo.toml` (blake3 `pure`).
- **To `spec-statements.md`**: none.

## Missing from targets
- crates.io `blake3` 1.8.5 source (`build.rs`, `src/platform.rs`). I needed it to confirm that `features=["pure"]` keeps the Rust SSE2/SSE4.1/AVX2 runtime dispatch on x86_64 (issue above). It is already listed in `missing.md` under crates.io dependencies.
- No toolchain, so I could not run the following, which would settle residuals: (a) a crafted aggregate with `pi_len = 2^40` and a 255-sibling Merkle proof, expecting rc 3 or 4 without excessive allocation; (b) the header-id KAT run under `qemu-x86_64 -cpu qemu64` and on AVX2 and AVX-512 hosts; (c) a node startup with a mutated `release-common.bin`, expecting the InitError.

## Ambiguities / uncertainties
- C: severity of the BLAKE3 item depends on the upstream crate's behaviour, which I could not read here. If `pure` turns out to disable the Rust SIMD backends, the issue reduces to a no-op and can be invalidated.
- D: "on the same values" was read as the header fields, the decoded body and the parent-derived context. The `ValidParent` premises (`base_fee`, `parent_*`) are outside `NativeChecks`. I checked `base_fee` incidentally (it holds) but did not argue `ValidParent` in full.
