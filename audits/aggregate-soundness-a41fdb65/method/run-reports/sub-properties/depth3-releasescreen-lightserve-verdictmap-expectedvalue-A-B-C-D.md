# Sub-property Audit Run: release screen, light serving, verdict mapping, native expected-value fidelity

**Batch**: `security-properties.md` → Verifier input handling and node acceptance → External aggregate verifier binding → l.142 (Release screen and release verifier), l.143 (Light-serving verification), l.144 (Verifier verdict mapping), l.145 (Native expected-value fidelity).

Static reading only. The container has no compilers, cargo, CMake or network. Every risk left open names the test or fault injection that would settle it.

Known and pending (operator), recorded once: the checked-in fold VKs, `docs/spec/verifier-profile.json`, `release-common.bin` and the derived fixtures predate the 23/59/62 recursion-profile raise. I did no work on that mismatch. The arguments below are about code paths, whichever bytes end up pinned.

## Items audited

- A (Release screen and release verifier — the native release screen (C-ABI and daemon pre-check) applies proof verification, VK commitment, PI count, D_release suffix and statement equalities, with consistent verdicts across entry points): **two gaps, both filed Info.** The check set closes for the only C-ABI entry, `specie_accept_batch_release_stateless` → `screen::accept_batch_release_inner` → `vk::verify_batch_burn_wrap`. That entry is reached through one wrapper (`FoldReleaseVerifier`) from connect, admission phase B and the RPC dry run, so all three share one check set and one process FRI mode. Gap 1: the "daemon pre-check" entry point does not exist. `OP_SCREEN_RELEASE` has no handler, and the documented `specie_screen_release_stateless` export is absent. Gap 2: the startup pin check hashes the circuit-built common, while the screen verifies under the embedded `release-common.bin` bytes. Their equality holds only transitively, through a configure-time check on the source tree.
- B (Light-serving verification — light-serve paths only serve or attest aggregates and receipts that passed full verification on the current active chain): **gap, already filed; not re-filed.** `/light/aggregate` → `getaggregatebytes` → `ActiveAggregateBytes`/`HeldAggregateForBlockHex`, and P2P `GETAGGTIP` → `ActiveAggregate`, select bytes by store presence, not by a verified flag or re-verification. This is the known issue `issues/plausible/aggregate-serving-selects-by-store-presence-not-verification.md`. The receipt path (`gethistoryproof`) re-verifies the aggregate and receipt in full when it serves against a stored aggregate (`VerifyHistoryReceiptForTip` → `specie_verify_history_receipt`), and labels the other case `agg_available=false` without claiming verification. That half closes.
- C (Verifier verdict mapping — every verifier return code is mapped so that no error, unavailable or unrecognised status is treated as acceptance): **argument closes.** Every producer of a verdict code (Rust ABI, daemon IPC, C++ wrappers) and every consumer (six aggregate-verify sites, P2P classification, three release-verify sites, the receipt sites) was enumerated. In each case acceptance is `rc == 0` exactly. Negative, unavailable, out-of-range and panic codes all lead to non-acceptance. No issue filed.
- D (Native expected-value fidelity — the node-side computations producing the values compared against the aggregate (compact-target decode, block and cumulative work, header identifier, genesis roots and identifier) are the designated implementations in every translation unit and process that performs the comparison, with no shadowing copy of the same type or function linked into the binary): **the argument closes for today's comparison path, but the "no shadowing copy" clause fails.** `specied` links two global `CBlockIndex` and two global `CBlockHeader` class definitions (Specie and Bitcoin-shell layouts), plus two strong `CBlockHeader::GetHash` definitions in its archives. A live shell unit (`validationinterface.cpp`) operates on Specie objects through the Bitcoin types. Every value the comparison uses resolves to the single Specie definition, but only by layout coincidence and link-error behaviour. Filed Info.

## Items deferred

- None.

## Items skipped

- None.

## Sub-leaves identified

- Inside A: `Single C-ABI screen entry and shared wrapper` (connect, admission and RPC dry run all reach `specie_accept_batch_release_stateless` through `FoldReleaseVerifier`). Closes.
- Inside A: `Prover-side self-certifying screen equivalence` (`accept_batch_release_self_cert` reads the VK commitment and burn contract from the parameter words and relies on `chain_id_12(param_words) == chain_id` instead of comparing with registration words). Closes as a prover-side refusal. It never feeds node acceptance.
- Inside A: `Documented entry-point existence` (daemon `OP_SCREEN_RELEASE`, `specie_screen_release_stateless`). Fails. Filed.
- Inside A: `Screen-common instance identity` (the common the screen verifies under is the one checked against the pin). Holds only transitively, through configure-time plus startup checks on different instances. Filed.
- Inside B: `Aggregate serving selection` (verified-only, active-chain). Fails. Known issue.
- Inside B: `Receipt serving verification` (served receipt verified against a fully verified aggregate at its tip, or labelled unverified). Closes.
- Inside C: `Aggregate rc producers` (ABI 0..5, wrapper 1/2/-1, daemon IPC split) and `consumer polarity`. Closes.
- Inside C: `Release rc producers` (ABI -1/-2/-3, 0..9; wrapper -1/1; Null -100) and `consumer polarity`. Closes.
- Inside C: `Cross-domain code collisions` (`AGG_ALREADY_HELD = -3`, ABI panic `-3`, `HISTORY_VK_UNAVAILABLE = -3`, ABI `2` = VK decode = node `VK_UNAVAILABLE`). No collision reaches a consumer of the other domain. Closes.
- Inside D: `Single definition per expected-value function` (`GetBitsProof`, `SetCompact`, `PowHash`/`GetHash`, `RGenesisStateRootBytes`, `R_GENESIS_HEX`, `GetAncestor`, `CumWorkBE`). Closes, with one caveat: `GetHash` has two strong definitions in the archives, and the link succeeds only if one of them is loaded.
- Inside D: `Single type definition per comparison-path type` (`CBlockIndex`, `CBlockHeader`). Fails. Filed.
- Inside D: `Cross-process comparison fidelity` (daemon `OP_VERIFY` uses the same crate code over node-supplied expected values; CPU profiles differ only in packed Poseidon2 for the STARK MMCS, not in the scalar width-24 header hash). Closes.

## Context loaded

- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (first sections), SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; `security-properties.md` in full; `missing.md`.
- code-locations: the `node/src/consensus/fold` section (l.5-126); chain/pow/block entries (l.360-410); light-serve, node_rpc and release admission (l.660-705); build (l.705-724, including `CBlockIndex` under shared guard at l.402 and l.721).
- spec-statements: `#release-height-eligibility` (l.79-81); the release-verify placement and rc tables (l.813-841); `#phs-acquiring-not-served` and I8/I18/I20 (l.565-581); `acceptance_scope` (l.475).
- failure-modes: l.268-283 (native release verification paths); l.378-416 (verdict mapping, external verifier check set, light-serve, copies, shadowed definitions); l.241-253 (PoW/work and genesis duplicates).
- Prior runs and issues: `depth3-pienc-abilen-nodeinputs-daemon-A-B-C-D.md` (daemon polarity, node inputs); `depth4-advisory-releaseverify-grossamount-frontier-A-B-C-D.md` (in-circuit release binding, circuit-built common); `depth1-forkint-extbind-checkuse-gating-A-B-C-D.md` (ODR pointer to this item); issues `aggregate-serving-selects-by-store-presence-not-verification`, `release-screen-abi-runs-under-process-fri-mode-defaulting-to-dev`, `producer-stores-and-folds-on-unverified-aggregates`, `fold-nbits-decode-omits-max-target-bound`.
- Code read:
  - `prover/fold/specie-fold/src/abi.rs` (all exports), `screen.rs` (all), `vk.rs` 1-290, `server.rs` 1-430, `pipeline.rs` 555-580 and 1110-1151, `fold_core.rs` 760-800, `prove.rs` 840-890.
  - `node/src/consensus/fold/{aggregate_verifier.hpp, aggregate_verifier_fold.cpp, release_verifier.hpp, release_verifier_fold.cpp, history_receipt_verifier.hpp (80-130), history_receipt_verifier_fold.cpp, prover_client.cpp (686-870)}`.
  - `node/src/node/node_context.cpp` (540-575, 770-800, 2335-2360, 2690-2760, 2990-3010, 4195-4700, 5185-5335); `init.cpp` 355-560.
  - `node/src/chainstate/bridge_state.cpp` 580-760; `mempool/release_admission.cpp` 405-445, 744-870; `p2p/net_processing.cpp` 3355-3440.
  - `node/src/rpc/light_serve.cpp` (all); `node_rpc.cpp` 360-470, 3311-3520.
  - `node/src/chainstate/{chain.h, chain.cpp 100-135, block.hpp 28-140, block_manager.cpp 30-60, pow.cpp 85-175}`; `bitcoin_shell/{chain.h 85-160, primitives/block.h, primitives/block.cpp, arith_uint256.cpp 175-215, validationinterface.cpp (CBlockIndex uses), rpc/util.cpp 1445-1460, kernel/chainparams.cpp (class list)}`.
  - `node/CMakeLists.txt` (all library and target include orders); `cmake/BitcoinShell.cmake`; `cmake/Rust.cmake`; `cmake/GeneratedHeaders.cmake` 15-101; `cmake/gen_release_profile_pin.py`; `cmake/with-cpu-profile.sh`; `prover/fold/Cargo.lock` (duplicates); `prover/validity/src/{poseidon2.rs 155-185, config.rs 35-65}`; `docs/security/bridge-in-trust-record.md` 70-100; `docs/spec/verifier-profile/README.md`.

## Argument summary

### A. Release screen and release verifier

**Claim (strongest reading).** For every entry point that screens a bridge-in release batch on behalf of a node (the C ABI and any daemon or relay pre-check), and in every FRI/profile mode the process can be in, the screen returns `Foldable` only if all of the following hold:
- (i) the batch proof verifies under the frozen, pinned release common data;
- (ii) the supplied verifier-only data is canonical and its field commitment equals the registered `RELEASE_VK_COMMIT`;
- (iii) the proof has exactly 57 PIs;
- (iv) PIs [49..57) equal D_release;
- (v) chain id, anchor (live registry anchor), burn contract, batch digest (over gross, dest and nf, under the height's signing domain) and count equal the node's values;
- (vi) every entry point returns the same verdict for the same input.

Adversary: a release submitter who controls the proof, VK, parameter words and records.

**Positive argument.**
1. *Entry points.* The only exported screen is `specie_accept_batch_release_stateless` (`abi.rs:672-739`). The node reaches it through one class, `FoldReleaseVerifier::VerifyBatch` (`release_verifier_fold.cpp:19-48`), from three call sites: connect (`bridge_state.cpp:683`, with `height` = block height), admission phase B (`release_admission.cpp:428`, snapshot height + 1, re-verified at connect) and the RPC dry run (`node_context.cpp:2722`). The connect site re-runs on the block's actual placed records, so admission's snapshot height cannot leak into acceptance. The prover-side self-certifying entry (`fold_core.rs:787`, `prove.rs:863`) shares `accept_batch_release_inner` and only refuses to fold.
2. *Input framing.* The ABI checks `releases_len == 4 + 156·n`, `1 ≤ n ≤ MAX_BRIDGE_PROOFS`, and canonicity of every Word: reg words → -2, records → -2, parameter words via `parse_release_param_words` → -2. The wrapper checks fixed sizes (48 B, 5·48 B). Connect also pre-checks canonicity (`bridge_state.cpp:654-668`).
3. *Cheap screens* (`screen.rs:96-139`). `b_cnt == n`; `check_release_amount(height, gross)` for each record; one chain id per batch; `param_words[RELEASE_VK_COMMIT] == reg_vk_commit` and `param_words[BURN_CONTRACT] == reg_burn_contract` (the stateless path); config word = envelope v1 with zero tail; `chain_id_12(param_words) == chain_id`.
4. *Proof parse.* `deserialize_wrap_proof` limits the size to 512 KiB and uses `encoding::decode_proof_canonical` against the canonical common, so the PI count is read from the common.
5. *Proof and VK* (`vk.rs:64-89, 170-224`). `verify_supplied_wrap` checks cap height, canonical verifier-only bytes (decode then re-encode), `verifier_only_commit_field(vo) == param_words[RELEASE_VK_COMMIT]` (equal to the registered commit in the stateless path), then `vd.verify(proof)` with common = canonical. The whole step is panic-contained and returns false on panic. Then `pis.len() == BATCH_WRAP_NUM_PIS` (57), the D_release suffix equals `batch_release_preproc_commitment()`, `eq(CHAIN)`, `eq(ANCHOR, reg_anchor)`, `eq(BURN, reg_burn)`, `eq(DIGEST, batch_statement_digest(items, network.domain_limbs(height)))` and `count == n`. Each comparison is anchored to an authoritative source: registration words and live anchor from `BridgeState` (`RegWordsFor`/`AnchorFor`), height from the block, network from `SigningNetworkId()`, D_release pinned (step 7).
6. *FRI/profile mode.* `specied` calls `SelectAndAssertReleaseFriMode(prove_fri)` before installing the verifier (`init.cpp:428-432`). `prove_fri` is forced to 0 on value-bearing networks. The unset-mode fallback to dev is the known issue `release-screen-abi-runs-under-process-fri-mode-defaulting-to-dev` and is not re-filed.
7. *Pinning of common and D_release.* `CheckReleaseProfilePin` (`init.cpp:433-439`) compares the SHA-256 of `build_canonical_batch_burn_common()` and `batch_release_preproc_commitment()` with the compiled-in pin. D_release: the instance checked is the instance used. **Common: it is not.** The screen uses `canonical_batch_burn_common()`, i.e. the embedded `release-common.bin` (`pipeline.rs:1130-1145`), while the check hashes the circuit-built common (`abi.rs:771`). The link between them is the configure-time `gen_release_profile_pin.py` check that the tree's `release-common.bin` has the pinned SHA-256 (`GeneratedHeaders.cmake:80-101`). For a same-tree build that closes transitively. For `SPECIE_FOLD_PREBUILT` or a partial rebake it does not. **Gap → filed** `release-screen-startup-pin-hashes-a-different-common-than-the-screen-uses.md` (Info).
8. *Daemon and relay pre-check.* The daemon module doc lists SCREEN_RELEASE as a served op and defines `OP_SCREEN_RELEASE = 8`, but no arm handles it (generic `rc = 2`). No node client sends it. The trust record cites a `specie_screen_release_stateless` relay screen that does not exist. "Consistent verdicts across entry points" therefore holds vacuously for the daemon. **Gap → filed** `release-screen-documented-daemon-and-relay-entry-points-do-not-exist.md` (Info).

**Failure-mode cross-check** (l.274-283):
- Self-certification without registration comparison: the stateless path compares; the self-certifying path is prover-only.
- Supplied VK replacing common: no. The common is canonical; only verifier-only data is supplied, and it is commitment-bound.
- Height or signing domain mismatch: connect uses block height. Admission's snapshot height is not acceptance (known, l.277).
- Legacy functions reachable: `accept_release_stateless` and `verify_and_apply_wrap_release` are `pub` Rust but not exported to C and have no non-test callers. `verify_and_apply_wrap_release` uses a fixed `post_ramp_h`. It is dead in production; recorded as an out-of-batch observation.
- Envelope constants: the PI count is exact (57).
- Config word: v1 with zero tail.
- Ramp height: `block_prescreen.hpp:40` rejects releases at h ≤ AGG_LAG, and `bridge_state.cpp:608` skips verification only in that rejected case.
- Unavailable treated as success: only `RELEASE_VERIFIER_UNAVAILABLE` with `!require_verify`, and `require_verify = chain != REGTEST` (`node_context.cpp:477`). `!verifier && require_verify` → VerifierUnavailable (`bridge_state.cpp:625`).
- Registration words missing: `LocalStateMissing` (`:672-675`).

Negative evidence: `node/test/consensus/release_accept_kat_test.cpp` (nine pinned verdicts through the ABI). Missing: a test that the embedded common equals the circuit-built common in production mode, and a daemon op-8 test.

### B. Light-serving verification

**Claim.** Every response on a light-serve surface (the `/light/` HTTP allowlist, the RPCs it maps to, P2P `GETAGGTIP`, and `gethistoryproof` for receipts) that delivers an aggregate or receipt, or attests coverage, delivers only objects that passed full verification (pinned VK, node-derived inputs) against a block on the current active chain, re-checked across reorgs and concurrent store replacement.

**Positive argument and where it breaks.**
1. *The allowlist is the boundary* (`light_serve.cpp:126-189`). The reachable methods are `getblockcount`, `getbestblockhash`, `getblockhash`, `getblockheader`, `getblockheadersbytes`, `getaggregatebytes` and `getmembershipproof`. Only `getaggregatebytes` serves an aggregate.
2. `getaggregatebytes` (`node_rpc.cpp:391-437`) with no argument → `ActiveAggregateBytes` → `CoverageHeight()`, the highest active-chain height where `m_agg_store->Has` (store presence). With a hash → `HeldAggregateForBlockHex`, any known block on any branch, no verification. P2P `GETAGGTIP` → `ActiveAggregate`, the first stored entry walking down from the active tip. The store holds unverified producer output (`CommitAggregate`) and entries that failed re-verification at restart. **This step fails.** It is the known issue `aggregate-serving-selects-by-store-presence-not-verification.md`, which names exactly these call sites. Not re-filed.
3. *Reorg and concurrency.* `ActiveAggregateBytes` chooses the block under `cs_main` and reads the bytes after releasing it. The store is hash-keyed, so the bytes belong to the named block, but that block may have left the active chain by the time of the reply (spec I20). `CoverageHeight`'s memo is keyed on (tip hash, store epoch). Epoch bumps on write, erase and commit, so it is not stale. These are timing variants of the same known gap.
4. *Receipts* (`node_rpc.cpp:3311-3433`). The default tip is `LatestAggregateTip`, which re-verifies each stored candidate with `VerifyAggregateWithInputs == 0` before choosing it (`node_context.cpp:5197-5223`). With an explicit tip, `ServeProofAtTip` refuses a tip not on the archive's chain. When an aggregate is stored and a receipt verifier is installed (the case outside mock builds), `VerifyHistoryReceiptForTip` re-derives inputs under `cs_main` and calls `specie_verify_history_receipt`, which runs the full `verify_aggregate_impl` and then the receipt check. The RPC throws on `vrc != 0`. When no aggregate is stored, the receipt is served with `agg_available=false`, and the help text says this is not a verification verdict. That half closes.
5. *Membership.* `getmembershipproof` serves a proof plus `blockhash` and tells clients to verify the aggregate themselves. It attests nothing about an aggregate. The follower height and `BlockHashAtHeightHex` are read without a common lock, which can mislabel the proof during a reorg; a verifying client then fails closed. Out-of-batch observation.

### C. Verifier verdict mapping

**Claim.** For every verifier of untrusted proofs, each possible return value, including negative, "unavailable", out-of-range, transport failure and caught or uncaught panics, is mapped so that only a genuine success leads to acceptance, storage as verified, coverage, relay as verified, or serving as verified.

**Producers.**
- `specie_verify_aggregate` (`abi.rs:62-91`) returns 0 only on `Ok`. Errors are 1 (null/empty), 2 (VK decode, panic-caught), 3 (aggregate decode, panic-caught), 4 (cyclic-VD or proof verify failure, or panic) and 5 (PI mismatch, unknown network, short PIs, non-canonical tip header). Code outside `catch_unwind` (header deserialize/hash, PI comparisons) can only abort the process across `extern "C"`. It cannot return 0.
- `FoldVerifier` adds 1 (`MALFORMED_INPUT`, sizes) and 2 (`VK_UNAVAILABLE`, no pin).
- Daemon `verify_frame` (`server.rs:55-60`) puts {0,3,4,5} in the data field with op status 0 and returns other codes as op status. `ProverClient::Verify` (`prover_client.cpp:736-803`) maps not-ok, transport failure, op status ≠ 0, data length ≠ 4 and a verdict outside 0..5 to `VERIFIER_UNAVAILABLE` (-1). This matches the `depth3-pienc` run.
- `NullVerifier` returns -1.
- Release: the ABI returns -1/-2/-3 (local), 0..9 (verdicts; `code()` is a bijection with 0 ⇔ `Foldable`, see `screen.rs:50-85`). The wrapper adds -1 and 1. Null returns -100.
- Receipts: `CheckHistoryReceipt` returns 1/8 pre-checks or the ABI code, and writes `out_id32` only on 0. The ABI returns 7/8/9 or 9 on panic.

**Consumers** (each checked for `== 0` acceptance):
- `AggproofVerdict` (`node_context.cpp:4262-4286`, `rc == 0` → covered; `rc < 0 || rc == 2` → present, not covered) → `ClassifyAggCoverage`. `AggCovered` returns true only for Exempt or Covered. The coverage gate, mint path and submit path all use `AggCovered`/`AggproofAccept`.
- Restart restore (`:788`, `rc == 0`).
- `VerifyStoreAggImpl` (`:4538` re-adopt only on `rc == 0`; `:4572` store only on `rc == 0`).
- Producer `top_verified` (`== 0`). `LatestAggregateTip` (`== 0`).
- P2P AGGPROOF handler (`net_processing.cpp:3394-3430`): relay only on `rc == 0`. -3/-4 are node codes (`AGG_ALREADY_HELD`, `AGG_UNKNOWN_ANCESTOR`) and are never produced by a verifier, whose negatives are only -1. Positive codes other than 2 → Misbehaving.
- Release connect: `rc < 0` → VerifierUnavailable, except -100 when `!require_verify`, which is regtest only. `rc > 0` → BadReleaseProof. `rc == 0` → continue (`bridge_state.cpp:693-701`).
- Admission: `rc < 0` local fault, `rc > 0` reject, `rc == 0` proceed (`release_admission.cpp:765-793`).
- RPC dry run reports the code only.
- `gethistoryproof` requires `vrc == 0`.

**Failure-mode cross-check** (l.394-400):
- Unavailable as skip: only the regtest release case.
- Range overlap: ABI rc 2 (VK decode) = node `VK_UNAVAILABLE`. Deliberate and consistent, since the node supplies its own pinned VK, so a decode failure is a local config fault.
- Verdict in data field: handled.
- Unknown codes: the daemon range-checks. The C++ consumers test `== 0`, so any unknown code is non-acceptance.
- Typed enum default arm: `ReleaseScreenVerdict::code` is exhaustive. `WrapReleaseError` maps `_ → PiUnbound` (a reject).
- Sign polarity: a caught panic inside `verify_supplied_wrap` becomes `false` → `ProofOrVkRejected` (positive, so the submitter is penalised for a local panic). This direction is liveness only, not acceptance.

The argument closes.

### D. Native expected-value fidelity

**Claim.** The values the node passes into the aggregate comparison are header bytes, height, cumulative work (`nChainWork(A) − nChainWork(genesis)`), genesis root and genesis id. The ABI's own derivations from them are the tip id (Rust `pow_hash`), network and root(F_1). Each must be computed by the one designated implementation in every translation unit and process that participates, and the binary must contain no second definition of the same type or function that could be bound instead.

**Enumeration of definitions:**
- *Compact-target decode:* `arith_uint256::SetCompact`, one definition (`bitcoin_shell/arith_uint256.cpp:182`). Wrappers: `GetBitsProof` (`chainstate/chain.cpp:112`, the only definition, declared in both `chain.h` copies), `GetTargetFromBits`/`CheckProofOfWork` (`pow.cpp`), `TargetBeFromBits` (`node_context.cpp:142`, used for the history/MMR display target, not the comparison), `spv::GetBlockProof` (a different namespace, the Bitcoin anchor). The native decode admits e ∈ {33,34} with a small mantissa, which Def. nbits forbids. Unreachable on mainnet/testnet because powLimit = 2^232, and regtest has the ASERT-prescribed nBits check. Not filed.
- *Block/cumulative work:* `nChainWork` is written only in `BlockManager::AddToBlockIndex` (`block_manager.cpp:49-52`), which restart replay also reaches (`chain_persistence_graft.cpp:105,165`). It uses `GetBitsProof` and `base_uint` arithmetic (one definition). `CumWorkBE` is a single inline header.
- *Header identifier:* `CBlockHeader::GetHash` → `PowHash` (`chainstate/block.cpp:33`, `blake3_pow.cpp`). A **second strong `CBlockHeader::GetHash`** (Bitcoin double-SHA256) sits in `bitcoin_shell/primitives/block.cpp:14` in `libbitcoin_shell.a`. Only one can be linked (otherwise duplicate-symbol error), and Specie's `block.o` is always needed. Poseidon2 W24 is the header-only `node/consensus/poseidon2_w24.hpp` (one copy, internal linkage). BLAKE3 C is one copy. The Rust cdylib's BLAKE3 is local to the `.so`.
- *Genesis root/id:* `RGenesisStateRootBytes` (`genesis_roots.h`) from `R_GENESIS_HEX` (one C++ definition). The genesis id is `GetAncestor(0)->GetBlockHash()`. `GetAncestor` is out-of-line in `chainstate/chain.cpp` only (no shell `chain.cpp` is compiled). The Rust pins (`network_pins.rs`) are a separate-language copy, checked equal in the `depth3-pienc` run.
- *Types:* **two global `CBlockIndex`** (`chainstate/chain.h`, `bitcoin_shell/chain.h`, same guard `BITCOIN_CHAIN_H`, `nChainWork` at offset 40 vs 48) and **two global `CBlockHeader`** (292 B vs 80 B).

**Per-TU resolution.** I traced every CMake target's include order. All comparison-path units (`specie_node`, `specie_chainstate`, `specie_rpc`, `specie_net`, `specie_peerstack`, `specied`) see Specie's types first. Libraries without `node/src/chainstate` on their path include neither header. Inside `bitcoin_shell`, `validationinterface.cpp` (live: `peer_stack.cpp:106-117` calls it with Specie objects) and `kernel/chainparams.cpp`, `consensus/merkle.cpp` and `primitives/block.cpp` (linked only if referenced) see the Bitcoin types. Shared inlines that could be COMDAT-shadowed on the comparison path were checked:
- `GetBlockHash` has identical semantics at offset 0.
- `CBlockHeader()` default constructor: every field is reassigned in `GetBlockHeader()`, and `hashPrevBlock` sits at offset 4 in both layouts.
- `GetBlockHeader` and `SetNull` are not odr-used by any shell unit.

So today the comparison path computes from Specie definitions only. The guarantee is accidental. **Gap (the "no shadowing copy" clause) → filed** `specied-links-two-cblockindex-and-cblockheader-definitions.md` (Info).

**Process side.** In `-prove` mode the node's aggregate verifier is the daemon (`VerifierClient`). The daemon is a separately compiled binary, possibly built for another CPU profile (`simd-avx512`, `-Ctarget-cpu=x86-64-v4`). It receives the node's expected values over IPC and recomputes only the tip id, network and root(F_1) with the same crate code. `simd-avx512` changes only the packed width-16 Poseidon2 used by the inner STARK MMCS (`poseidon2.rs:167-177`, `config.rs:43-58`), not the scalar width-24 `hash_two_n12` used by `Header::pow_hash`. The fold `Cargo.lock` has one `blake3`, one `specie-prover` and one `p3-koala-bear`; the duplicated crates (rand, getrandom, itertools, syn, cpufeatures, rand_core) are not on the expected-value path. This closes. The daemon's verifier code identity is not checked by the node (only VK bytes are). That belongs to the reproducibility/designation siblings.

## Issues filed

- `/workspace/audits/aggregate-soundness/issues/plausible/release-screen-startup-pin-hashes-a-different-common-than-the-screen-uses.md` (Info; violates `.../external-aggregate-verifier-binding/release-screen-and-release-verifier`)
- `/workspace/audits/aggregate-soundness/issues/plausible/release-screen-documented-daemon-and-relay-entry-points-do-not-exist.md` (Info; same path)
- `/workspace/audits/aggregate-soundness/issues/plausible/specied-links-two-cblockindex-and-cblockheader-definitions.md` (Info; violates `.../external-aggregate-verifier-binding/native-expected-value-fidelity`)

Known, not re-filed: `aggregate-serving-selects-by-store-presence-not-verification.md` (B), `release-screen-abi-runs-under-process-fri-mode-defaulting-to-dev.md` (A, mode default), `producer-stores-and-folds-on-unverified-aggregates.md` (B/C context).

## Unanchored findings

- None.

## Out-of-batch findings

These are recorded here and not filed under this batch.
- `vk::verify_and_apply_wrap_release` (pub, Rust-only) applies releases at a fixed `post_ramp_h = AGG_LAG + 1` regardless of the real height. It has no non-test caller and is not exported, so there is no impact today. It is a legacy-function hazard (failure-mode l.278).
- A panic caught inside `verify_supplied_wrap` maps to `ProofOrVkRejected` (positive), so a local verifier fault penalises the submitter at admission (`rc == 4` → penalty 50). This is liveness and peer-scoring, not acceptance.
- `getmembershipproof` reads the follower's frontier and then `BlockHashAtHeightHex(height)` without a common lock. During a reorg it can label a proof for the old root with the new active block's hash. A verifying client fails closed. This is node-liveness or serving quality, not acceptance of a false aggregate.
- Shell `validationinterface.cpp` calls `CBlockHeader::GetHash` on a Bitcoin-typed `CBlock` that is actually Specie's, and it works only because the Specie definition is the one linked (only evaluated when the validation log category is on). It is included in the D issue.
- `AggproofVerdict` treats `rc == 1` (ABI null/empty or `MALFORMED_INPUT` from a node-side size bug) as provably bad and erases the stored aggregate. A node-side sizing bug would erase good aggregates. This is liveness.

## Missing from targets

- The `nightly-2026-10-08` cargo toolchain and a CMake/GCC build, needed for three checks that cannot run here: a production-mode unit test that `canonical_batch_burn_common()` equals `build_canonical_batch_burn_common()` byte for byte; a `-flto -Wodr` build of `specied` plus `nm` over `libbitcoin_shell.a` to confirm the duplicate `CBlockHeader::GetHash` and the ODR type mismatches; and a socket test sending op 8 to `specie-proverd`. This is an environment requirement, not a target dependency.
- The light-client code (already listed in `missing.md`), still needed to judge whether any consumer of `/light/aggregate` trusts the node's selection.

## Items to add to enumeration lists

- **To `security-properties.md`** (children of l.142 and l.145):
  - `Screen-common instance identity` — the common data the release screen verifies under is the instance checked against the pin at startup or load, not a separately built or embedded copy.
  - `Documented verifier entry-point existence` — every verifier entry point named by the spec, protocol docs or security record exists and runs the full check set, or is explicitly retired.
  - `Single type and symbol definition on the comparison path` — no two definitions of a block-index or header type, or of an out-of-line consensus function, are linked into a binary that performs aggregate comparisons.
- **To `failure-modes.md`**:
  - "Startup or load pin check computed over a rebuilt or alternate instance of a verifier artifact (common data, VK) while the verifier uses an embedded or cached copy that the check never reads."
  - "Library translation units compiled against an upstream definition of a shared type receive the fork's objects at run time (cross-definition calls through a shared interface such as validation signals)."
  - "Protocol opcode documented as served but with no handler, answered with a generic error a future caller may misread."
- **To `code-locations.md`**:
  - `prover/fold/specie-fold/src/pipeline.rs` `canonical_batch_burn_common()` / `build_canonical_batch_burn_common()` (l.1115-1151): the screen's common (embedded) vs the pin's common (circuit-built).
  - `cmake/gen_release_profile_pin.py` and `cmake/GeneratedHeaders.cmake` l.80-101: the configure-time link between `release-common.bin` and the pin.
  - `node/src/node/peer_stack.cpp` l.70-117: Specie objects passed into shell `ValidationSignals`.
  - `node/src/bitcoin_shell/primitives/block.cpp` (second `CBlockHeader::GetHash`) and `cmake/BitcoinShell.cmake` l.117-216 (shell sources and include path).
  - `prover/fold/specie-fold/src/server.rs` `OP_SCREEN_RELEASE` (l.44-45, unhandled).
- **To `spec-statements.md`**: `docs/security/bridge-in-trust-record.md` §3 return-code polarity table and the `specie_screen_release_stateless` sentence (l.72-85); `docs/spec/verifier-profile/README.md` "A verifier initializes production mode before its first verification and does not change it afterwards."

## Ambiguities / uncertainties

- The sub-property names a "daemon pre-check" as a release-screen entry point. I read it as a required entry point. If the intended design is that no daemon screen exists, the issue reduces to a documentation fix.
- Whether `kernel/chainparams.o`, `consensus/merkle.o` and `primitives/block.o` are actually pulled into `specied` depends on the archive order CMake emits and on which symbols are referenced. I could not run the link. The D argument does not depend on it: if `primitives/block.o` is pulled together with Specie's `block.o`, the link fails loudly.
- Whether production deployments use `SPECIE_FOLD_PREBUILT` (for example the reference `libspecie_fold.so` recorded in the verifier profile) decides whether issue 1's gap is reachable in practice. `check_verifier_binary.py` replays nine release cases against that binary, which is partial evidence.
