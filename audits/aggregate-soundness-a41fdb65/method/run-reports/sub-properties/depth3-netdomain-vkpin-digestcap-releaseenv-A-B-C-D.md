# Sub-property Audit Run: network/signing-domain binding, aggregate VK pin integrity, final digest/cap/PI-count check, release-envelope pinning

**Batch**:
- A: `security-properties.md#aggregate-statement-binding/chain-identity-and-genesis-pinning/network-id-derivation-from-genesis/network-and-signing-domain-binding` (l.92).
- B, C, D: `security-properties.md#verifier-designation-and-build-integrity/verifying-key-and-parameter-pinning/key-pin-enforcement-at-verification/{aggregate-vk-pin-integrity, final-digest-cap-and-pi-count-check, release-envelope-pinning}` (l.113-115).

A was read on its own. B, C and D share one context: the fold ABI, the vendored plonky2 verifier, the node key wrappers and the release screen.

This run used static reading only, with no compilers, cargo, CMake, Lean or network. Every risk left open names the test or mutation that would settle it. All paths are relative to `targets/specie/specie/`.

Known and pending (operator), recorded once and not worked on: the checked-in `conformance/{mainnet,regtest}/fold_vk.{bin,json}` predate the 23/59/62 recursion-profile raise, and so do `docs/spec/verifier-profile.json`, `release-common.bin` and the derived fixtures. `fold_vk.json` still shows `fri.num_queries = 57` and `outer_fri.num_query_rounds = 54`. The arguments below concern code paths and hold whichever bytes end up pinned. Where B depends on those bytes, I say so.

**Items audited**:
- A (Network and signing-domain binding): the argument closes. The block AIR takes `PI_NETWORK` and the fork id `FD_D` from the one row of the baked `production_pairs()` table that matches `(PI_NETWORK, PI_HEIGHT)`, on every row (`block_tx24.rs:4119-4176`). These values enter the digest structure word as limbs 8-11 (l.4112-4115). In the fold, `PI_NETWORK` is welded through the class selector to the fold's `network` (`canonicity.rs:1066-1072`). `network` is forced on every step to the genesis-table row selected by `id_initial` (`canonicity.rs:56-97`, called at l.1065). `PI_HEIGHT` is welded to the fold's canonical height (l.1112-1120). The native side compares `id_initial` with the node's genesis id, the network PI with `network_of_genesis(gid)`, and the height with the node's height (`abi.rs:149-176`). No issue filed.
- B (Aggregate VK pin integrity): the argument closes on value-bearing networks. The link from the compiled-in bytes to `conformance/*/fold_vk.bin` is enforced at configure time (`cmake/GeneratedHeaders.cmake:51-77`). `SHA-256(bytes) == fold_vk.json` digest is checked at startup by `CheckFoldVkDigest` (`init.cpp:441`), and the check is mandatory on value-bearing networks. The profile `aggregate.keys[].sha256` equals `SHA-256(fold_vk.bin)` through `check_release_profile.py` `visit()`, which runs in CI only. The daemon's key is hashed against the same pin on every verify-socket (re)connect (`prover_client.cpp:404, 618, 805-818`). Two residual fragilities were recorded and not filed (see Out-of-scope observations). Apart from those, the only mismatch is the known pending rebake.
- C (Final digest, cap and PI-count check): the argument closes for every acceptance entry point:
  - in-process `FoldVerifier`;
  - the history-receipt verifier;
  - the daemon verify socket.

  `verify_aggregate_impl` decodes the key from the pinned bytes. It then requires `check_cyclic_proof_verifier_data`, so the circuit digest and constants/sigmas cap carried in the PIs equal the pinned key's. It then requires `vk.verify`. That call enforces `pis.len() == vk.common.num_public_inputs` through `validate_proof_with_pis_shape`, and seeds Fiat-Shamir and the FRI cap list from the pinned `verifier_only`, not from proof data (`abi.rs:115-131`; vendor `plonk/verifier.rs:17-42`, `plonk/validate_shape.rs:9-27`, `recursion/cyclic_recursion.rs:27-58, 211-232`). The one known gap is the prover-side `FoldProver::verify`, which omits the VD check. It is already filed (`fold-prover-verify-api-omits-cyclic-vd-check`) and was not re-filed.
- D (Release-envelope pinning): the argument closes for the binding set:
  - Common data and FRI parameters come only from the embedded `release-common.bin` (`pipeline.rs:1130-1145`).
  - The supplied VK decodes to `VerifierOnlyCircuitData`, which is the cap plus digest only (vendor `util/serialization/mod.rs:973-990`). It must be canonical, and its claimed cap height must equal the frozen common's (`vk.rs:66-91`).
  - Its field commitment must equal the param word. The param word must equal the node's registered `vk_commit` (`screen.rs:117-124`, `bridge_state.cpp:671-690`, `release_admission.cpp:418-436`, `node_context.cpp:2722-2729`).
  - The cfg word must be envelope v1 with zero tail (`screen.rs:126-131`).

  The two residual gaps are already filed and were not re-filed: `release-screen-startup-pin-hashes-a-different-common-than-the-screen-uses` and `release-screen-abi-runs-under-process-fri-mode-defaulting-to-dev`.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Fork-pair row uniqueness at the authenticated height`. The selected `(net, h_i, f_i, next)` row satisfies `h_i ≤ hb < next`. `hb` is a 29-bit reconstruction equal to `PI_HEIGHT`. The slacks are 29-bit, with `2·2^29+1 < p` asserted at compile time. Per-network schedules strictly increase, by `fork_schedule_is_well_formed` and the Rust schedule test. So for a given network and height exactly one row qualifies, and every trace row must select it. **Closes.**
- Inside A: `Fork table provenance`. `fork_pair_table()` returns `production_pairs()` unless `test-fixtures` sets `FORGE_FORK_PAIRS` (`block_tx24.rs:1292-1299`). The production build gating is covered by the already-filed `fold-cdylib-shared-target-dir-admits-test-seams-build`. The table agrees with `docs/spec/network-parameters.json` `launch_fork_schedule [[0,0]]` and with the C++ `FORK_SCHEDULE_*` (`node/consensus/signing_domain.hpp:25-27`). **Closes.**
- Inside A: `Genesis-to-network derivation per step`. **Closes** (`canonicity.rs:56-97`). The fold's `network` is a constant of the one-hot genesis row on every step, so the carry at l.1061-1063 is not load-bearing. Mainnet has no row, so no mainnet aggregate can exist, which fails closed.
- Inside A: `Bridge-domain agreement`. The bridge aggregate's network and height equal the block's whenever `bridge_sel` is set (`gadgets.rs:209-233`). **Closes.**
- Inside B: `Bytes-to-conformance identity`. This is a configure-time fatal drift check. **Closes.**
- Inside B: `Bytes-to-digest identity`. This is the startup `CheckFoldVkDigest`. **Closes on value-bearing networks.** It is not run for a regtest node that verifies history receipts without `-aggproof`/`-prove`. Recorded, not filed.
- Inside B: `Conformance-to-profile identity`. `check_release_profile.py` hashes every `{path,bytes,sha256}` record, including `aggregate.keys`. It runs only in CI (`ci/spec_lint.sh:41`, `ci/prover-gate.sh:215`). **Closes as process evidence.** The CI-only nature is the ticked sibling "Enforced freshness and consistency checks".
- Inside B: `Daemon key identity`. The node compares the daemon's `OP_VK` bytes with `FoldVkFor(RULES_VERSION, ring_depth)` on connect and on reconnect. Verification uses that same `Arc` (`server.rs:122-167`). **Closes.**
- Inside C: `Digest/cap equality with the pin`. **Closes** (`check_cyclic_proof_verifier_data` plus verification under the pinned `verifier_only`).
- Inside C: `PI-count equality with the pin`. **Closes** (`validate_proof_with_pis_shape`, inside `vk.verify`). The PI count read from the stream by `from_bytes` is not trusted. The layout offsets `NET_OFF_CLASSED`/`HIST_OFF_CLASSED` are checked with `≥` against the pinned count, not `==` against the expected layout size. This is safe because the count is pinned; recorded as a fragility.
- Inside C: `Common data source`. The common data comes from the pinned VK bytes. The circuit digest does not commit to it, but the SHA-256 pin covers it. **Closes.**
- Inside D: `Supplied VK expressiveness`. Only the cap and digest are taken from the supplier. Gates, selectors, FRI parameters, the challenge count, the PI count and the degree come from the frozen common. **Closes.**
- Inside D: `Commitment anchoring`. On node paths, the commitment is anchored to `RegWordsFor(cid).vk_commit`. On the self-cert path (prover side only), it is anchored transitively through `chain_id_12(param_words) == chain_id`. **Closes.**
- Inside D: `Envelope version`. The native check is `cfg[0]==V1 ∧ cfg[2..]==0`. Registration accepts only v1. In-circuit, the `ChainIdFold24Air` cfg pin. **Closes.**
- Inside D: `Frozen-common instance identity`. **Fails (already filed).** The startup pin hashes the circuit-built common, not the embedded bytes.

**Context loaded**:
- Process docs: AUDIT-PROCESS (first half), AUDIT-GUIDE, SECURITY-ISSUE-TEMPLATE, AVOIDING-FALSE-POSITIVES (headings). `security-properties.md` in full; `context/specie/TARGET.md`.
- Research input only, with claims re-checked in code: `runs/sub-properties/depth4-advisory-netid-ringdepth-bridgesel-*`, `depth1-forks-intarith-vkpin-prodbuild-*`, `depth3-proofonly-verifiedbytes-keyinstance-commitenc-*` and `depth3-releasescreen-lightserve-verdictmap-expectedvalue-*`. Filed issues read by title and header: `release-screen-startup-pin-*`, `release-screen-abi-runs-under-process-fri-mode-*`, `linked-fold-verifier-not-bound-*`, `fold-prover-verify-api-omits-cyclic-vd-check`, `native-cyclic-vd-pin-check-has-no-negative-evidence` and `fold-cdylib-shared-target-dir-admits-test-seams-build`.
- `code-locations.md`: entries for `signing_domain.{rs,hpp}`, `block_tx24.rs` FD columns and `fork_pair_table`, `fork_domain_model::production_pairs`, `canonicity.rs` network pin, `abi.rs` verify, `fold_vk.hpp`, `gen_fold_vk.py`, `vk.rs`, `screen.rs`, the release ABI, `verifier-profile.json`, `check_release_profile.py`, plonky2 `verify`, `from_slice`, `check_cyclic_proof_verifier_data` and the serialization readers.
- `spec-statements.md`: `#signing-domain-binding-in-proof` (spec.tex l.2405), the genesis and network pin statements (l.2397) and the class-layout statement on the height/domain PIs.
- `failure-modes.md`: the subtree "Verifier key or parameters selectable by the prover" (all children) and "Network, signing-domain or base-fee chaining not bound" (with its children), used as a checklist below.

## Argument summary

### A — Network and signing-domain binding

Claim, at its strongest reading: for every block covered by an accepted aggregate, the `(network_id, fork_id)` pair the block AIR places in every transaction digest equals `(N, fork_id_N(h))`. Here N is the network the pinned genesis table assigns to the genesis id the node supplies, and h is the aggregate-authenticated height of that block. The adversary is any prover.

1. **The genesis id is authoritative.** The node passes its chainparams genesis id. `verify_aggregate_impl` requires `pis[2RW..2RW+GW] == id_groups_kb(gid)` (`abi.rs:149-151`).
2. **The network is a function of the genesis id, in-circuit.** `c_pin_network_from_genesis` builds one boolean selector per pinned row (`add_virtual_bool_target_safe`), requires `sel·(id_initial[g] − pin[g]) = 0` for all 16 groups and `Σsel = 1`, and forces `network = Σ sel·net_id` (`canonicity.rs:56-97`). It is called unconditionally on every step (l.1065), so it binds the base case and recursive steps alike. Rows exist only for testnet (2) and regtest (3). Mainnet's `None` row is filtered out, so mainnet fails closed. The table is checked well-formed (distinct ids and networks) at bake time.
3. **The native side re-checks the network.** `network_of_genesis(gid)` returns rc 5 if the id is not pinned. The network PI limbs at `NET_OFF_CLASSED` must equal it (`abi.rs:164-176`). With step 2 this is redundant, and it is anchored to the same table.
4. **The block's network PI equals the fold network.** `network[l] == Σ class_sel·class_block.PI_NETWORK+l` (`canonicity.rs:1066-1072`). `class_sel` is one-hot (ticked sibling), so the selected block's `PI_NETWORK` equals N.
5. **The block's height PI equals the authenticated height.** `c_bind_height_limbs(hcanon_bits(new_height), Σ sel·PI_HEIGHT, …)` (`canonicity.rs:1112-1120`). `new_height` is the fold height PI, which the node compares with its own height (`abi.rs:161-163`).
6. **The fork id is the table's at `(N, h)`.** On every row of the block AIR (`block_tx24.rs:4119-4176`):
   - `FD_SEL` is one-hot over `FD_PAIRS = PRODUCTION_PAIRS` columns.
   - `hb`, a 29-bit reconstruction, equals `PI_HEIGHT_lo + 2^16·PI_HEIGHT_hi`.
   - For the selected row, `hb − h_i = FD_E ∈ [0,2^29)` and, if `next` exists, `next − 1 − hb = FD_G ∈ [0,2^29)`.
   - `FD_D[lane] = Σ sel·f_i` limbs and `PI_NETWORK[lane] = Σ sel·net_i` limbs.

   Since `2·2^29+1 < p` (compile-time assertion, l.232-234), the range equations are integer inequalities. Given step 4, the selected row has `net_i = N`. Since per-network schedules strictly increase in height (`fork_schedule_is_well_formed`; Rust `schedules_are_well_formed`), exactly one row with `net_i = N` contains h. So `FD_D = fork_id_N(h)`, which matches the spec rule "the entry with greatest activation height ≤ h applies" (`#signing-domain-binding-in-proof`).
7. **The pair enters the digest.** `w0(8..11) = [PI_NETWORK, PI_NETWORK+1, FD_D, FD_D+1]` is the structure word placed into `DIGIN` at every digest reset, with `hasexp ≡ 1` (l.3311, l.4103-4118). That the signature constraints then verify against this digest is the AIR's internal matter. It is covered by the ticked sibling "Wrapper translation faithfulness" and by the supply-integrity audit.
8. **The table is the production one.** `fork_pair_table()` returns `production_pairs()` from `Network::fork_schedule` (all `[(0,0)]`) unless `test-fixtures` is on. This matches `network-parameters.json` and the C++ schedule.

The failure-mode checklist was applied: "schedule the prover can influence" does not apply, because the table is a constant. "Network PI not equated with genesis network" does not apply (steps 2-4). "Unknown network id falls back" does not occur on the circuit side; the native C++ `fork_schedule_of` default arm is unreachable (see observations). "Height used ≠ authenticated height" does not apply (step 5). "Height-domain mismatch": the 29-bit `FD_HB` admits every height the fold's 24-bit canonical height can represent.

To confirm by test: mutate one `production_pairs()` entry's `fork_id` in a scratch copy and re-run `block_tx24` prove/verify. Witness generation must fail on the `FD_D` constraint. A second mutation: swap `PI_NETWORK` on a regtest-genesis aggregate in `gen_aggregate_kats`; `specie_verify_aggregate` must return 4 or 5.

### B — Aggregate VK pin integrity

Claim: the fold key bytes every acceptance-path verifier uses are compared against a pinned digest at startup or load, and the compiled-in key, `conformance/*/fold_vk.json` and `verifier-profile.json` agree.

1. **Compiled-in bytes equal the conformance bin.** At configure time, `gen_fold_vk.py` regenerates the header from `fold_vk.bin` + `fold_vk.json` into the build tree, and CMake `compare_files` fails fatally on any difference from the committed `fold_vk.gen.h` (`GeneratedHeaders.cmake:51-77`). The header therefore holds exactly the bin's bytes and the json's digest string.
2. **The digest string equals SHA-256 of the bytes.** The generator does not check this (`gen_fold_vk.py:28-35` reads the digest from json and the bytes from bin independently). That is exactly the failure mode "Generated pin header emits key bytes and digest from separate sources". `CheckFoldVkDigest()` closes it at startup (`fold_vk.hpp:43-49`; `init.cpp:441` refuses to start). The check runs when `want_verify || prove`. On value-bearing networks `want_verify` is true unless a mock is selected, and mocks are refused there (prior run, re-read at `init.cpp:424-427, 510-519`). So every value-bearing node checks before it installs `FoldVerifier` or the daemon client. The always-run unit test `fold_vk_digest_tests.cpp` repeats the check and pins `FoldVkFor`'s fail-closed behaviour.
3. **The conformance pin equals the profile.** `check_release_profile.py` `visit()` recomputes the length and SHA-256 of every `{path, bytes, sha256}` record, including `aggregate.keys[0..1]` → `conformance/{mainnet,regtest}/fold_vk.bin` (`check_release_profile.py:88-100`). It also checks that export-metadata degree bits and PI count equal the profile, and that `baked_genesis_network_bindings` equal `network_pins.rs`. The script runs in `ci/spec_lint.sh` and `ci/prover-gate.sh`, so this is CI-time evidence, not build- or startup-time evidence.
4. **The daemon ("loaded") key.** On every verify-socket connect and reconnect, `CheckVerifyVk` fetches `OP_VK` and compares its SHA-256 with `FoldVkFor(RULES_VERSION, m_ring_depth)` (`prover_client.cpp:404, 618, 805-818`). `serve_verify` answers `OP_VK` and `OP_VERIFY` from the same immutable `Arc<Vec<u8>>` (`server.rs:122-167`). Node verification uses only `m_verify_sock` (l.793).
5. **Key selection.** `FoldVkFor` is keyed by `rules_version == 1` and the node's chainparams ring depth. Any other value gives an empty span, which becomes `VK_UNAVAILABLE` and then reject (ticked sibling).

Where B fails apart from the known rebake: nowhere on an acceptance path of a value-bearing network. Two fragilities were recorded, not filed:
- (i) The step-2 check is skipped for a regtest node that installs `RealHistoryReceiptVerifier` (installed whenever no mock is selected, `init.cpp:510-512`) without `-aggproof` or `-prove`. Receipts are then verified under compiled-in bytes whose bin/json digest agreement was never checked. The bytes still equal the conformance bin (step 1).
- (ii) Agreement between the conformance pin and the profile is CI-only.

Known pending: the bytes themselves, and the `fold_vk.json` / profile FRI fields, predate 23/59/62.

To confirm: flip one byte of `conformance/regtest/fold_vk.json`'s `fold_vk_sha256`, regenerate the header, and start a regtest node with `-servehistory` and without `-aggproof`. It should start; with `-aggproof` it must refuse.

### C — Final digest, cap and PI-count check

Claim: every verifier of untrusted aggregates rejects unless (a) the PI count equals the pinned key's and (b) the proof is checked under the pinned key's circuit digest and constants/sigmas cap, with the PI-carried cyclic verifier data equal to them.

1. **Key source.** In-process: `FoldVkFor` bytes (`aggregate_verifier_fold.cpp:34-46`), the history receipt path (`node_context.cpp:5262`) and the daemon `vk_cached` (B.4). The C ABI itself takes caller bytes (`abi.rs:62-94`). Its comment requires the pinned key, and every in-tree caller passes one. The ABI-level weakness (no internal pin) is the failure mode already covered by `linked-fold-verifier-not-bound-to-designated-profile` and the ticked "Key-instance identity".
2. **Decode under pinned common.** `decode_aggregate` checks the size cap, magic and version, then requires `from_bytes(…, &vk.common)` followed by a canonical re-encode (`encoding.rs:42-72`). The PI count read from the stream is not trusted here.
3. **Cyclic VD equality.** `check_cyclic_proof_verifier_data(&proof, &vk.verifier_only, &vk.common)` reads the trailing `[digest, cap]` from the PIs. `from_slice` errors if too short. It requires both to equal the pinned key's (vendor `cyclic_recursion.rs:27-58, 211-232`). This is required with `&&` before `vk.verify` (`abi.rs:127-133`).
4. **PI count, digest and cap in verification.** `VerifierCircuitData::verify` → `verify()` → `validate_proof_with_pis_shape` (proof shape against the pinned common, `public_inputs.len() == common.num_public_inputs`). Challenges are then seeded by `verifier_data.circuit_digest`, and `verify_with_challenges` opens against `verifier_data.constants_sigmas_cap` (vendor `verifier.rs:17-42`). No digest or cap is taken from the proof.
5. **Subsequent PI indexing** is guarded by `≥` checks against both `vk.common.num_public_inputs` and `pis.len()` (`abi.rs:139, 167, 181-185`).

Failure-mode checklist results:
- "Common data decoded from key-supplied bytes": the key bytes are SHA-pinned (B), so this closes.
- "Circuit digest not recomputed from the cap": both the digest and the cap are compared with the pin, so a mixed pair fails step 3 or step 4.
- "Element counts from stream not compared": compared in step 4.
- "Daemon ignores the ruleset field": true (`server.rs:137, 282`; `_rules_version`). It is harmless for soundness because the circuit pins `rulesVersion` (`canonicity.rs:902-904`). Recorded as an out-of-scope verdict-code divergence.

The negative evidence gap for step 3 is already filed (`native-cyclic-vd-pin-check-has-no-negative-evidence`).

To confirm: with `gen_aggregate_kats`, (a) append one PI and re-encode, expecting rc 3 or 4; (b) replace the trailing cap limbs in the PIs, expecting rc 4; (c) patch `check_cyclic_proof_verifier_data` out and confirm that some KAT case flips. That case is the missing negative.

### D — Release-envelope pinning

Claim: release verification (C-ABI screen, connect, admission phase B, RPC dry run) verifies under the frozen common data and envelope v1. The supplied VK contributes only cap + digest, and its commitment equals the node's registered commitment.

1. **Common.** `specie_accept_batch_release_stateless` uses `canonical_batch_burn_common()`. In production FRI mode, this is `release-common.bin` embedded with `include_bytes!` and decoded once (`pipeline.rs:1130-1145`). The FRI parameters, gates, PI count and degree all come from it. That the embedded bytes are the pinned common is enforced only at configure and CI time. The startup check hashes a circuit-built common instead (filed). In dev mode the common is circuit-built, and the dev-mode default is already filed.
2. **The supplied VK cannot carry common data.** `verify_supplied_wrap` bounds the length to 8..=256 KiB and requires the claimed cap height to equal the frozen common's. `decode_verifier_only_canonical` decodes `VerifierOnlyCircuitData`, which is only `{constants_sigmas_cap, circuit_digest}` (vendor `serialization/mod.rs:973-990`), and requires a byte-exact re-encode. It then constructs `VerifierCircuitData { verifier_only, common: canonical_common.clone() }` (`vk.rs:66-91`).
3. **Commitment equals registered.** `verifier_only_commit_field(vo) == param_words[RELEASE_VK_COMMIT]` (`vk.rs:83-85`). On the stateless path that param word must equal `reg_vk_commit` (`screen.rs:117-124`). The node supplies `reg_vk_commit` from `BridgeState::RegWordsFor(cid)` on connect (`bridge_state.cpp:671-690`), from `RegWords` in admission phase B (`release_admission.cpp:418-436`) and from `reg->vk_commit` in the RPC path (`node_context.cpp:2722-2729`). It never comes from the witness.
4. **Envelope version.** `cfg[0] == ENVELOPE_VERSION_V1 ∧ cfg[2..] == 0` and `chain_id_12(param_words) == chain_id` (`screen.rs:126-131`). Registration accepts only version 1 (`IsSupportedEnvelopeVersion`/`CheckRegistrationEnvelope`, ticked siblings). In-circuit, `ChainIdFold24Air` pins the cfg word.
5. **Post-verify statement.** `pis.len() == BATCH_WRAP_NUM_PIS` (57), the D_release suffix, and chain/anchor/burn/digest/count equalities (`vk.rs:202-226`). These sit in the ticked sibling l.142.

Failure-mode checklist results: "Common data decoded from untrusted bytes" is closed (step 2). "Profile pin checks only in production mode" is the filed FRI-mode issue. "Release verified at a different signing domain": the domain is `network.domain_limbs(height)`, with `network` from the node's `SigningNetworkId` and `Network::from_id` rejecting unknown ids (`abi.rs:688-690`). This closes for D's scope; height selection is the ticked sibling.

To confirm: in a scratch copy, (a) feed `verify_supplied_wrap` a VK whose cap height differs, expecting false; (b) register a commitment for VK A, supply VK B with a valid proof under B, expecting `ProofOrVkRejected`; (c) set `cfg[0] = 2`, expecting `ParamMismatch` before any proof work.

**Issues filed**: none.

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- Daemon `OP_VERIFY` ignores the request's `rules_version` (`server.rs:137, 282`), while the in-process `FoldVerifier` returns `VK_UNAVAILABLE` for `rules_version ≠ 1`. Both reject every aggregate whose tip header has `rulesVersion ≠ 1`, because the fold pins that header limb in-circuit. Only the reject code differs. No acceptance divergence.
- The C++ `fork_schedule_of` (`node/consensus/signing_domain.hpp:59-71`) and `chainstate::SigningNetworkId` (`chainparams.hpp:31-40`) fall back to the regtest schedule or id for unknown inputs. Both are unreachable today: the Specie `ChainType` has three values, and the release ABI rejects unknown ids through `Network::from_id`. They would become live only if a chain type were added. Native-only fragility.
- `ProverClient::Verify` dumps all verify inputs to files when `SPECIE_FOLD_DUMP3` is set (`prover_client.cpp:748-776`). This is debug code in production with no soundness effect.
- B fragility (i) above: `CheckFoldVkDigest` is gated on `want_verify || prove`, but the history receipt verifier is installed whenever no mock is selected. The exposure is regtest-only.

**Items to add to enumeration lists**:
- **To `security-properties.md`**:
  - under B, `Startup key self-check covers every installed consumer of the embedded key (history-receipt verifier, light serving), not only the aggregate verifier`.
  - under A, `Native signing-domain network id agrees with the network of the node's pinned genesis` (today true only by construction of chainparams; no check ties `SigningNetworkId(chain type)` to `network_of_genesis(genesis id)`).
- **To `failure-modes.md`**:
  - `Daemon verify request ignores the ruleset field while the in-process verifier keys on it, so the two verifier paths diverge for an unknown ruleset` (variant of the existing "ignores ruleset" item, noting that the in-circuit rulesVersion pin is the load-bearing defence).
  - `Native verifier indexes PI layout offsets checked with ≥ against the pinned count rather than == against the expected layout size, so a pinned key of a different fold variant (no-bridge, direct) would be read at shifted offsets`.
- **To `code-locations.md`**:
  - `node/src/node/init.cpp` l.424-441 and l.497-512 (verifier installation and which consumers the startup key check covers);
  - `cmake/GeneratedHeaders.cmake` l.51-77 (fold VK drift check);
  - `prover/fold/vendor/plonky2_goldibear/plonky2/src/util/serialization/mod.rs` `read_verifier_only_circuit_data` (what a supplied release VK can carry).
- **To `spec-statements.md`**: none new; `#signing-domain-binding-in-proof` covers A.

**Missing from targets**: nothing new for this batch.

**Ambiguities / uncertainties**:
- B's "pinned digest" is `fold_vk.json`'s, which the same rebake regenerates. "Checked against the pinned digest" therefore establishes integrity of the bytes, not their independence from the generator. That second question is the ticked sibling "Generator-independent pin checks".
- A relies on the block AIR's signature constraints consuming the digest built from `w0`. I did not re-trace the WOTS/XMSS constraint chain. It is in the ticked "Wrapper translation faithfulness" sibling and in supply-integrity's scope.

## Authoritative report

```
Items audited:
- A (Network and signing-domain binding): argument closes; no issue
- B (Aggregate VK pin integrity): argument closes on value-bearing networks apart from the known pending rebake; two fragilities recorded (startup check gated on -aggproof/-prove while the receipt verifier is always installed; profile agreement CI-only), not filed
- C (Final digest, cap and PI-count check): argument closes for every acceptance entry point; prover-side FoldProver::verify gap already filed, not re-filed
- D (Release-envelope pinning): argument closes for the binding set; frozen-common instance gap and dev-mode default already filed, not re-filed
Items deferred:
- none
Items skipped:
- none
```
