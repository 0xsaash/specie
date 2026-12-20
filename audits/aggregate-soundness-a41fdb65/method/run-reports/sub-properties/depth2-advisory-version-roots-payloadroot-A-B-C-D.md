# Sub-property Audit Run: depth-2 leaves A-D (advisory coverage, version/rules binding, root equality, payloadRoot non-binding)

**Batch**: `security-properties.md` l.50 (Proof-system soundness / Vendored proof-system fork integrity / Upstream advisory coverage); l.75, l.76, l.77 (Aggregate statement binding / Header-field binding / {Version and rules binding, Root equality to header claims, Documented non-binding of payloadRoot}).

**Items audited**:
- B (Version and rules binding): argument closes. The production classed fold pins both 16-bit limbs of `formatVersion` and `rulesVersion` in every folded header's preimage to the constants 1/1 (`canonicity.rs:901-909`, `c_pin_header_limb` l.46-51). Every header's id is welded to its child's `hashPrevBlock`, so the whole covered chain carries `rulesVersion = 1`. The node rejects any other value before indexing (`validation.cpp:21-40`). It selects the VK by `(rulesVersion, ring depth)` and returns an empty key for anything other than 1 (`fold_vk.hpp:52-61`), and the verifier fails closed with `VK_UNAVAILABLE`. There is exactly one ruleset (spec def:header l.1058-1059), so a proof under one key cannot cover another ruleset's headers. Negative evidence exists in `fold_step_weld_negatives.rs:104-107`. No issue.
- C (Root equality to header claims): argument closes. In the classed fold, `pow_words[STATEROOT] = new_root` (block-AIR PI[N2..2N2], SFIN-boundary-bound to the final `CR`), `pow_words[RINGROOT] = ring_q_new` (in-circuit Merkle replace at the height-derived slot), `pow_words[EXECROOT] = op_digest` (block-AIR DACC final), and `pow_words[BRIDGEROOT] = c_bridge_root(reg_latest, null_latest, block_digest)`, which matches def:bridgeroot exactly (`canonicity.rs:910-917, 1134-1142`; `gadgets.rs:144-208`). `id_latest` is computed from those `pow_words`. The external verifier compares `id_latest` with the `pow_hash` of the node's indexed header and also compares `r_latest` directly with `header.stateRoot` (`abi.rs:144-153`). The production VK is the `bridge = Some` variant (`gen_fold_vk.rs:86`, `fold_core.rs:307`). Negative evidence: `fold_step_weld_negatives.rs:99-113` (all four roots). No issue.
- D (Documented non-binding of payloadRoot): the argument closes for block activation and for every node-side verifier and serving claim. It does not close on the aggregate-ingestion/serving path, and that gap is the already-filed `aggregate-acceptance-ignores-native-block-verdict` (not re-filed). ASERT and MTP (plus future time) are enforced in `AcceptBlockHeader` before any header enters the index (`chainstate_manager.cpp:143-147`, `consensus_graft.cpp:85-125`). Every aggregate verification takes its header from a `CBlockIndex` (`node_context.cpp:4361-4400`). payloadRoot is checked unconditionally at `SubmitBlock` (2851-2857), at admission (`VerifyBlockRootsForAdmission` → TORN, 3887-3893), and at connect (`DeriveCheckedEffects` 3846-3851 via `OnConnect`). `ConnectTip` treats coverage only as an additional gate, never a substitute (`chainstate_manager.cpp:771-784`). No RPC or light-serve response presents payloadRoot, nBits correctness or time as proven.

**Items deferred**:
- A (Upstream advisory coverage): deferred again (seventh time), for the same reason. `targets/upstream/` still does not exist. There is no network, no advisory export, and no Plonky3 changelog after cf7bd91 or plonky2 changelog after 0.2.2. The "each published advisory" half therefore cannot be enumerated from the tree. I re-spot-checked two of the six recorded dispositions in `prover/validity/vendor/PATCHES.md` § Advisory dispositions (l.48-57), and both are consistent with the code:
  - GHSA-vj64: `MultiField32Challenger` is instantiated nowhere outside the vendored challenger crate.
  - GHSA-hj49: `LookupTableGate` appears only in `gate_serializer.rs`, and no fold builder registers a lookup table.

  **What a re-dispatch needs:**
  - `targets/specie/deps/` (or `targets/upstream/`) populated with the GHSA/advisory exports for Plonky3/Plonky3, telosnetwork/plonky3, 0xPolygonZero/plonky2 and the Telos GoldiBear fork, or the operator's `ADVISORIES.md`.
  - The pristine bases (Telos Plonky3 @ cf7bd91, plonky2_goldibear @ 3244adf7).
  - The Plonky3 history after cf7bd91 and the plonky2 history after 0.2.2.

  A shares no context with B-D and should be dispatched alone.

**Items skipped with reason**: none.

**Sub-leaves identified** (argued individually in this run):
- Inside B: `In-circuit version pin per folded header`. Closes. `c_pin_header_limb` adds 2^22 to the limb and connects it to the constant 2^22+v, which is field equality limb = v. The limb is also range-checked to 16 bits (l.897-900). Both limbs of both fields are pinned.
- Inside B: `Native version gate before indexing`. Closes. `CheckBlockHeaderFields` requires `nVersion == BLOCK_FORMAT_VERSION (1)` and `rulesVersion == RULES_VERSION (1)`, and is reached from `AcceptBlockHeader` through `CheckBlockHeaderWrapper`. The PoW-skip test seam still calls `CheckBlockHeaderFields`.
- Inside B: `Key selection by ruleset`. Closes on the embedded verifier (`FoldVkFor`). The daemon path ignores the `rules_version` argument (`server.rs:137, 285`: `_rules_version`) and verifies under its single VK. That VK was checked equal to `FoldVkFor(RULES_VERSION, depth)` (`prover_client.cpp:805-818`). This is harmless because the in-circuit pin, not key selection, is what binds the ruleset. A future rules-v2 header verified under VK1 fails the id weld, so the failure is closed, not open. Recorded as an observation only.
- Inside C: `stateRoot weld`. Closes (block-AIR boundary `sfin·(NNODE − r_new)` at `block_tx24.rs:3520`; SFIN is preprocessed and its commitment pinned per class at `canonicity.rs:830-840`).
- Inside C: `ringRoot weld`. Closes (the ring statement's old/new roots are computed in-circuit from the matured and coinbase leaves with shared siblings, and the slot equals the low `ring_depth` bits of the canonical height, l.849-888 and 1087-1091).
- Inside C: `executionRoot weld`. Closes at the fold boundary (`op_digest` = class-selected block PI `3·N2+6..`). The digest's internal correctness is the block AIR's, ticked at l.65-66, with its value rules in supply-integrity.
- Inside C: `bridgeRoot weld`. Closes. `bridge_sel = (digest ≠ 0)`. When set, the bridge-aggregate entering roots equal the carried roots, its input digest is 0 and its output digest equals the block digest. When clear, the roots pass through. The output matches `H2(H2(H2(reg,null),[DOM,0^11]), digest)` (def:bridgeroot).
- Inside C: `Intermediate-header coverage`. Closes. Each step welds its own header's roots, and the header id chains through `hashPrevBlock = select(condition, inner id_latest, id_initial)` (l.1037-1043).
- Inside D: `ASERT/MTP/future-time native-before-index`. Closes. `AddToBlockIndex` is called only from `AcceptBlockHeader`, genesis `Initialize`, and the disk-reload grafts (local store, environment-trusted). The contextual skip seam throws outside regtest and has no production caller.
- Inside D: `payloadRoot native on every activation`. Closes (SubmitBlock, admission verdict, connect).
- Inside D: `No node verifier or response claims unbound fields`. Closes. `getaggregatebytes` claims only "height H's state + genesis roots". `getmembershipproof` folds to the aggregate's state-root PI. `gethistoryproof` returns header bytes without attesting payload. `getblockheader` is informational. The relayer does not consume aggregates.
- Inside D: `Aggregate ingestion/serving respects native body verdict`. Does not close. Already filed as `issues/plausible/aggregate-acceptance-ignores-native-block-verdict.md`, so it was not re-filed. `VerifyStoreAggImpl` (`node_context.cpp:4507-4605`) still stores, adopts and makes servable a verified aggregate for an indexed header whose body failed or was never seen.

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (headings and first patterns), SECURITY-ISSUE-TEMPLATE; `security-properties.md` (full); `missing.md`; `context/specie/TARGET.md`; operator notes (`.operator-notes.txt`, `.operator-init-agg.txt`).
- Prior run research: `depth2-advisory-rejectrule-padding-headerid-A-B-C-D.md` (header-id derivation D.1-D.6, reject-rule B.4), and the advisory sections of `depth4-advisory-height-carryforward-keypin` and `depth4-advisory-classsel-weld-dummy`.
- Spec: spec.tex def:header (l.1054-1088), def:bridgeroot (l.1090-1098), def:payload/releaseleaf/relayedextra (l.1108-1178), rule:aggproof (l.1650-1690), reasons-outside-enums, def:execroot (l.1875-1900), and the aggregate binding paragraph (l.2005-2010, "MUST bind formatVersion and rulesVersion to the profile-designated key"). spec-statements.md grep for payloadRoot/ASERT/MTP/light client (l.95, 111, 135-153, 215, 227, 721, 757, 949, 975, 1187-1191, 1273-1277).
- Code (prover): `canonicity.rs` 46-51, 676-1200; `gadgets.rs` 100-255, 387-400; `abi.rs` 60-175; `vk.rs` 288-345; `bin/gen_fold_vk.rs` 50-100; `server.rs` 120-320; `validity/src/header.rs` 1-80; `air/block_tx24.rs` 2780-2840, 3500-3535; tests `fold_step_weld_negatives.rs` 80-130.
- Code (node): `chainstate/validation.cpp` 1-80; `chainstate/chainstate_manager.cpp` 30-175, 746-815, 1040-1065, 1230-1250; `chainstate/consensus_graft.cpp` 60-125; `chainstate/chain_persistence_graft.cpp` 80-190; `chainstate/coin_state_commit_sink_graft.cpp` 257-330; `consensus/fold/fold_vk.hpp`, `aggregate_verifier_fold.cpp`, `prover_client.cpp` 730-870; `node/node_context.cpp` 150-200, 770-800, 2785-2870, 3830-3935, 4235-4300, 4340-4400, 4555-4605; `rpc/light_serve.cpp` (full); `rpc/node_rpc.cpp` 385-470, 2080-2135, 3310-3390, 3430-3490; `relayer/src` (grep only).
- Vendor: `prover/validity/vendor/PATCHES.md` l.48-69.

## Argument summary

### A. Upstream advisory coverage (deferred)

**Claim.** Every advisory published against Plonky3 or plonky2 (Polygon or the Telos forks) after the vendored bases is either patched in the vendored code or unreachable in the production configuration.

**Status of the two halves.**
- *Patched-or-unreachable, per recorded advisory.* Six dispositions are recorded (m23j, 3g92, hj49, vrmm, f69f, vj64). Earlier runs re-checked them against the code. This run spot-checked vj64 (no `MultiField32Challenger` in production configs) and hj49 (no lookup table registered by any fold builder). Both are consistent.
- *Completeness of the set.* There is no in-tree source for the published-advisory set, so this half cannot be argued. Deferred honestly.

**Confirming input.** Diff the six-entry table against an advisory export for all four repositories. For any advisory not in the table, locate the affected function in the vendored tree and decide whether a production path reaches it.

### B. Version and rules binding

**Claim (strongest reading).** For every key the node may verify an aggregate under, the aggregate proves that every covered header carries the `formatVersion` and `rulesVersion` designated for that key. The node selects the key by the tip header's `rulesVersion`, so no proof under the key for ruleset r is accepted for a chain containing a header of ruleset r' ≠ r.

1. **In-circuit pin.** In `build_cyclic_ivc_canonicity_classed` (`canonicity.rs:901-909`), `pow_words[PW_OFF_RULESVERSION]` and `[+1]` are pinned to `RULES_VERSION & 0xFFFF` and `RULES_VERSION >> 16`, and `pow_words[PW_OFF_NVERSION]` and `[+1]` are pinned to the `FORMAT_VERSION` limbs. `c_pin_header_limb` (l.46-51) connects `limb + 2^22` to the constant `2^22 + v`, which is field equality. The limbs are additionally range-checked to 16 bits (l.897-900). `pow_words` feeds `c_pow_hash_combiner`, whose output is `id_latest` (l.941-945, 969-970). That is, the header whose id the aggregate exposes has these exact version bytes. The offsets (1, 53) match the header byte layout through `header.rs:37-41` and the spec table (offsets 0 and 128).
2. **Every covered header.** The pin is in the step circuit, so it applies to every fold step. Step k's `hashPrevBlock` limbs equal step k-1's `id_latest` (l.1037-1043), so all covered headers are pinned.
3. **Key designation.** There is one ruleset (`RULES_VERSION = 1` in Rust `header.rs:50` and C++ `consensus_constants.h:15`; spec l.1058-1059). `FoldVkFor(rules_version, depth)` returns an empty span unless `rules_version == 1` (`fold_vk.hpp:52-61`). The embedded verifier returns `VK_UNAVAILABLE` on an empty span (`aggregate_verifier_fold.cpp:34-37`). The node passes the indexed header's `rulesVersion` (`node_context.cpp:4365, 4399`).
4. **Native gate.** `CheckBlockHeaderFields` (`validation.cpp:21-40`) rejects `nVersion ≠ 1` and `rulesVersion ≠ 1`. It is called from `AcceptBlockHeader` through `CheckBlockHeaderWrapper`, and the PoW-skip seam still calls it. `SubmitBlock` also calls `CheckHeaderContextFree`.
5. **Daemon path.** The daemon ignores the caller's `rules_version` (`server.rs:137, 285`). It verifies under its own VK, which the client checked against `FoldVkFor(RULES_VERSION, depth)` (`prover_client.cpp:805-818`). Because step 1 makes the ruleset a property of the circuit, a mismatch can only cause a rejection, never an acceptance.

**Composition.** Steps 1-2 make each VK attest rulesVersion = 1 for every covered header. Step 3 is the only way the node reaches a VK. A proof under one key therefore cannot cover headers of another ruleset. Closes.

**Confirming tests (not run).**
- `fold_step_weld_negatives` cases at l.104-107 should end in a witness conflict.
- Mutation: delete either `c_pin_header_limb` line, re-run the same test, and expect the forged-version case to start proving. `fold_step_pi_weld_gate.rs:330-352` source-asserts the pins.

### C. Root equality to header claims

**Claim.** For every covered block, the header's `stateRoot`, `ringRoot`, `executionRoot` and `bridgeRoot` equal the values the circuit computes as that block's exiting state root, ring root, operation digest and bridge commitment. Each of those is in turn tied to the authenticated predecessor values.

1. **stateRoot.**
   - The weld: `new_root` is the class-selected block PI `[N2..2N2)` (l.712-719), and `pow_words[STATEROOT+i] = new_root[i]` (l.912).
   - What the PI means: the block AIR binds that PI to `NNODE` at the preprocessed `SFIN` row (`block_tx24.rs:3520`), with `CR` chained from `r_old` at `SGEN` (3517-3519). The class preprocessed commitment is pinned (l.830-840).
   - Anchoring: `old_root` equals the predecessor's `r_latest` or the genesis `initial_root` (l.1024-1030), and `initial_root` is compared with the pinned genesis root by the external verifier (`abi.rs:142`).
2. **ringRoot.**
   - `ring_q_new` is the in-circuit Merkle root after replacing the slot leaf. The new leaf is `H(ccb, has2·ccb1)` (block-PI coinbase commitments) and the old leaf is the matured leaf, with shared siblings (l.849-888).
   - The slot equals the canonical height's low bits (l.1087-1091). `ring_q` (old) is anchored to the predecessor or to `Q_genesis` (l.977-983, 1031-1036).
   - The weld is `pow_words[RINGROOT] = ring_q_new` (l.913).
3. **executionRoot.** `op_digest` is the class-selected block PI `[3N2+6..)` (l.809-817), equal to the AIR's final `DACC` (`block_tx24.rs:3817`). The weld is at l.914.
4. **bridgeRoot.**
   - Production passes `bridge = Some` (`fold_core.rs:307`, `gen_fold_vk.rs:86`). `c_bridge_fold_weld` (`gadgets.rs:165-207`) asserts that the carried initial roots equal the genesis registry and nullifier roots.
   - When `bridge_sel = (block_digest ≠ 0)` is set, the bridge aggregate's entering roots must equal the carried roots, its input digest must be 0 and its output digest must equal the block digest. The latest roots then come from its outputs; otherwise they pass through.
   - `c_bridge_root` computes `perm(perm(perm(reg‖null)‖[DOM,0^11])‖digest)`, which is def:bridgeroot. The weld is at `canonicity.rs:1141`.
5. **Header binding.** `id_latest` is the hash of `pow_words` (see the prior run's D.1-D.4 for canonical limb decomposition and the BLAKE3 envelope). The external verifier recomputes `pow_hash` over the node-supplied indexed header and requires equality (`abi.rs:148-152`). It also compares `r_latest` with `hdr.state_root` (l.145). Under BLAKE3 collision resistance (assumed), the indexed header's four roots equal the welded values.
6. **Intermediate headers.** These are covered by the per-step weld plus the `hashPrevBlock` chain (l.1037-1043).

Closes. **Evidence:** `fold_step_weld_negatives.rs:99-113` flips each root in a validly mined header and expects a copy-constraint conflict.

**Confirming tests (not run).**
- Mutate l.913 or l.1141 (drop the connect) and expect the ringRoot or bridgeRoot negative to start proving.
- Use KAT `aggregate_kats`: flip a ringRoot byte in the tip header passed to `specie_verify_aggregate` and expect rc 5.

### D. Documented non-binding of payloadRoot

**Claim.** The aggregate does not bind payloadRoot, ASERT-correctness of nBits, or MTP/future time (spec l.227, l.949, l.975). Every node path that accepts, activates, counts, relays or serves on the strength of an aggregate either enforces these natively first or does not present them as proven.

1. **Header-level rules precede every verification input.**
   - `AcceptBlockHeader` runs `ContextualCheckBlockHeader` (nBits = `GetNextWorkRequired` ASERT, `nTime > MTP-11`, future-time against both adjusted and system time; `consensus_graft.cpp:85-125`) before `AddToBlockIndex` (`chainstate_manager.cpp:143-156`).
   - `AddToBlockIndex` has no other producer except genesis `Initialize` and the disk-reload grafts (`chain_persistence_graft.cpp:105, 165`), which read the local store and are environment-trusted.
   - The skip seam `TestSetSkipContextualChecks` throws outside regtest and has no non-test caller.
   - Every verification derives its inputs from a `CBlockIndex*`: `DeriveAggVerifyInputs`, `VerifyAggregateForAncestor` (`node_context.cpp:4361-4400`), and the calls at 788, 4262, 4538, 4572, 4917 and 5219.
   - The in-circuit fold reads no time field (there is no `PW_OFF_NTIME` consumer). nBits feeds only the PoW/work target, whose sum is compared with the native `nChainWork` built from the same ASERT-checked headers.
2. **payloadRoot on every activation.**
   - `SubmitBlock` recomputes and compares it unconditionally (2851-2857).
   - Selection requires an admission verdict of MATCH, and `VerifyBlockRootsForAdmission` returns TORN on a payloadRoot mismatch (3887-3893, and 3914-3916 for maturity ancestors).
   - `ConnectTip` checks coverage via `PassesCoverageGate` and then always runs `OnConnect` → `GetPayload` → `DeriveCheckedEffects`, which compares payloadRoot (3846-3851). A mismatch yields `BODY_MISMATCH` and no connect.
   - Coverage is an extra requirement, never a substitute. There is no assume-valid path (`defaultAssumeValid` exists only in the unused Bitcoin kernel params).
3. **No verifier or response attests unbound fields.**
   - The external verifier checks only the rule:aggproof list.
   - `getaggregatebytes` describes the aggregate as binding "height H's state + genesis roots".
   - `getmembershipproof` instructs folding to the aggregate's state-root PI.
   - `gethistoryproof` serves header bytes as authenticated by id only.
   - The light-serve handler (`light_serve.cpp`) is a pass-through allowlist of those RPCs.
   - The relayer consumes no aggregates.
   - The reject table's channel labels were checked by the prior run.
4. **Gap (known).** `VerifyStoreAggImpl` (`node_context.cpp:4507-4605`) resolves the peer-named ancestor in the index without consulting `BLOCK_FAILED_VALID` or `BLOCK_HAVE_DATA`, then stores, marks verified and adopts. `HeldAggregateForBlockHex` then serves the aggregate by hash. An aggregate for a header whose body has a bad payloadRoot (or was never seen) is therefore accepted as an object, relayed and served, while the native body verdict is ignored. This is `issues/plausible/aggregate-acceptance-ignores-native-block-verdict.md`; not re-filed. Activation is unaffected (step 2).

The claim holds except at the known gap.

**Confirming tests (not run).**
- Functional: mine a header with a valid PoW, ASERT-correct nBits and a payloadRoot that does not match its body. Fold it with a custom producer and deliver it via AGGPROOF. Then GET `/light/aggregate?hash=` and expect it to be served today (the known issue). Also expect `ConnectTip` to refuse with `BODY_MISMATCH`.
- Unit: a header with wrong nBits fails `AcceptBlockHeader` (`bad-diffbits`), so a `VerifyStoreAggregate` naming it returns "unknown ancestor".

**Issues filed**: none. (The D gap is the existing `issues/plausible/aggregate-acceptance-ignores-native-block-verdict.md`.)

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- The prover daemon's `OP_VERIFY` on both sockets discards the `rules_version` field (`server.rs:137, 285`). The verdict is correct today and would fail closed under a future ruleset roll, because the circuit pins the version. However, if a ruleset roll ever relaxes the in-circuit pin (for example, a VK that accepts either of two versions), daemon-side key selection would be absent. This is defense in depth only.
- `GetNextWorkRequired` on regtest always returns powLimit. This is expected and not a production concern.

**Items to add to enumeration lists** (not applied; for the coordinator):
- To `security-properties.md` (under Version and rules binding): `Ruleset-keyed verifier selection on every verifier path — the embedded, daemon and history-receipt verifiers each select (or check) the key by the header's rulesVersion rather than a single default key.` (Today it holds via the circuit pin, but the daemon path does not select by ruleset.)
- To `failure-modes.md` (under header-field binding): `Version field pinned in-circuit by consistency with a carried value rather than a constant, or pinned on only one 16-bit limb, so a header with a different high limb or ruleset passes.` (Code passes. A neighbouring variant per AUDIT-GUIDE §9.)
- To `failure-modes.md` (under documented non-binding): `A header-level native rule (ASERT, MTP) enforced only on one ingress (SubmitBlock) and not on the header-index ingress that aggregate verification draws its inputs from.` (Code passes: both enforce it.)
- To `code-locations.md`: `node/src/chainstate/validation.cpp` `CheckBlockHeaderFields` (version gates); `node/src/chainstate/consensus_graft.cpp` `ContextualCheckBlockHeader`/`GetNextWorkRequired`; `node/src/consensus/fold/fold_vk.hpp` `FoldVkFor`; `prover/fold/specie-fold/src/server.rs` `serve_verify`/`OP_VERIFY` (rules_version discarded); `prover/fold/specie-fold/src/canonicity.rs` `c_pin_header_limb` (l.46).
- To `spec-statements.md`: `#aggregate-binds-version-to-key` (spec.tex l.2005-2009: "The proof MUST bind formatVersion and rulesVersion to the profile-designated key"); `#bridgeroot-def` (spec.tex l.1090-1098, if not already present).

**Missing from targets**:
- For A, unchanged: advisory exports (GHSA) for Plonky3/Plonky3, telosnetwork/plonky3, 0xPolygonZero/plonky2 and the GoldiBear fork, or the operator's `ADVISORIES.md`; the pristine bases at cf7bd91 and 3244adf7; and the Plonky3 log after cf7bd91 and the plonky2 log after 0.2.2. Expected under `targets/specie/deps/` or `targets/upstream/`.
- A build toolchain (cargo nightly-2026-10-08, CMake/GCC) to run the confirming tests in B, C and D. This is an environment requirement.

**Ambiguities / uncertainties**:
- B's "profile-designated key" is read as the VK selected by `(rulesVersion, ring depth)`. `docs/spec/verifier-profile.json` carries no rulesVersion field. With a single ruleset, this reading and the in-circuit pin coincide.
- D's "every acceptance path" is read to include P2P aggregate ingestion and by-hash serving. Under that reading the known issue is the D gap, and the validator may wish to re-anchor `aggregate-acceptance-ignores-native-block-verdict` to l.77 (it was filed under l.71).
- The pending VK/profile rebake (23/59/62) is known. None of the arguments above depend on the checked-in VK bytes, only on the builder source.

**Batch-shape pushback**: A shares no context with B-D and has now been bundled into seven batches without any change to its inputs. It should not be re-dispatched until `missing.md`'s advisory and upstream inputs exist, and then on its own. B, C and D cohere well: they share the `pow_words` weld, the abi.rs comparison and the native header and body gates.
