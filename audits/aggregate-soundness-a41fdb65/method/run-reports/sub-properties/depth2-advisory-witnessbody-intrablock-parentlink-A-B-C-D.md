# Sub-property Audit Run: depth-2 leaves A-D (advisory coverage, witness-to-body correspondence, intra-block chaining, parent link)

**Batch**: `security-properties.md` l.50 (Proof-system soundness / Vendored proof-system fork integrity / Upstream advisory coverage); l.78 (Aggregate statement binding / Header-field binding / Witness-to-body correspondence); l.80 and l.81 (Aggregate statement binding / Chain continuity / {Intra-block segment and bridge-op chaining, Parent-link binding}).

**Items audited** (coordinator ticks these):
- B (Witness-to-body correspondence: every proof, release batch and bridge operation the fold verifies from a separately supplied witness is bound to the one committed in the block body, or every path that accepts the block checks that correspondence natively): the argument closes on every block-activation path, with one gap, which is already filed. In-circuit, every witness the fold verifies is chained to header fields:
  - Each release-batch proof binds to the bridge-block AIR's per-slot statement PIs.
  - Each bridge op binds through the bridgeOpDigest weld to the block AIR's bridge segments.
  - The block AIR binds to stateRoot, executionRoot and ringRoot, and the bridge-block AIR binds to bridgeRoot.
  - payloadRoot is deliberately not bound in-circuit.
  - Natively, SubmitBlock, admission and ConnectTip each check payloadRoot and re-derive ring, exec, baseFee, state and bridge roots from the body.

  The remaining gap is P2P aggregate ingestion and serving, which ignores the native body verdict. That is the known `issues/plausible/aggregate-acceptance-ignores-native-block-verdict.md`, not re-filed.
- C (Intra-block segment and bridge-op chaining: consecutive proved segments and consecutive bridge operations within a block chain their exiting roots into the next's entering roots, from the parent's roots to the header's final roots): the argument closes, for both the block AIR state-tree chain (`block_tx24.rs:3515-3521`) and the bridge-block AIR registry/nullifier/digest chain (`bridge_block24.rs:1388-1401`, 1683-1712, 1784-1820). Both ends are anchored in the fold (`canonicity.rs:1037-1043, 912, 1134-1141`; `gadgets.rs:165-207`).
- D (Parent-link binding: each block's hashPrevBlock equals the previous id_latest, so the aggregate covers a single header chain): the argument closes. `canonicity.rs:1055-1060` asserts `hashPrevBlock = condition ? inner.id_latest : id_initial` on all 16 limbs. `condition` is tied to height by `new_height = condition·inner_height + 1` (l.1084). `abi.rs:144-160` ties id_initial to the pinned genesis id, id_latest to the indexed tip header and height to the indexed height. The limb encodings agree (`header.rs:152-156` versus the `id_groups` le_sum).

**Items deferred**:
- A (Upstream advisory coverage: each published advisory against Plonky3 or plonky2 is patched or genuinely unreachable in the production configuration): deferred for the eighth time, because completeness cannot be closed.
  - `targets/upstream/` (the pristine bases, current Plonky3 main and `ADVISORIES.md`) still does not exist, and there is no network.
  - The operator notes name only GHSA-vrmm, GHSA-m23j, GHSA-f69f and GHSA-3g92 (`.operator-init-agg.txt` l.6, 7, 11). All four appear among the six dispositions in `prover/validity/vendor/PATCHES.md` l.48-57.
  - I re-checked two of them against the code myself, and both are consistent: m23j at `plonky3/fri/src/verifier.rs:35-39` and 3g92 at `plonky3/merkle-tree/src/mmcs.rs:121-129`.
  - **What would close it**: diff the six-row table against advisory exports for Plonky3/Plonky3, telosnetwork/plonky3, 0xPolygonZero/plonky2 and the Telos plonky2_goldibear fork (or the operator's `ADVISORIES.md`), together with the Plonky3 history after cf7bd91 and the plonky2 history after 0.2.2. Place them under `targets/specie/deps/` and dispatch A alone.

**Items skipped with reason**: none.

**Sub-leaves identified** (argued individually in this run):
- Inside B: `Release-batch statement binding to the release ops` — closes. In the uniform bridge-block circuit (`pipeline.rs:840-909`), for every active slot m the batch proof's chain id, anchor, burn contract, digest and count, plus the VK commitment computed in-circuit from the proof's verifier data, equal the bridge-block AIR's slot-m PIs. D_release is pinned unconditionally. In the AIR (`bridge_block24.rs:1351-1362, 1404-1463`):
  - Every release segment has exactly one BSEL bit set, and only on an active slot. Slots are non-decreasing and contiguous.
  - `count_m` equals the number of releases in slot m, and active slots need count ≥ 1.
  - `digest_m` is the hash chain over (gross, dest, nf) of those releases, seeded with tag, count, network and fork domain.
  - The slot's chain id, anchor, burn contract and VK commitment equal each release's registry-entry chain id, `anchor_state` and committed param words.
- Inside B: `Bridge-op witness binding to block-AIR bridge segments` — closes. The fold welds the bridge-block's `BD_OUT` to the class-selected block-AIR PI `PI_BRIDGE_OP_DIGEST` (`canonicity.rs:819-832`; `gadgets.rs:196-201`). Both sides fold the same leaf, `H(op_w, right)`:
  - `op_w` is (op type, txi, coin slot, gross limbs).
  - `right` is H(coin, nf) for a release, H(cid, cid) for a register, and H(amount, mint commitment) for a lock.
  - Sources: block AIR `bridge_op_digest_of_slots` at `block_tx24.rs:2962-2995`; bridge-block pins 24-34 at `bridge_block24.rs:1600-1636`.

  Under Poseidon2 collision resistance (out of scope), the bridge-block op sequence therefore equals the block-AIR bridge-segment sequence, including order.
- Inside B: `Block-AIR witness binding to header roots` — closes. This rests on the earlier closed weld arguments (stateRoot `canonicity.rs:912`, ringRoot 913, executionRoot 914, bridgeRoot 1141), which I re-read here.
- Inside B: `Native body correspondence on activation paths` — closes.
  - `SubmitBlock` (2851-2857), `VerifyBlockRootsForAdmission` (`node_context.cpp:3887-3921`) and `DeriveCheckedEffects` (3846-3878, on `ConnectTip`) check payloadRoot and re-derive ring, exec and baseFee.
  - The commit sink compares the native state root with the header stateRoot (`block_commit.cpp:248`).
  - `BlockCommit::Connect` compares `BridgeRoot(BridgeOpDigestFromBody)` with the header bridgeRoot.
  - `BridgeState::ApplyBlock` verifies the body's own release proofs, with full b_cnt coverage (`bridge_state.cpp:608-636`).
- Inside B: `Aggregate-as-object correspondence` — does not close. `VerifyStoreAggImpl` stores, adopts and serves a verified aggregate for an indexed header whose body failed or was never seen. This is the known `aggregate-acceptance-ignores-native-block-verdict` (not re-filed).
- Inside C: `Block-AIR state-root chain`. Closes:
  - `CR = r_old` on the preprocessed SGEN row.
  - `CR` is constant except on SMLAST rows, where the segment's computed old root must equal `CR` and the next `CR` is the segment's new root.
  - On the SFIN row, the new root equals `r_new`.
  - Within a segment, the old and new paths share bits and siblings (`INO`/`INN`), so each segment is a single-index replace.
  - SGEN, SMLAST and SFIN are preprocessed, and the class preprocessed commitment is pinned (prior run, `canonicity.rs:830-840`).
- Inside C: `Bridge-block registry/nullifier/digest chain`. Closes:
  - The first row equals the `*_IN` PIs and the last row equals the `*_OUT` PIs.
  - At each `r63` row, the next segment's `REG_IN`/`NULL_IN`/`BD_IN` equal this segment's `REG_OUT`/`NULL_OUT`/`P_TMP2`.
  - Per-segment columns are held across the segment (`S_LOCK..P_TMP1`).
  - Merkle rails tie each segment's in and out roots (lock/release: `REG_IN→REG_OUT`; register: `REG_IN→MID_ROOT→REG_OUT`; release: `NULL_IN→MID_ROOT→NULL_OUT`). NOP and non-release segments are identity on the registry and nullifier roots respectively.
  - The digest step is `P_TMP2(r35) = H(BD_IN, op_leaf)` for active segments and `BD_IN` for NOP, held through `r62`.
  - NOP segments form a suffix (l.1338-1340).
  - The trace height is fixed at 2048 = 32·64 because the stage-1 wrap bakes `degree_bits` as a constant (`wrap.rs:238`). The last row is therefore an `r63` row.
- Inside C: `Fold anchoring of both ends`. Closes:
  - State: `r_old = condition ? inner.r_latest : initial_root` (pinned genesis root, `abi.rs:142`), and `r_new` is welded to the header stateRoot.
  - Bridge (when `bridge_sel`): `PI_REG_IN`/`PI_NULL_IN` equal the carried roots, `BD_IN = 0` and `BD_OUT` is the block digest. The latest roots are the bridge-block outputs, which feed bridgeRoot.
- Inside D: `Limb-order identity of the link`. Closes. The header's `hashPrevBlock` is packed as 16 little-endian u16 pairs (`header.rs:152-156`, `PW_OFF_HASHPREV = 3`). `id_groups[g]` is the le_sum of bits `16·(g%2)..+16` of output word `g/2`. This is the same byte pair, given the little-endian word convention that the target comparison at `canonicity.rs:944-948` also uses. A permuted mapping would make honest chains unprovable, which is a liveness failure, not a soundness one.
- Inside D: `Base-branch exclusion above height 1`. Closes. `condition = 0` forces height 1, and the external verifier requires the height PI to equal the indexed height.

**Context loaded**:
- Docs: AUDIT-GUIDE, SECURITY-ISSUE-TEMPLATE, AVOIDING-FALSE-POSITIVES (skimmed), `security-properties.md` (full), `context/specie/TARGET.md`, `research.md`, `missing.md`, the operator notes (`.operator-notes.txt`, `.operator-init-agg.txt`).
- Prior run logs used as research: `depth2-advisory-version-roots-payloadroot-A-B-C-D.md` (root welds, payloadRoot non-binding) and `depth4-advisory-classsel-weld-dummy-A-B-C-D.md` (advisory dispositions).
- code-locations entries: l.190-230, 321-336, 544-555, 805-810, 1111, 1136, 1178, 1200, 1220-1235, 1267-1270.
- Code read:
  - `prover/fold/specie-fold/src/fold_core.rs` 340-520
  - `pipeline.rs` 820-1060
  - `gadgets.rs` 140-215
  - `canonicity.rs` 815-835, 930-1070, 1120-1145
  - `abi.rs` 100-175
  - `validity/src/air/bridge_block24.rs` 37-203, 540-720, 1285-1480, 1520-1830
  - `block_tx24.rs` 2955-2995, 3490-3525
  - `validity/src/header.rs` 1-170
  - `node/src/node/node_context.cpp` 3843-3947
  - `chainstate/bridge_state.cpp` 600-640
  - grep of `block_commit.cpp`, `coin_state_commit_sink_graft.cpp`, AGG_LAG uses
  - `prover/validity/vendor/PATCHES.md` 40-70, FRI verifier 30-40, MMCS 118-130
  - tests: grep of `bridge_block_air.rs`, `fold_step_weld_negatives.rs`, `bundle_entry_negatives.rs`

## Argument summary

### A. Upstream advisory coverage (deferred)

**Claim.** Every advisory published against Plonky3 or plonky2 (upstream or the Telos forks) is either patched in the vendored code or unreachable in production.

- **Per-advisory half.** This holds for the six recorded dispositions. I re-checked two of them myself:
  - m23j: the query count and per-query round count are checked before any `zip`.
  - 3g92: batch size and row width are checked before hashing.

  Earlier runs re-checked the other four (vrmm, f69f, hj49, vj64).
- **Completeness half.** This cannot be argued from the tree. The operator's four named advisories are a subset of the table, which is consistent but proves nothing about advisories nobody named.
- **To close.** Get the advisory exports, diff them against the table, and for any new entry trace the affected function to a production call site.

### B. Witness-to-body correspondence

**Claim, strongest reading.** For every block covered by an accepted aggregate, the statement attested for each separately supplied witness (block proof, bridge-op witnesses, release-batch proofs, ring and work proofs) is the statement of the body committed in the header. Here "the same" means statement-equivalent, not byte-identical. That equivalence is enforced in-circuit to header fields, or natively by every acceptance path.

**Adversary.** A prover choosing the bundle, the producer body, the batch proofs and the partition of releases into batches.

1. **Release batches → release ops.** See the sub-leaf above. The prover can choose the batch partition and use proof bytes other than the body's. Either way, every in-circuit release is covered by a verified burn statement over its own (gross, dest, nf) under the registered VK, anchor and burn contract. That is statement-equivalent to the body's batches for every release. The partition and the proof bytes are not part of the ledger transition, and payloadRoot's witness leaf (`batch_witness_digest`) is enforced natively.
2. **Bridge ops → block-AIR bridge segments.** The digest weld makes the two op sequences equal. Because `bridge_sel = (digest ≠ 0)`, a block with any bridge leaf must go through the bridge aggregate. Digest-zero cases are l.95's subject.
3. **Block AIR → header roots.** stateRoot, ringRoot and executionRoot come from block-AIR PIs, and bridgeRoot from the bridge-block outputs and the digest. The node compares `id_latest` against the indexed tip header.
4. **Header roots → body, natively.** Every activation path re-derives ring, exec, baseFee, state and bridge roots from the payloadRoot-checked body and verifies the body's release proofs. Two bodies with identical parent state and identical resulting state, ring, exec and bridge roots have the same ledger effect under collision resistance. So on activation, the aggregate's proven transition is the body's transition.
5. **Gap (known).** Aggregates are stored, adopted and served by `VerifyStoreAggImpl` without consulting the native body verdict. An aggregate whose witness body B′ differs from a natively invalid committed body B is still relayed and served as an object. That is a violation under the property's "aggregate as an object" clause. It is filed as `aggregate-acceptance-ignores-native-block-verdict` (filed under l.71; the prior run suggested re-anchoring it to l.77, and l.78 fits equally well).

**Confirming tests (not run, no toolchain).**
- Run `bridge_block_air_full_k32_m4_partitioned` with the slot-m digest PI changed, and expect `verify_trace` to fail.
- Change one release's `dest` in the bridge-block witness only, and expect the fold to fail with a bridge-digest weld conflict at `gadgets.rs:199-200`.
- Functional (known issue): relay an aggregate for a header whose body fails `DeriveCheckedEffects`, and check that `/light/aggregate` serves it.

### C. Intra-block segment and bridge-op chaining

See the three sub-leaves above. I also considered whether the chain could be checked only on the first or last segment. It is not:
- The `CR` carry and the `r63` transition constraints apply on every row and every segment boundary.
- The SMLAST equality applies on every segment's last row.
- The `in_seg` hold prevents a mid-segment swap of the entering or exiting roots.

I also considered reordering. Reordering is caught by the sequential digest, which is welded to the block AIR. Skipping an intermediate root is caught because each segment's entering root is the previous segment's exiting root.

**Negative evidence.** `bridge_block_air_adversarial_negatives` covers value rules, not chain breaks. I found no test that breaks `REG_IN(k+1) ≠ REG_OUT(k)`.

**Confirming test (not run).** Mutate the trace at an `r63` boundary (set the next `REG_IN` to a different valid root) and expect `verify_trace` to fail. Then delete the `l.1398` constraint and expect it to pass.

### D. Parent-link binding

1. **In-circuit link.** `id_in = condition·(inner.id_latest − id_initial) + id_initial` must equal the header's `hashPrevBlock` limbs on all 16 limbs (`canonicity.rs:1055-1060`). `inner.id_latest` is the predecessor's header hash. `id_initial` is carried unchanged (`connect` to `inner_id_initial`).
2. **The whole chain.** `new_height = condition·inner_height + 1`. A base step occurs only at height 1, so an aggregate at height H contains exactly H linked headers. The first header's `hashPrevBlock` is `id_initial`.
3. **Anchoring.** The external verifier requires `id_initial` = the pinned genesis id, `id_latest` = `pow_hash` of the node's indexed tip header, and height = the indexed height (`abi.rs:144-160`). Under BLAKE3 collision resistance, the covered headers are exactly the indexed ancestry of the tip.
4. **Native counterpart.** `AcceptBlockHeader` indexes a header only under an existing `pprev` found by `hashPrevBlock`, and `CheckHeadersAreContinuous` does the same for batches.

**Evidence.** `fold_step_weld_negatives.rs:103` (genesis-id flip) and `bundle_entry_negatives.rs:132` (`HeaderCanonUnmet::HashPrev`). `fold_step_pi_weld_gate.rs:55, 246-255` source-asserts the `assert_zero(delta)`. There is no negative for the recursive branch: a step-2 header whose `hashPrevBlock` is the genesis id rather than the step-1 id. Proposed confirming test: prove step 1 normally, then attempt step 2 with `hashPrevBlock = genesis_id` and expect a copy-constraint conflict.

**Issues filed**: none. B's gap is the existing `issues/plausible/aggregate-acceptance-ignores-native-block-verdict.md`.

**Unanchored findings**: none.

**Out-of-batch findings / out-of-scope observations** (not filed):
- In the bridge-block AIR, `SLOT_LO`/`SLOT_HI` are constrained for lock and register ops only by the digest weld to the block AIR, which zeroes them. That is sufficient today, but the bridge-block AIR alone does not force them to zero. Fragility only.
- The release-batch partition (`b_cnt` grouping) proven in-circuit may differ from the body's partition. As argued above, this is statement-equivalent. Recorded so that l.99 and l.98 auditors do not mistake it for a binding.
- In the bridge-block AIR, `P_TMP3` is both captured and held on row 31 (releases) and row 32 (registers), giving `n = hp_out + P_TMP3`. This is harmless because `P_TMP3` is zero there on those branches. It is deterministic, so it gives the prover no freedom. Readability only.

**Missing from targets**:
- For A, unchanged: advisory exports (GHSA) for Plonky3/Plonky3, telosnetwork/plonky3, 0xPolygonZero/plonky2 and the GoldiBear fork, or `ADVISORIES.md`; the pristine bases at cf7bd91 and 3244adf7; the Plonky3 log after cf7bd91 and the plonky2 log after 0.2.2. Expected under `targets/specie/deps/` or `targets/upstream/`.
- A cargo toolchain (`nightly-2026-10-08`) to run the confirming tests proposed for B, C and D. This is an environment requirement.

**Items to add to enumeration lists** (not applied):
- To `security-properties.md`, under Witness-to-body correspondence:
  - `Release-batch statement binding — each in-circuit release-batch proof's statement (chain id, anchor, burn contract, VK commitment, digest over (gross, dest, nf), count) equals that of the bridge-block release slot it covers, and every release lies in exactly one active slot.`
  - `Bridge-op sequence identity — the bridge-block AIR's op sequence equals the block AIR's bridge segments, through equal leaf encodings folded into the welded bridgeOpDigest.`
- To `failure-modes.md`:
  - `Batch-slot activity flag prover-chosen, so releases are assigned to an inactive slot whose proof is a dummy.` The code passes, via `BSEL·(1−active) = 0` and `Σ BSEL = s_rel`.
  - `Intra-block chain constraint gated on a segment-boundary selector whose period does not divide the trace height, so the last segment's exiting root is never bound.` The code passes, because the height is fixed at 2048 by the baked `degree_bits`.
  - `Parent-link weld on the base branch only, or with the recursive branch selected independently of height.` The code passes.
- To `code-locations.md`:
  - `prover/fold/specie-fold/src/pipeline.rs` `bridge_block_uniform_circuit()` l.839-909: the in-circuit release-batch to bridge-block slot weld.
  - `prover/validity/src/air/bridge_block24.rs` `eval()` l.1351-1463: batch-slot partition, count and digest constraints.
  - `bridge_block24.rs` l.1784-1820: Merkle rail root bindings.
  - `prover/validity/src/header.rs` `pow_words()` l.140-185: hashPrevBlock limb packing.
- To `spec-statements.md`: the release-proof partition definition referenced at `bridge_block24.rs:196-199` ("Def. release proof partition"), if it is not already extracted.

**Ambiguities / uncertainties**:
- I read B's "bound to the one committed in the block body" as statement-equivalence, not byte identity of proofs. Under a byte-identity reading, B fails by design, because payloadRoot (which commits to the batch proof bytes) is deliberately unbound in-circuit (l.77). The native paths still enforce it.
- The known issue's anchor: it fits l.71, l.77 and l.78. The validator may choose.
- The pending VK/profile rebake (23/59/62) is known. None of these arguments depend on the checked-in VK bytes.
- A has now been bundled into eight batches with unchanged inputs. It should not be re-dispatched until `missing.md`'s advisory inputs exist.
