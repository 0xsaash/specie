# Sub-property Audit Run: depth-2 items A-D (advisory coverage, reject-rule correspondence, padding inertness, header identifier derivation)

**Batch**: `security-properties.md` l.50 (Proof-system soundness / Vendored proof-system fork integrity / Upstream advisory coverage); l.71, l.72 (Aggregate statement binding / Block statement binding / {Reject-rule correspondence, Padding inertness and real-prefix binding}); l.74 (Aggregate statement binding / Header-field binding / Header identifier derivation in-circuit).

**Items audited**:
- B (Reject-rule correspondence): argument closes in-circuit for every AIR, fold and proof-verification row of the reject table, and for the native header rules, which are enforced before a header is indexed. It does not close on the node's aggregate-acceptance path. `VerifyStoreAggImpl` verifies, stores, marks verified and adopts a peer aggregate for any indexed header, including `BLOCK_FAILED_VALID` and header-only blocks. So body-level native-only rules (payloadRoot and body/trace correspondence) are never checked where the aggregate is accepted. Filed as `aggregate-acceptance-ignores-native-block-verdict` (Low).
- C (Padding inertness and real-prefix binding): argument closes. In the block AIR, `ISACT` is boolean, constant within a segment and monotone (an active prefix), and forced to 0 after `SFIN`. Every op-class selector sums to `ISACT`, so padded segments have no op, a state-root no-op, and no digest, amount, fee, count or load contribution (`block_tx24.rs:3350-3359, 3363-3406, 3448-3470, 3504-3521, 3551-3636`). The real prefix is bound to the header through `executionRoot` (op digest over active segments), `ringRoot` (coinbase and matured) and the payload-length and load PIs. Signature padding: `IS_REAL` gates the msg, ends and root-set digests (`multi_wots_batch24.rs:412-455`, `block_wots24.rs:618-624`). Bridge padding: `S_NOP` suffix with registry, nullifier and op digest unchanged (`bridge_block24.rs:1330-1400, 1700-1712`). Release slots: inactive ⇒ count 0 and unreferenced; active ⇒ count ≥ 1, verified and welded (`bridge_block24.rs:1352-1437`, `pipeline.rs:878-897`).
- D (Header identifier derivation in-circuit): argument closes. `pow_words` lays out all 98 header limbs in wire order behind `DOM_POW`, zero-padded to 9 Words. Every non-root limb is range-checked to 16 bits and every root and digest limb is decomposed canonically (31 bits plus a `< p` band check). The outer BLAKE3 preimage is `BE32(SPPO) ‖ LE32(292) ‖ header bytes ‖ pow_digest` (348 bytes, 6 blocks, single chunk, correct flags, IV and permutation). `id_latest` is the 16 LE groups of that output, the same encoding the node and Rust verifier use (`canonicity.rs:890-971`, `gadgets.rs:237-251, 298-405, 453-518`; native `header.rs:140-215`, C++ `blake3_pow.cpp:25-105`). The verifier compares `id_latest` with the Rust `pow_hash` of the node's indexed header (`abi.rs:144-147`). Each predecessor id is welded to the next header's `hashPrevBlock` (`canonicity.rs:1054-1061`).

**Items deferred**:
- A (Upstream advisory coverage): deferred for the sixth time, same reason as before. `targets/upstream/` and `targets/specie/deps/` do not exist. There is no network and no advisory export, and no Plonky3 changelog after cf7bd91 or plonky2 log after 0.2.2 is vendored. So the set of *published* advisories cannot be enumerated from the tree, and I do not claim a list from memory. The six recorded dispositions in `prover/validity/vendor/PATCHES.md` were re-checked by earlier runs and nothing in this run contradicts them. A shares no context with B-D and should be dispatched alone once the inputs listed under "Missing from targets" exist.

**Items skipped with reason**: none.

**Sub-leaves identified** (argued individually in this run):
- Inside B: `Header-level native rules precede indexing` — PoW, nBits=ASERT, MTP, future time and versions are enforced in `AcceptBlockHeader` before `AddToBlockIndex` (`chainstate_manager.cpp:78-165`), so any header an aggregate can be verified against has passed them. Closes (the MAX_TARGET in-circuit gap is already filed as `fold-nbits-decode-omits-max-target-bound`).
- Inside B: `Aggregate acceptance consults the native verdict on the covered block` — does not hold. Filed `aggregate-acceptance-ignores-native-block-verdict`.
- Inside B: `Reject-table channel fidelity` — every AIR/fold row I spot-checked has its constraint or weld in the production relation (`BlockWotsAir` with `economics`/`derive_emission`, classed fold with bridge). `EnvelopeViolation` is labelled Native but is pinned in-circuit (`bridge_block24.rs:1469`, `chain_id_fold24.rs:134`). `WeakConfig`/`UnknownVk` name no code at all. Doc drift only (see out-of-scope).
- Inside B: `Native capacity rules are implied by trace capacity` — the bridge-op ceiling (K = 32 slots) follows from the bridge-block AIR's slot count, because a nonzero block bridge-op digest must equal the bridge aggregate's digest. `expiry_height == 0` is rejected in-AIR by `expiry ≥ h ≥ 1`. The body-size rule (MAX_PAYLOAD ≈ 32 MiB) is far above what the 512-signature class plus 4 × (512 KiB proof + 256 KiB VK) release witnesses can serialize, so it is unreachable by any provable block. I estimated this rather than computed it exactly.
- Inside C: `Segment activity is a prefix` — closes (ISACT monotone; tail rows after SFIN inactive).
- Inside C: `Inactive segment is a state no-op` — closes. With `sdcm1 = sicm1 = matc1 = 0`, ONODE and NNODE at `sc1` are 0, so the same empty leaf sits on both sides of the Merkle update and `CR` is unchanged (`block_tx24.rs:3504-3521`).
- Inside C: `Real-prefix count bound to commitments` — closes. Active non-coinbase ops feed the exec digest, which is welded to header `executionRoot` (`canonicity.rs:914`). Coinbase count `has2` is tied to `SCB2` at segment 1 and to the ring leaf. Active deletes equal real signature groups through the owner/root-set and msg digests. Block bridge ops equal bridge-AIR active segments through the bridge-op digest.
- Inside C: `Signature-slot padding inert` — closes (IS_REAL boolean and group-constant; digests skip non-real groups).
- Inside C: `Bridge and release-slot padding inert` — closes (S_NOP suffix; slot partition monotone; active/count/inverse constraints; fold verification gated by the active flag, with an inactive slot unreferenced).
- Inside D: `Limb canonicity` — closes (16-bit `split_le` on scalar and digest limbs, `c_canonical_msg_word` on root and pow-digest limbs).
- Inside D: `Full-field coverage and order` — closes (limb offsets 1..98 match `off::*` and the spec table; DOM excluded from the BLAKE3 bytes; tail zeros forced).
- Inside D: `In-circuit BLAKE3 matches BLAKE3` — closes by static reading (IV, message permutation, rotations 16/12/8/7, CHUNK_START/CHUNK_END|ROOT flags, counter 0, last block length 28). No KAT was run.
- Inside D: `Native id computations agree` — closes (Rust `Header::pow_hash` = C++ `PowHash` = circuit).

**Context loaded**:
- Docs: AUDIT-PROCESS (skimmed), AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (first half), SECURITY-ISSUE-TEMPLATE; `security-properties.md` header and l.1-90; `context/specie/TARGET.md`; `missing.md`.
- Spec statements: #header-fields-and-versions, #header-word-roots-canonical, #header-identifier-def, #payload-commitment-def, #capclass-selection-pinned, #nbits-decode-def, #reasons-outside-enums-native-header, #aggregate-diagnostics, #proof-coverage-remark, #rr-light-client-enforcement, #rrc-*, #modp-*, #vbfm-*, #nci-*, #rcov-*. Spec tex: def:word, def:header, def:hdrid, def:powdigest, def:pow, rule:bodysize.
- Failure modes: l.185-245 (class, weld, block statement, padding l.218, header binding l.219-233, native premises l.234-240, PoW l.241-245), l.136 (in-circuit BLAKE3).
- Target docs: `docs/reject-reasons.md` (full).
- Code (prover): `fold/specie-fold/src/canonicity.rs` 380-445, 676-1180; `gadgets.rs` 48-51, 140-251, 255-518; `abi.rs` 60-175; `pipeline.rs` 178-187, 839-935; `vk.rs` 288-345; `validity/src/header.rs` 18-230; `air/block_tx24.rs` 3290-3700, 4056-4090; `air/block_wots24.rs` 1-60, 280-410; `air/multi_wots_batch24.rs` 405-455; `air/bridge_block24.rs` 1325-1470, 1685-1712; `air/chain_id_fold24.rs` 120-140; `bridge_verify.rs` 30-110, 240-330.
- Code (node): `chainstate/blake3_pow.cpp`, `chainstate/block.cpp` 1-80, `chainstate/chainstate_manager.cpp` 41-170, `node/node_context.cpp` 2785-2880, 4088-4160, 4296-4625, `p2p/net_processing.cpp` 1561-1570, 1990-2000, 3230-3245, 3359-3420, 4155-4170, `chainstate/block_prescreen.hpp`, `consensus/bridge_op_ceiling.hpp`, `consensus/consensus_constants.h`.
- Earlier run logs (research only): `depth4-advisory-authheight-basefee-nativepremise-A-B-C-D.md` (native-premise D.1-D.5), `depth2-forkint-children-cyclic-vd-basecase-A-B-C-D.md` §B. Issues consulted, not re-filed: `aggregate-serving-selects-by-store-presence-not-verification`, `producer-stores-and-folds-on-unverified-aggregates`, `fold-nbits-decode-omits-max-target-bound`, native-circuit `block-air-op-class-selectors-witness-not-vk-fixed-...` and `block-air-matured-insert-position-unconstrained-exec-root-off-p5`.

## Argument summary

### A. Upstream advisory coverage (deferred)

Claim: every published advisory against Plonky3 or plonky2 is patched or unreachable in the production configuration. The patched-or-unreachable half was argued for the six recorded GHSA dispositions by earlier runs, and nothing read here contradicts them. The "every published advisory" half needs the advisory set as input. The tree vendors no changelog past the bases and no GHSA export, and there is no network. Deferred honestly. No new partial argument was added.

### B. Reject-rule correspondence

**Claim (strongest reading).** For every reject rule R the node applies to a block, and every block b violating R, no aggregate covering b is accepted by any node path that accepts aggregates: P2P AGGPROOF ingestion, producer output, light-serve and RPC. Either the aggregate's composed relation excludes b, or the path runs R natively on b before accepting.

**B.1 Rule inventory.** Sources: `docs/reject-reasons.md` (variants of `RejectReason`, `BlockReject`, release and registration enums), the spec's "Failures outside the numbered enums" (#reasons-outside-enums-native-header), and the node's actual reject sites: `AcceptBlockHeader`, `SubmitBlock` 2785-2880, `block_prescreen.hpp`, ledger gate, `BridgeState::ApplyBlock`, `DeriveCheckedEffects`.

**B.2 In-circuit rows.** Transaction rows marked AIR and the block rows (`CoinbaseWrongEmission`, `InputReusedInBlock`, `CoinbaseBadSalt`, `ReleaseAtRampHeight`, `BridgeTxNotLast`) are constraints of `BlockWotsAir::eval → eval_layout::<false>`, which is the relation the class wrapper key authenticates (ticked siblings l.65/l.66). The "AIR and fold" rows have their welds in the classed fold:
- `BaseFeeWrong`: `canonicity.rs:1157-1182`, ticked l.69.
- `MaturedCountMismatch`: ring leaf welds 880-888.
- `ExecRootMismatch`: `pow_words[EXECROOT] == op_digest`, 914.
- Bridge rows: `c_bridge_fold_weld`, gated by a nonzero block digest.
- Release rows: `pipeline.rs` `gated_eq` on vk_commit, chain, anchor, burn contract, digest and count, plus `d_rel` preprocessed pin.

`EnvelopeViolation`, documented as Native, is in fact pinned in-circuit: `bridge_block24.rs:1469` (`cmp_en · (cfg − ENVELOPE_VERSION_V1)`) and `chain_id_fold24.rs:134`. Capacity rules (bridge-op ceiling, class) follow from trace capacity plus digest equality. Expiry zero is excluded by `expiry ≥ h ≥ 1`.

**B.3 Native header rules.** PoW, nBits = ASERT, MTP, future time, format and rules version. `AcceptBlockHeader` enforces these before `AddToBlockIndex`, and `DeriveAggVerifyInputs` reads only indexed headers. So every header an aggregate is verified against has passed them. Residue: the in-circuit `MAX_TARGET` gap, already filed.

**B.4 Native body rules (the gap).** These rules are checked only at `SubmitBlock` and connect: payloadRoot (and through it, body-to-trace correspondence), body parse and grammar, `UnsupportedTxVersion`'s wire half, body size, and the matured-position rule (P5) that the AIR does not constrain (native-circuit, known). The aggregate binds none of them, by documented design. The node's aggregate acceptance path, `VerifyStoreAggImpl` (`node_context.cpp:4507-4610`, reached from AGGPROOF at `net_processing.cpp:3394`), resolves the peer-chosen ancestor with `LookupBlockIndex`. It applies no `IdxFailed`, `BLOCK_HAVE_DATA` or connected-status check, then verifies, stores, adds the ancestor to `m_agg_verified_ancestors` and calls `NoteAggregateAdopted`. The downstream by-hash serving path (`HeldAggregateForBlockHex`) then serves it. The step "native check on the acceptance path" therefore fails for body-level rules. Filed as `aggregate-acceptance-ignores-native-block-verdict`.

This is distinct from the already-filed serving issue, which concerns *unverified* bytes. The bytes here verify. Activation is unaffected: `ConnectTip` still needs `OnConnect` (prior run D.1).

**B.5 Other acceptance paths.**
- Producer output: stored unverified, already filed (`producer-stores-and-folds-on-unverified-aggregates`). The producer folds only its own active chain, whose blocks were natively connected.
- Light-serve without an argument (`ActiveAggregateBytes`) and GETAGGTIP serve only the active chain.
- GETDATA for `MSG_AGGPROOF` returns NOTFOUND, so INV relay of a failed-block aggregate does not let peers fetch it.

**B.6 Confirming tests (not run).**
- Unit: mark an indexed header failed, call `VerifyAndStoreAggregate` with a KAT aggregate for it, and expect rc 0 today.
- Functional: answer a pull with an aggregate for a sibling header whose payloadRoot is bad.
- Mutation guard for the B.2 claims: remove `canonicity.rs:914` and expect `aggregate_kats` and `aggproof_rule_e2e` to still pass. If they do, that is an evidence gap worth recording.

### C. Padding inertness and real-prefix binding

**Claim.** In every component the aggregate composes, rows beyond the real prefix carry no effect. The real prefix itself is fixed by commitments the aggregate exposes (header roots) or welds (digests), not by a free selector, so no real item can be marked as padding without changing a header-bound commitment.

**C.1 Block AIR segments.**
- `ISACT` is boolean (3351). It is constant within a segment: `(1−smlast)(ISACT' − ISACT)` (3352). It cannot rise after a fall: `smlast(1−ISACT)ISACT'` (3353). It is 0 after `SFIN` (3354).
- `DEL+INS+SLOCKW+SREGW+MAT = ISACT` (3360), so an inactive segment has every op selector 0. That gives `OUT = 0` (3374), `SRELW = 0` (3363), `STXS = 0` (3406) and `STXE = 0` via `stxe(1−out−sdel)=0` (3376). `SCB` (preprocessed, segment 0) and `SCB2` force `INS = 1` (3380, 3343), so coinbase segments are active.
- State no-op: `ONODE'·sc1 = sdcm1·ia·o` and the `NNODE` analogue (3504-3508) give empty-to-empty at the same path, so `CR` is unchanged (3509-3521).
- Accumulators are gated by op selectors or by `ia` (amount buckets 3551-3563, `IAMT`/`NIN`/`NOUT`/`OSUM` 3565-3585, `SEGACC`/`NINACC`/`RELACC`/`VSACC` 3622-3636, `g_dacc`/`g_feed`/`g_owd` at 3812/3863/3877). Index witnesses `IDXLO_W`/`IDXHI_W` are forced 0 when inactive (3465-3466).
- Tail rows past the segment region have zero preprocessed selectors and inherit `ISACT = 0`.

**C.2 Binding of the real prefix.**
- The exec digest folds every active non-coinbase op and is welded to header `executionRoot` (`canonicity.rs:914`). The header is bound to `id_latest` (D).
- `has2` is tied to `SCB2` (3345) and into the ring leaf (fold 880-888).
- Matured count goes through `MAT2ACC`/`has2mat` and the ring leaf.
- Payload length and load PIs come from the same accumulators and are carried for base-fee chaining.
- A real body op marked inactive therefore yields a different `executionRoot`, which only native body checks compare against the body. That is the payloadRoot non-binding sibling l.78, not a padding defect.

**C.3 Signature slots.** `IS_REAL` is boolean and group-constant (`multi_wots_batch24.rs:412-416`). The ends, msg and root-set digests advance only on real groups (426-455; `block_wots24.rs:618-624`) and are welded to the block AIR's `owner_digest`/`msg_digest` PIs. Equal fold digests imply equal sequences, so the number of real signature groups equals the number of active deletes. Non-real groups are inert.

**C.4 Bridge-block AIR and release slots.**
- `S_NOP` is a suffix (1337-1339). Registry, nullifier and bridge-op digest pass through (1400-1401, 1709).
- Batch slot rules: `bm·(1−active)=0`, `(1−active)·count=0`, `Σbm = s_rel`, `active·(1−count·inv)=0`, `BCNT` final equals count, digest accumulated per slot (1352-1437), and the slot step is non-decreasing (1361-1379).
- Fold: batch proof checks are gated by `active` (`pipeline.rs:884-897`). An inactive slot's free proof is never referenced.
- Inside the stand-in batch AIR (`bridge_verify.rs:283-330`), padding is likewise an active prefix starting active, with count equal to the active rows and the digest folding only active rows. Production release proofs come from registered foreign verifier keys, whose internals are the bridge-release audit's concern.

**C.5 Confirming tests (not run).**
- Set `ISACT = 0` on a real delete segment while keeping the honest exec digest. Expect a constraint failure (exec fold or owner digest).
- Use a non-monotone `ISACT` pattern (1,0,1). Expect a failure at 3353.
- Set `IS_REAL = 0` on a real signature group. Expect a msg-digest mismatch.
- Put `S_REL` after `S_NOP` in the bridge-block trace. Expect a failure at 1339.
- Use `active = 0` with `bm = 1`. Expect a failure at 1359.

### D. Header identifier derivation in-circuit

**Claim.** For every fold step, `id_latest` equals `hashPow` of a 292-byte header whose every field is the corresponding in-circuit value. The Word roots enter as canonical residues, so no header byte string other than the canonical one matches, and each predecessor id is the next header's `hashPrevBlock`.

**D.1 Limb layout.** `pow_words[0] = DOM_POW` and limbs 99..107 are zero (`canonicity.rs:890-896`). Offsets match the spec table: NVERSION 1, HASHPREV 3, payloadRoot 19, nTime 35, NBITS 37, nNonce 39, STATEROOT 41, RULESVERSION 53, extraNonce 55, RINGROOT 59, EXECROOT 71, BRIDGEROOT 83, BASEFEE 95 (`header.rs:37-45`). All 98 field limbs are present.

**D.2 Canonicity.**
- Scalar and digest limbs: `split_le(·,16)` at 897-900 and again in the combiner.
- Root limbs (41-52, 59-94) and the 12 pow-digest limbs: `c_canonical_msg_word` = `split_le(·,31)` plus `c_assert_lt_p_band`. The band forbids bits 24-30 all set with a nonzero low part, i.e. values ≥ p = 2^31 − 2^24 + 1, and allows p − 1. This matches the native `x >= ORDER → None` and the C++ `>= 0x7F000001 → nullopt`.

**D.3 Byte stream.** LE bytes per 16-bit limb (digest bytes `u[2i], u[2i+1]`) and 4 LE bytes per root limb reproduce `Header::serialize` exactly. The prefix is `BE32(0x5350504F) ‖ LE32(292)`, followed by 48 bytes of pow digest. Total 348 bytes = 6 blocks with last length 28. The first block carries CHUNK_START and the last CHUNK_END|ROOT, with counter 0, matching single-chunk BLAKE3 (`gadgets.rs:365-385, 453-518`). Compression uses the standard IV, message permutation and G rotations. `c_u32_add` takes at most 3 terms with 18-bit split carries and has boolean inputs throughout (split_le outputs, constants, XOR via `x + y − 2xy` on booleans).

**D.4 Field welds into the preimage.**
- stateRoot = `new_root`, ringRoot = `ring_q_new`, executionRoot = `op_digest` (911-914).
- bridgeRoot = `c_bridge_root(...)` (1141).
- baseFee = class-selected `PI_FEE` with the upper limbs zero (920-927, 1177-1180).
- nBits feeds `c_nbits_to_target` and the PoW comparison.
- Versions are pinned (901-909).
- hashPrevBlock = `select(condition, inner id_latest, id_initial)` (1054-1061).
- payloadRoot, nTime, nNonce and extraNonce are free but hashed, so they are fixed by the id.

**D.5 Consumer side.** `abi.rs:144-147` recomputes `tip_id = hdr.pow_hash(...)` from the node-supplied indexed header and compares it with PIs `[2RW+GW .. 2RW+2GW)` through `id_groups_kb`, the same 16 LE 16-bit groups as `le_sum(out[g/2][16(g%2)..])`. A non-canonical header gets `pow_hash = None`, so rc 5 (no sentinel id). C++ `GetHash` returns the null id for such headers, and `AcceptBlockHeader` rejects a null id. The production builder is the classed lane. The direct lane (`build_cyclic_ivc_canonicity_direct`), which lacks a ringRoot weld, is reachable only through `derive_fold_fixed_point`, whose callers are tests and testkit.

**D.6 Confirming tests (not run).**
- Flip one byte of payloadRoot in the header passed to `specie_verify_aggregate` with a KAT aggregate. Expect rc 5.
- Mutate `c_pow_hash_combiner` to start at limb 2 (dropping formatVersion's low limb). Expect `aggregate_kats` to fail on id mismatch.
- Witness a root limb as x + p in its 31-bit decomposition. Expect the band check to fail.

**Issues filed**: `aggregate-acceptance-ignores-native-block-verdict` (Low).

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- `docs/reject-reasons.md` and `docs/security/REJECT-REASON-CHANNELS.md` list `WeakConfig` and `UnknownVk`, which exist nowhere in the code. They also label register `EnvelopeViolation` "Native" although the envelope version is pinned in the bridge-block AIR and `chain_id_fold24`. Doc drift. `ci/check_reject_channels.sh` only checks that enum variants are named, so stale extra rows pass.
- `build_cyclic_ivc_canonicity_direct` (test-only lane) does not weld ringRoot into `pow_words` and pins bridgeRoot to a genesis constant. Harmless while test-only, but a hazard if the lane is ever revived.
- `c_blake3_pow` (single-compression, "unused in production") is still exported from `gadgets.rs`. Failure mode l.222 watches for it. No production caller found.

**Items to add to enumeration lists** (not applied; for the coordinator):
- To `security-properties.md` (under Block statement binding / Reject-rule correspondence): `Aggregate acceptance respects the native verdict — no node path stores, marks verified, adopts or serves an aggregate whose covered block is BLOCK_FAILED_VALID or has not passed native connect, because body-level reject rules are native-only.`
- To `failure-modes.md` (under native premises): `Aggregate acceptance keyed on block-index presence only (peer-chosen ancestor resolved by LookupBlockIndex), with no check of the block's native status, so a verified aggregate for a natively rejected or header-only block is accepted and served.`
- To `failure-modes.md` (under reject-channel evidence): `Reject-channel table rows naming enum variants or checks that no longer exist, or mislabelling the channel, accepted by a check that only verifies every live variant is named.`
- To `code-locations.md`: `node/src/node/node_context.cpp` `VerifyStoreAggImpl` (4507-4610), `NoteAggregateAdopted` (4088-4113); `node/src/p2p/net_processing.cpp` AGGPROOF handler (3359-3420); `prover/validity/src/air/multi_wots_batch24.rs` IS_REAL gating (405-455); `prover/validity/src/air/bridge_block24.rs` batch-slot and NOP constraints (1325-1470, 1685-1712); `prover/validity/src/header.rs` (pow limb layout constants and native `pow_hash`); `node/src/chainstate/blake3_pow.cpp`.
- To `spec-statements.md`: `#powdigest-def` (def:powdigest, spec.tex l.1271: limb stream, canonical roots, 9 Words, fold); `#pow-hash-def` (def:pow, spec.tex l.1288: outer BLAKE3 preimage and LE target comparison); `#word-canonical` (def:word, spec.tex l.153); `#bodysize-rule` (rule:bodysize, spec.tex l.1207).

**Missing from targets**:
- For A, unchanged from earlier runs: GHSA/advisory exports for Plonky3/Plonky3, telosnetwork/plonky3 and 0xPolygonZero/plonky2 (or the operator's `ADVISORIES.md`), the Plonky3 log after cf7bd91 and the plonky2 log after 0.2.2, and the pristine bases. Expected under `targets/specie/deps/`.
- A build toolchain (cargo nightly-2026-10-08, CMake/GCC) to run the confirming tests listed in B.6, C.5 and D.6. This is an environment requirement.

**Ambiguities / uncertainties**:
- B's "acceptance path" is read to include P2P aggregate ingestion and by-hash serving, not only block activation. If the coordinator scopes it to activation, B closes (activation always runs `OnConnect`), and the filed issue moves to l.78's "every acceptance path that relies on the aggregate".
- The earlier run (depth4 D.4) treated the light-serve angle as part of the filed serving issue. The new issue argues a distinct root cause in the acceptance decision. The validator should decide whether to merge them.
- C's "committed counts" is read as the counts implied by header-bound commitments (executionRoot, ringRoot, bridgeRoot) and digest welds, since the header carries no explicit counts. Body counts are bound only natively through payloadRoot (sibling l.78).
- The body-size reachability estimate in the B sub-leaf is an approximation and was not computed exactly.
- The pending VK/profile rebake (23/59/62) is known and does not affect these arguments.
