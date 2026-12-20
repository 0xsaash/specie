# Sub-property Audit Run: Released coin, batch partition, release outcome classification, component PI weld completeness

**Batch**: `security-properties.md` → Bridge operation agreement → Release agreement → children at lines 110–112, plus Soundness → Public-input completeness → child at line 146.

**Items audited** (one entry per dispatch label):
- A (Released-coin agreement): the argument closes. Native and circuit derive the same salt `h2(nf,[BSLT,0^11])` from the raw `nf`, the same commitment `C(net,dest,s)`, the same slot (the wire `idx` on both sides) and the same op-4 leaf `h2([4,n_tx,idx_lo,idx_hi,a_lo,a_hi,0^6], h2(C_rel,nf))` over the wire gross. In-circuit, the block AIR's inserted commitment is tied to the bridge AIR's derivation through the welded `bridgeOpDigest` leaf (`bridge_block24.rs` pipe steps 28–33; `block_tx24.rs:3787-3807`; `gadgets.rs:c_bridge_fold_weld`).
- B (Batch atomicity and partition agreement): the argument closes for the attested release effects. Natively, both the parser and `ApplyBlock` require Σ`b_cnt` = `n_rel`, each `b_cnt` ≥ 1, `m` ≤ 4, contiguous slices in wire order and one chain per slice. In the bridge AIR, `BSEL` is one-hot over releases, `BSEL_m ⇒ active_m`, `active ⇔ count ≥ 1`, slot numbers never decrease, and each batch's digest and count are folded in trace (= wire) order and welded to that batch's verified proof. One gap remains: the circuit never binds the *wire* partition or proof bytes. That is the spec-sanctioned body-variant case already recorded by earlier runs, so it is not re-filed (see Ambiguities).
- C (Release verification outcome classification): the argument closes. Every outcome fixed by the block and its parent maps to a reject: `BadReleaseProof`/`NotRegistered` → `VALUE_FAIL`, and gate or state errors → `BRIDGE_MISMATCH`. Every local fault maps to `RELEASE_VERIFY_UNAVAILABLE` → `ENGINE_POISONED`: ABI rc < 0, a missing verifier with `require`, a registered chain with no reg words or anchor, and `Internal`. Each ABI rc < 0 path that could be reached from block bytes is pre-empted by an equivalent C++ check. The single known exception (registry-full registration → `Internal`) is already filed, and it is unreachable.
- D (Component public-input weld completeness): the soundness half closes. I enumerated every production fold composition: the STARK→plonky2 wraps, the classed fold step, stage-2 uniform bridge, the compressed bridge wrap, and the inner cyclic proof. For each one I accounted for every public input of every verified component: welded, re-exposed, gated-welded under an AIR-bound gate, or bound inside its own AIR and not relied on by the node. No public input the node relies on is welded to nothing. The "explicitly waived" half does not hold, because the production compositions have no recorded waivers. That gap is already filed as `production-fold-compositions-outside-graph-pi-weld-gate.md` and is cross-referenced here, not re-filed.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Released-coin hash binding across AIRs` — the block AIR leaves the release segment's owner and salt lanes free. They are fixed only by collision resistance through the bridge AIR's coin hash chain (steps 28→29→30→31) and the gated `bridgeOpDigest` weld. Argument closes: `bridge_sel` is non-zero whenever a release exists, except in the case where Poseidon2 outputs all zeros.
- Inside A: `Net agreement under the F_FEE clamp` — native `net = G − max(F_FEE, ⌊2bps·G/10^4⌋)` and AIR `INO = G − ⌊…⌋` agree on the accepted domain. This rests on the const assertion cited by the earlier fee run. Argument closes.
- Inside B: `Releases contiguous in the bridge AIR` — the `BDIFF` monotonicity is enforced only between consecutive release segments. Contiguity of the release run comes from leaf-sequence equality with the block AIR (releases trail; `stxs·anyrel = 0`) and NOPs being tail-only (`r63·s_nop·(1−n(S_NOP))`). Argument closes.
- Inside B: `Inactive slot carries no releases` — `bm·(1−active)=0` and `(1−active)·count=0` (`bridge_block24.rs:1354-1359`), so a release cannot be placed in a slot whose proof the stage-2 circuit skips. Argument closes.
- Inside B: `Wire partition / proof bytes not bound in-circuit` — circuit effects equal native effects for any valid partition. A block whose committed witnesses are invalid while another valid partition exists is provable but natively rejected. This is the spec-sanctioned body-variant case (§sec:bridgeinwire "One set of release effects can have different valid batch partitions, proof witnesses and payload roots"). Left open as an ambiguity.
- Inside C: `Inner-caught verifier panics classified as reject` — `decode_proof_canonical` and `verify_supplied_wrap` catch panics internally and return Malformed/ProofOrVkRejected (rc>0 → condemn). The outer ABI catch returns −3 (local). The inner panics are functions of proof and VK bytes: the plonky2 verifier path uses no rayon or global pool, so I found no environment-dependent panic. Reject is therefore the correct class. The residual risk is a native panic on a proof the recursive verifier accepts, which is unticked item 105 (native/recursive proof-shape agreement). Argument closes, with that dependency.
- Inside D: `Gated welds have AIR-bound gates` — the welds that may be skipped are gated by `bridge_sel = ¬allzero(block PI_BRIDGE_OP_DIGEST)`, the batch `active` PI (boolean, implied by `BSEL`) and the cyclic `condition`. Each gate is fixed by a bound value, so a skipped weld only waives values nothing relies on. Argument closes.

**Context loaded**:
- Docs: AUDIT-GUIDE, issue template, AVOIDING-FALSE-POSITIVES (head), TARGET.md, the security-properties main paragraph and lines 95–160.
- Failure modes: lines 225–255 (released-coin, partition and outcome-classification families), 305–320 (PI weld families), 365–375, 425–435 (ABI panic mapping).
- Spec statements: `#def-release-coin`, `#release-batch-atomicity`, `#release-exec-leaf`, `#relayedextra-witness-section`, rule:bridgein(1) text (line 381), transition order (line 559); spec tex 880–990.
- Earlier runs (research only): `release-domain-nullifier-reserve-fee-children.md`, `release-bridgetree-bridgeroot-capload-children.md`, `ringdepth-execleaf-execfold-bridgeopdigest-children.md`, `insert-order-root-padding-children.md`. Issues: `production-fold-compositions-outside-graph-pi-weld-gate.md`, `native-registry-full-registration-classified-local-fault-not-reject.md`.
- Code read:
  - Native: `node/consensus/poseidon2_w24.hpp` (commitment, salt, released coin), `node/consensus/exec_root.hpp`, `node/src/consensus/bridge_release_gate.hpp`, `node/src/chainstate/block_transition.cpp`, `node/src/chainstate/bridge_state.cpp:576-760`, `node/src/chainstate/block_commit.cpp:66-260`, `coin_state_commit_sink_graft.cpp:345-400, 480-500`, `node/src/tx/transaction.cpp` (`ReadBridgeInSections`, reg params, `IsCanonicalWord`), `release_batch.cpp:EncodePlacedAbiReleases`, `release_verifier.hpp`, `release_verifier_fold.cpp`, `node_context.cpp:470-485, 2693-2760, 3992-4015`, `init.cpp:347-372, 424-510`.
  - Rust and circuit: `prover/fold/specie-fold/src/abi.rs:24-34, 673-739`, `screen.rs` (all), `vk.rs:60-224, 288-350`, `encoding.rs:62-72`, `prove.rs:806-880, 1040-1130`, `pipeline.rs:50-130, 839-920, 1030-1050, 1248-1265`, `canonicity.rs:676-1206`, `gadgets.rs:140-235`, `wrap.rs:55-155, 201-260, 595-683`, `bin/gen_fold_vk.rs:22-90`. Also `prover/validity/src/hash.rs:100-160`, `state_machine.rs:157-204`, `tx_wire.rs:52-59`, `air/bridge_block24.rs` (PI layout; segment holds; batch, BSEL, BDIFF and active constraints; pipe steps 24–37; temp-register capture; NET range rows), `air/block_tx24.rs` (PI layout 2810-2837; commitment rows 3477-3497; TXIDX/slot 3387-3468; leaf 3787-3830; release fee/net 4420-4492), `air/block_wots24.rs:373-374`.

## Argument summary

### A — Released-coin agreement

**Claim (strongest reading).** For every post-ramp release r with wire fields `(chain_id, a, dest, nf, idx)` in a block at height h, the following holds against a producer, relayer or prover choosing any witness. The node inserts exactly `C_rel = h2(h2(amount_word(net), dest), h2(nf,[BSLT,0^11]))` with `net = a − release_fee(a,h)` at slot `idx`, and folds `leaf = h2([4, n_tx, idx_lo, idx_hi, a_lo, a_hi, 0^6], h2(C_rel, nf))` into `executionRoot` and `bridgeOpDigest`. The aggregate is satisfiable only if the block AIR inserts the same commitment at the same slot and folds the same leaf.

1. **Native derivation.**
   - `CheckRelease` (`bridge_release_gate.hpp:63-84`) computes `net = gross − specie_release_fee(h,gross)` and `coin = DeriveReleasedCoin(net, dest, nf)`.
   - That calls `bridge_released_coin_12` → `bridge_derived_salt_12(nf)` = `h2(nf, [0x42534C54, 0^11])`, then `commitment_12(net, dest, s)` = `h2(h2(amount_word(net), dest), s)` (`poseidon2_w24.hpp:134-150, 182-194`).
   - The salt uses the raw `nf`, not the chain-separated key, which matches spec Def. release (tex 918-926).
2. **Native slot and leaf.**
   - `AppendBodyOps` (`block_transition.cpp:76-84`) pushes `{OP_BRIDGE_RELEASE, eff.coin, r.nf, txi = n_tx, r.index, r.gross}`.
   - `op_word` (`exec_root.hpp:48-60`) sets limbs 2/3 = `idx & 0xFFFF`, `idx >> 16` and limbs 4/5 = gross 16-bit limbs. The gross is ≤ MAX_RELEASE_AMOUNT < 2^32, so no bits are lost. The right child is `h2(coin, nf)`.
   - `BuildPlacedBlock` inserts `(coin, r.index)` as a trailing outputs-only transaction (`:140-176`). `r.index` is the wire slot, range-checked `< LEDGER_CAPACITY = 2^30` at parse (`transaction.cpp:705`), and `ApplyPlaced` enforces P3 emptiness.
3. **Bridge AIR derivation** (`bridge_block24.rs:1609-1633`; trace 904-924; capture 1668-1714):
   - Step 28: `P_TMP2 ← H(AUX_WORD=nf, [BSLT])`.
   - Step 29: `P_TMP1 ← H([NET_LO,NET_HI,0^10], DEST)`.
   - Step 30: `P_TMP1 ← H(P_TMP1, P_TMP2)`, which is `C_rel`.
   - Step 31: `P_TMP3 ← H(P_TMP1, nf)`.
   - Step 33: leaf `H([4, TXI, SLOT_LO, SLOT_HI, AMT_LO, AMT_HI, 0^6], P_TMP3)`.
   - `NET_LO/HI` are zero off releases (`:1486`) and 16-bit range-checked via the comparator decomposition rows (`:2011-2023`).
   - All of these columns are segment-constant (`for col in S_LOCK..P_TMP1` hold, `:1384`). So the AMT that enters the leaf (step 33) is the AMT folded into the batch digest (step 35) and debited (rows 36-39). That AMT is the gross the release proof attests.
4. **Block AIR side** (`block_tx24.rs`):
   - On release segments, `INO` (amount lanes) = `G − F` via `g_rel0` (`:4445-4452`).
   - The row-1 commitment `oo` is the inserted coin, with the same cell feeding the insert path.
   - `RELPAIR = perm(oo ‖ NF)` (`:3787-3790`) is the leaf's right child under `srel` (`:3791-3796`).
   - `leaf_in` = `[op_type(=1+3 for srel⇒sins), TXIDX, IDXLO_W, IDXHI_W, RELG_LO, RELG_HI, 0^6] ‖ RIGHTB` (`:3797-3807`).
   - `IDXLO_W/HI_W` equal the path-bit accumulation for every `sopw` row, which includes releases (`:3448-3468`). So the leaf's slot is the insertion slot.
   - `TXIDX` = number of transaction starts, and releases trail (`:3387-3413`), so it equals native `n_tx`.
5. **Cross-AIR tie.**
   - BDACC folds the same `leaf` on release rows and is exposed as `PI_BRIDGE_OP_DIGEST`.
   - The classed fold reads that PI (`canonicity.rs:823-831`). `c_bridge_fold_weld` requires `agg.BD_OUT = block_digest` whenever it is non-zero (`gadgets.rs:188-195`). The stage-1 bridge AIR's `BD_OUT` is the fold of its step-33 leaves.
   - By collision resistance of the MD-style fold, the leaf sequences are equal. So `(oo, NF)` = (bridge `C_rel`, bridge `nf`), `(IDX, TXIDX, RELG)` = (bridge SLOT, TXI, AMT), and therefore `INO = NET` and `owner = DEST`.
   - Bridge `nf`/`dest`/`AMT` are the values folded into the batch digest, which is welded to the release proof's PI (`pipeline.rs:887-892`).
6. **Header tie.** Block AIR `DACC` → `PI[42..54]` → header `executionRoot` (`canonicity.rs:921`). The node recomputes `executionRoot` from the wire body. The circuit's leaf therefore uses the wire slot and wire gross, which completes "binding the wire gross amount".

Failure-mode cross-check:
- Net vs gross: commit uses net on both sides; leaf and debit use gross on both sides.
- Raw nf vs chain-separated key for the salt: raw on both sides.
- Slot/tx_index/leaf: identical.
- Zero released commitment: not reachable (hash output; no special case on either side).

Confirming test: run `conformance/execution_kats.json` `bridge_release_sample` and `bridge_release_gross_rounding_pair` through `exec_root.hpp:op_leaf` and the bridge AIR trace builder. Then mock-prove a block with a release at slot ≥ 2^16 and gross ≥ 2^16, and assert that the native `PlacedBlock` commitment equals the AIR's `oo` on the release segment.

### B — Batch atomicity and partition agreement

**Claim.** The node accepts only if the witness counts partition the release section exactly, contiguously and in wire order, with one chain per batch, and each batch's proof attests exactly its slice in order. The circuit accepts only if its batch assignment is a contiguous ordered partition into proof-attested batches with the same per-batch chain uniformity.

1. **Native.**
   - Parser `ReadBridgeInSections` (`transaction.cpp:689-757`) requires `1 ≤ n_rel ≤ MAX_BRIDGE_PROOFS`, `1 ≤ m ≤ 4`, each `1 ≤ b_cnt ≤ MAX_BRIDGE_PROOFS`, and `Σ b_cnt == n_rel`.
   - `ApplyBlock` re-checks the same (`bridge_state.cpp:607-623`) and slices `releases[cursor .. cursor+b_cnt]` in witness order (`:632-636`).
   - It requires all slice `chain_id` to be equal (`:638-647`) → `BadReleaseProof`.
   - The verifier recomputes `batch_statement_digest` over the slice in wire order and requires `PI_COUNT == |slice|` (`vk.rs:213-221`), with `b_cnt = n_rel` of the slice (`abi.rs:725-726`).
   - So the partition is exact, contiguous, ordered, and the proof attests it.
2. **Circuit.**
   - In the bridge AIR, `Σ_m BSEL_m = s_rel` with booleans (`:1350-1361`), so each release is in exactly one slot.
   - `BSEL_m ⇒ active_m` and `(1−active_m)·count_m = 0`; `active ⇒ count ≥ 1` via `CNT_INV` (`:1411-1418`).
   - `count_m` = number of `BSEL_m` rows (`BCNT`, `:1411-1414`).
   - Slot number non-decreasing between consecutive release segments (`BDIFF`, `:1363-1382`).
   - `BACC_m` is seeded with `count_m` and the domain, and folds `H(H(H(acc,[gross]),dest),nf)` for its rows in trace order (`:1420-1440`, pipe 35-37). Its final value is the digest PI.
   - `CHAIN_ID`, `ANCHOR`, `BURN` and `VK_COMMIT` on a release row equal the selected slot's PIs (`:1442-1463`), so one chain per batch.
   - Stage 2 welds each active slot's digest, count, chain, anchor, burn and vk-commit to a verified release proof (`pipeline.rs:883-893`).
3. **Contiguity and order.**
   - Releases are a contiguous trailing run in the bridge AIR: leaf equality with the block AIR, where `stxs·anyrel=0` and lock/register follow their tx; NOPs only at the tail.
   - Slots are monotone, so each batch's rows are contiguous.
   - Trace order equals `executionRoot` order, which equals wire order (A.5–A.6).
   - Hence the circuit's batches are contiguous ordered runs whose sizes and digests are attested by proofs, the same structural property as native.
4. **What is not bound.**
   - The circuit's partition is the prover's (gaps in slot numbers are allowed), and it never sees wire `b_cnt`, proof or vk bytes.
   - Effects (debits, nullifiers, coins, fees) are partition-independent, so the post-states agree.
   - Verdicts can differ only for a block whose committed witnesses are invalid while some other valid proof set for the same releases exists. The spec explicitly allows different partitions and witnesses for one set of effects (§sec:bridgeinwire). Earlier runs recorded this as the body-variant ambiguity. Not re-filed.

Confirming test: a two-batch, same-chain block; a variant where the second batch's `b_cnt` is shifted by one, so the slices differ while Σ is preserved; and a variant with mixed chains in one slice. Expect native `BadReleaseProof` for both variants. Expect the bridge AIR mock prover to fail when stage-1 `count_m` disagrees with the verified proof's count, and when `CHAIN_ID` differs within a slot.

### C — Release verification outcome classification

**Claim.** At connect, the node's per-release-batch verdict is:
- REJECT exactly for conditions fixed by (block bytes, parent state, same-block registrations/locks, height, own network): unregistered chain, malformed shape, non-canonical words, parameter mismatch, proof/VK rejection, unbound PI, amount range/limit, below floor, reserve underflow, replayed nullifier;
- UNAVAILABLE (no condemnation) exactly for local faults: no verifier, ABI local-input errors, caught outer panic, registered chain with missing local metadata, internal errors.

No outcome depends on the tip.

1. **Ordering in `ApplyBlock`** (`bridge_state.cpp:605-713`).
   - Partition/shape → `BadReleaseProof`.
   - Then verifier-missing with `require` → `VerifierUnavailable`.
   - Then per slice: chain uniformity → `BadReleaseProof`; `IsRegistered` → `NotRegistered`; witness shape (non-empty proof/vk, canonical params and release words) → `BadReleaseProof`.
   - Only then local metadata (`RegWordsFor`, `AnchorFor`) → `LocalStateMissing`.
   - Membership is therefore tested before metadata presence, which is the correct order. Reg words are persisted with a completeness check (`:245-246, 550-555`).
2. **Verifier rc.**
   - `FoldReleaseVerifier` returns −1 only for fixed-size buffer mismatches (constant sizes) and 1 for empty proof/vk, which is pre-empted.
   - ABI `specie_accept_batch_release_stateless` (`abi.rs:673-739`):
     - −1: unknown network id (local) or null/short pointers (constant).
     - −2: non-canonical reg words (local; they came from a parse-checked registration, `transaction.cpp:283-289`) or non-canonical param/release words. The C++ pre-check with the identical predicate (`IsCanonicalWord` ≡ `is_canonical_word12_bytes`: LE u32 limbs < p) makes the second case unreachable from the block.
     - −3: caught outer panic.
   - Positive codes come from `accept_batch_release_inner` (`screen.rs:93-184`): Malformed, ParamMismatch, ProofOrVkRejected, PiUnbound, AmountRange, BelowFloor, AmountLimitExceeded. All are functions of block bytes, parent registry words and anchor, height and network.
   - I found no panic site outside the inner `catch_unwind`s that block bytes can reach: `check_release_amount`, `release_fee`, `chain_id_12`, `domain_limbs` and `batch_statement_digest` run after the range checks.
3. **Mapping** (`block_commit.cpp:156-182`; sink `coin_state_commit_sink_graft.cpp:345-392`).
   - `BadReleaseProof` → `VALUE_FAIL`; `NotRegistered` (with releases) → `VALUE_FAIL`; `BelowFee`/`AmountRange`/`AmountLimitExceeded`/`ReserveUnderflow`/`ReplayedNullifier` → `BRIDGE_MISMATCH`. All become `REJECT_INVALID` after local-soundness pre-checks.
   - `VerifierUnavailable`/`LocalStateMissing`/`Internal` → `RELEASE_VERIFY_UNAVAILABLE` → `ENGINE_POISONED`, so no condemnation.
   - The aggregate rejects each block-fixed condition: the parameter, PI, amount and floor checks are AIR or stage-2 constraints (prior runs); registration, reserve and nullifier are bridge AIR rails.
4. **Not tip-dependent.** `VerifyBatch(network_id, height, …, RegWordsFor(cid), AnchorFor(cid))` reads the running registry after this block's registrations and locks. Anchors never change after registration (no production caller of `RegistryTree::advance`).
5. **Configuration.**
   - On value-bearing networks `m_require_release_verify = true`, startup refuses without a verifier (`node_context.cpp:477-484`), the FRI mode must be 0 (`init.cpp:366`), and the release profile pin is checked (`init.cpp:430-440`).
   - The `rc == −100 && !require` pass-through exists only on regtest.
6. **Known exception.** Registry exhaustion on registration → `Internal` → unavailable. This is already filed as `native-registry-full-registration-classified-local-fault-not-reject.md` and is unreachable (32·(2^24−2) < 2^30). Cross-referenced.

Confirming tests:
- Feed `ApplyBlock` a registered chain with `m_reg_words` erased; expect `LocalStateMissing` → `RELEASE_VERIFY_UNAVAILABLE`.
- Feed an unregistered chain; expect `VALUE_FAIL`.
- Fault-inject a panic in `accept_batch_release_inner` before `deserialize_wrap_proof`; expect −3 → unavailable.
- Feed a proof whose VK cap-height prefix differs; expect 4 → `VALUE_FAIL`.

### D — Component public-input weld completeness

**Claim.** In every production fold composition, each public input of each verified component proof is one of the following: copy-constrained to a consumer that is itself constrained onward; re-exposed; welded under a gate whose value is bound; or bound inside its own AIR and not relied on by the node.

Production compositions (from `vk.rs:337`, `fold_core.rs:307`, `gen_fold_vk.rs:86`; production always passes `Some(bridge)`):

1. **STARK→plonky2 wraps** (block-wots class wraps, bridge-block stage 1).
   - `verify_membership_block_proof_with_pi` makes every STARK public value a plonky2 public input (`wrap.rs:251-255`) and appends the 8 preprocessed-commitment PIs (`:257-260`).
   - The same `pi_targets` feed the in-circuit constraint evaluation (`EvalEnv.public_values`, `:601-611`; `Entry::Public`, `:108`). Every STARK PI is therefore both constrained and re-exposed.
   - The class wrap AIR has `economics: true, derive_emission: true` (`pipeline.rs:1255-1261`).
2. **Classed fold step** (`canonicity.rs:676-1206`), class block-wrap proof `p` (166 STARK PIs + 8; `block_tx24.rs:2810-2837`). Each class selector `class_sel` is a boolean and the selectors sum to 1, so `Σ sel·p.pi = p.pi`.

   | Block-wrap PI range | Content | Disposition |
   |---|---|---|
   | 0–23 | old/new root | old: `r_in` gated weld; new: header `stateRoot`, `r_latest` |
   | 24–25 | emission | unconsumed; bound in-AIR by `ERA2` at the welded height |
   | 26–37 | ccb | ring new leaf |
   | 38–41 | AIN/AOUT | unconsumed; bound in-AIR |
   | 42–53 | op digest | header `executionRoot` |
   | 54–89 | owner digest, `spent_cin`, msg digest | unconsumed; owner/msg are an intra-AIR bus shared with the WOTS part (`block_wots24.rs:373-374`); `spent_cin` bound in-AIR |
   | 90–93 | `PI_FEE` | header baseFee words; +2/+3 asserted 0 |
   | 94–105 | fee digest | unconsumed; in-AIR |
   | 106–117 | matured leaf | ring old leaf |
   | 118–119 | height | `c_bind_height_limbs`, `c_bind_bridge_domain` |
   | 120–131 | bridge-op digest | `c_bridge_fold_weld`, domain gate |
   | 132–144 | ccb1, has2 | ring, masked |
   | 145–157 | mcb1, has2mat | ring, masked |
   | 158–159 | payload_len, load | `pl_latest`/`load_latest` re-exposed |
   | 160–163 | parent bf/pl/ld | welded to inner or genesis |
   | 164–165 | network | welded to `network` (pinned from genesis id) |
   | +8 | preprocessed commitment | per-class canonical constant (`:837-847`) |

   - Work and ring are inline in-circuit, not component proofs (`:849-886`).
   - Compressed bridge aggregate `agg` (76 PIs: REG_IN, NULL_IN, BD_IN, REG_OUT, NULL_OUT, BD_OUT, network, height): all consumed under `bridge_sel` (`gadgets.rs:162-232`). `BD_IN` is asserted 0.
   - Inner cyclic proof: initial/q_initial/id_initial/network/reg- and null-initial are welded. Latest/id_latest/cum/height/q_latest/bf-pl-load/peaks are gated by the bound `condition`. Verifier-data PIs are consumed by `conditionally_verify_cyclic_proof_or_dummy`. The inner `hist_anchor` is unconsumed; the outer recomputes it from the welded `id_initial`.
3. **Stage-2 uniform bridge** (`pipeline.rs:839-920`).
   - Stage-1 core 72 + network 2 + height 2 are re-exposed, and `D_bb` is pinned.
   - Per slot, `ACTIVE` is the gate and CHAIN/ANCHOR/BURN/VK_COMMIT/DIGEST/COUNT are gated-welded to the batch proof.
   - Each batch proof's 49 statement PIs are gated-welded, and its 8 `D_release` PIs are pinned unconditionally.
   - Inactive slots carry no releases (B sub-leaf), so waiving their PIs waives nothing relied on.
4. **Compressed wrap** (`pipeline.rs:1030-1047`): re-exposes all 76 stage-2 PIs.

Every gated weld is gated by a bound value, and every consumer target is constrained onward (header words, carried PIs, ring leaves, bridge root). **Gap:** none of the unconsumed groups is recorded as an explicit waiver, and the graph gate does not run on these builders. This is exactly the existing Info issue `production-fold-compositions-outside-graph-pi-weld-gate.md`. My enumeration agrees with its table and adds no new unbound PI.

Confirming test: the reproduction in that issue (track `p`, `agg`, `inner` and stage-1/batch proofs; run `pi_weld_unbound`). The expected report is exactly the unconsumed groups above.

**Issues filed**: none. Cross-referenced:
- `audits/native-circuit/issues/plausible/production-fold-compositions-outside-graph-pi-weld-gate.md` (D)
- `audits/native-circuit/issues/plausible/native-registry-full-registration-classified-local-fault-not-reject.md` (C)
- `audits/native-circuit/issues/plausible/release-vk-size-cap-hand-copies-without-cross-implementation-tie.md` (C, VK length bound between the wire cap and `MAX_WRAP_VK_BYTES`)

**Unanchored findings**: none.

**Out-of-scope observations**:
- Regtest: `m_require_release_verify = false`. Without `-aggproof` or proving, no release verifier is installed, so releases connect without proof verification (`bridge_state.cpp:653`). Blocks whose proofs are invalid connect natively, and no honest prover could prove them. This is a test network by design (documented in `release_verifier_fold.cpp` and the RPC help). Not filed.
- `NodeContext::VerifyReleaseBundle` (`node_context.cpp:2693-2760`) verifies against `tip+1` height. This is staging/RPC policy, not connect.

**Items to add to enumeration lists**:
- **To `security-properties.md`** (under Release agreement → Batch atomicity): `Inactive release-batch slot carries no releases — a release can be assigned only to a batch slot whose proof the stage-2 circuit verifies (BSEL ⇒ active, inactive ⇒ count 0).`
- **To `failure-modes.md`**:
  - `Release assigned to a batch slot flagged inactive, so its proof welds are gated off and the release is applied without a verified burn proof.`
  - `Released coin's owner or salt lanes free in the block AIR and tied to the bridge derivation only through a gated digest weld; a gate that can be zero while releases exist frees the coin.`
  - `Batch-slot monotonicity enforced only between adjacent release segments, so a non-release op between releases lets a batch be split non-contiguously.`
- **To `code-locations.md`**:
  - `prover/validity/src/air/bridge_block24.rs:1350-1382, 1404-1440` (BSEL/active/count/BDIFF/BACC partition constraints).
  - `prover/validity/src/air/bridge_block24.rs:1609-1633` (released-coin pipe steps 28–33).
  - `prover/fold/specie-fold/src/wrap.rs:251-260, 595-611` (STARK PI re-exposure and in-circuit use).
  - `node/src/chainstate/block_transition.cpp:AppendBodyOps/AssignPlacement/BuildPlacedBlock`.
- **To `spec-statements.md`**: none new (`#def-release-coin`, `#release-batch-atomicity`, `#release-exec-leaf`, `#relayedextra-witness-section` cover them).

**Missing from targets**: none.

**Ambiguities / uncertainties**:
- **Body-variant release attestation (B).** The aggregate attests a header whose `payloadRoot` commits a release-witness section it never reads. A block with garbled committed proofs, or a wire partition the proofs don't match, but with releases provable by some other valid proof set, is natively rejected yet provable. The spec says one effect set can have different partitions, witnesses and payload roots. Whether this counts as "circuit accepts a block the node rejects" under the main property is a design question earlier runs already raised. I did not file it. The user should decide whether to file it explicitly.
- **C inner-panic class.** Classifying caught verifier panics as reject is correct only while the native plonky2 verifier never panics on a proof the recursive verifier accepts. That depends on unticked item 105 (native/recursive proof-shape agreement).
- **Known rebake.** The known pending rebake of the fold VKs and `verifier-profile.json` (23/59/62) applies to the `D_release`/`D_bb` and class preprocessed pins cited in D. Not filed.
