# Sub-property Audit Run: body-commit / limits / tx-shape / authorization children

**Batch**: `security-properties.md` lines 57, 58 (children of "Block body interpretation agreement") and 60, 61 (children of "Transaction validity agreement (`rule:validtx`)"), with the grandchildren of line 61 (lines 62-64) argued under D.

## Items audited
- A (Body committed by the header is the body proved): the argument closes for every node path. The only body the node hands to the fold (`BlockWireByHash` -> `GetBlockBody`) comes from stores that are written only after `ComputePayloadRoot(bb) == header.payloadRoot` (SubmitBlock, the mint paths, pending-payload staging). No node verdict is taken from a proof in place of the native `payloadRoot`/body check: `AggproofAccept` is an extra gate on top of native connect. Third-party aggregates attest only header roots, so they can come from a body variant with the same roots. The spec documents this (#secprop-inv-exactness, #secpaper-payloadroot-native, the PAYLOADROOT weld waiver), and it is not filed.
- B (Body size and count limits agreement): the argument closes. MAXIN/MAXOUT (32), MAXCB (2), matured count (at most 2), the bridge-op ceiling (32), the batch ceiling (4), the per-class signature and segment caps (`n_real <= class`, `segs <= 8*class-1`) and the counts behind capacity-class selection are equal on both sides. The circuit and fold have no byte cap tighter than MAX_PAYLOAD. The fold request frame (128 MiB) exceeds the largest class-bounded producer body.
- C (Transaction shape and version agreement): the argument closes. The native version set {1,2,3}, `n_in, n_out in [1,32]` and `n_out == 1` for v2/v3 have exact in-circuit counterparts: version selectors fixed by lock/register segment placement, tx start = first delete, v1 end = last output, the `TXIDX == TXEND` final-row check, `NIN/NOUT + cap = 32`, and `stxe*SLKTX/SRGTX*(NOUT-1)`. The preprocessed (VK-committed) trace depends only on the class segment count, plus `SCB` at seg 0 and `IS_SEG1`. `height` is not used in `eval`.

## Items deferred
- D (Transaction authorization agreement): partly argued. Signing-digest agreement (line 62) closes across node, Rust reference and AIR. Effect-summary binding (line 64) closes at the level of the digest accumulator and the lock/register weld. Signature verification agreement (line 63) closes only between native C++ (`specie_xmss::verify_wire`, `specie_wots`) and the Rust reference (`xmss_sig::verify`, `wots_w24`). I did not argue that the in-circuit WOTS batch (`multi_wots_batch24::eval_embedded`: digit/checksum decomposition, chain-step tweaks, `IS_REAL` handling) and the inline XMSS auth-path region (`block_wots24::eval_xmss_inline`: seam, level tweak, parent index, `PA_RSDBIND`) accept exactly the reference's signature set. Suggested re-dispatch: "Signature AIR vs reference": `prover/validity/src/air/multi_wots_batch24.rs` + `block_wots24.rs` (`eval_embedded`, `eval_xmss_inline`) against `xmss_sig::verify` / `node/consensus/xmss_w24.hpp::verify_wire`, including the ordering and `IS_REAL` correspondence between the batch's owner/message set digests and the block AIR's `OWD`/`MSGD` accumulators.

## Items skipped
- None.

**Sub-leaves identified**:
- Inside A: `Every body source the producer can read (in-memory index, on-disk store, pending sink) holds only bytes that passed payloadRoot equality at admission`. Closes (A.1).
- Inside A: `No node verdict path substitutes a verified aggregate for native body/payloadRoot validation`. Closes (A.2).
- Inside B: `Fold IPC framing limits are not tighter than the largest class-bounded block wire`. Closes (B.4).
- Inside C: `Nonempty inputs and outputs are enforced structurally in-circuit (tx start is a delete; v1 end is an output; v2/v3 NOUT == 1; every started tx ends)`. Closes. This corrects the parent run's note that the nonempty rules are "native by necessity".
- Inside D/line 62: `Domain limbs in the in-circuit digest come from PI_NETWORK (pinned to genesis by the fold) and the fork table at PI_HEIGHT, never from free witness`. Closes.
- Inside D/line 64: `Lock/register suffix words folded into the digest are welded to the lock/register segment's cells (LKD == LK2D)`. Closes.

**Context loaded**:
- Code (node): `node/src/node/node_context.cpp` (`SubmitBlock` 2783-2990, mint paths around 2030-2115 and 2330-2390, `IndexConfirmedBlock` 3093-3110, `GetBlockBody` 3153-3190, `DeriveV9Transition` capacity check 3280-3300, `BlockWireByHash` 3818-3836, `DeriveCheckedEffects`/`VerifyBlockRootsForAdmission` 3843-3937, `ObserveAggregate`/`AggproofAccept` 4612-4680, reorg reindex 5080-5145); `node/src/node/node_producer_env.hpp` (Assemble 95-150, `BlockSegParams` 225-250); `node/src/chainstate/block_commit.cpp` (235); `node/src/consensus/block_shape.hpp`; `node/src/consensus/bridge_op_ceiling.hpp`; `node/src/ledger/ledger_abi.cpp` (capacity class 180-195); `node/consensus/ledger.hpp` (SIG_CLASSES, SEG_PER_SIG_EQUIV, capacity load); `node/consensus/signing_domain.hpp`; `node/src/tx/transaction.cpp` (`StructWord`, `TxidWithDomain`, `VerifyTxSignatures`); `node/src/ledger/xmss_verify.cpp`; `node/consensus/xmss_w24.hpp` (`verify`, `verify_wire`, `tree_node`); `node/consensus/wots.hpp`; `node/src/consensus/fold/prover_client.cpp` (`kMaxResponseBytes`).
- Code (prover): `prover/fold/specie-fold/src/prove.rs` (`TraceDomainGuard`, `parse_block_body` 255-410); `fold_core.rs` (690-840); `fold_rc.rs` (`RuleScreenSub`); `canonicity.rs` (PI_NETWORK welds 195-220, 530-550, 1055-1080); `server.rs` (`MAX_FRAME`); `prover/validity/src/state_machine.rs` (capacity class 60-105, MAX_INPUTS/OUTPUTS/MAXCB); `registry_w24.rs` (ceilings); `signing_domain.rs`; `digest_w24.rs` (struct words, seeds, `message_digits`); `tx_wire.rs::dig`; `xmss_sig.rs::verify`; `wots_w24.rs`; `poseidon2_w24.rs` (`perm_block`, `pend_out`, `hash_two_n12`); `air/block_tx24.rs` (`preprocessed_trace` 3237-3273; selectors and tx boundaries 3325-3480; `TXIDX==TXEND` 3521; caps 3683-3691; lock digest weld 3829-3850; owner/message digests 3874-3896; version selectors and digest W0/fork-domain 4054-4185; message compare 4186-4282; W0F bindings to counts, fee and expiry 4283-4345; `fill_fork_domain` 2776-2800; lock-fold trace 2530-2560); `air/block_wots24.rs` (header, `BlockWotsAir::eval_layout`, `xmss_root_from_leaf`); `air/multi_wots_batch24.rs` (`IS_REAL`, the `_nreal` digests; read, not argued).
- Spec statements: `#def-payload-mth`, `#def-payload-items`, `#bodywire-uncommitted-counts`, `#rule-bodysize`, `#secprop-inv-exactness`, `#secpaper-payloadroot-native`, `#companion-dual-commitments`, the coverage remark (spec-statements line 645), NativeChecks inventory item 8 (line 1399), constants (line 825), `#companion-futuretime-bodysize`.
- Failure modes: lines 3-17 (enforcement channel), 18-22 (non-authoritative binding), 62 (payloadRoot not bound by fold), 78-94 (body interpretation), 95-130 (tx shape, authorization, digest, signature, effect summary), 281, 377.
- Prior runs read as research: `body-parse-framing-txwire-coinbase-children.md`, `header-basefee-body-validtx-parents.md` (grep).

## Argument summary

### A: Body committed by the header is the body proved

**Claim (strongest reading).** For every block whose proof the node produces or relies on, the records the fold executes are the records of the body whose `payloadRoot` the node checked. No node verdict uses a proof as a substitute for that check. Adversary: a block producer and a peer supplying bodies or aggregates. Ambiguity: on the literal reading, "the body any valid aggregate proves" is not bound to `payloadRoot` (see A.3).

**A.1 Producer input is payloadRoot-checked.** `ProducerEnv::Assemble` (`node_producer_env.hpp:127`) calls `BlockWireByHash(anchor)`. That function serializes `GetBlockBody(hash)` as the producer framing behind `idx->GetBlockHeader()` (`node_context.cpp:3818-3836`). `GetBlockBody` reads three sources in turn:
1. `m_blockindex`. It is written only by `IndexConfirmedBlock` (`3093-3110`), called with (a) the minted block's `body = SerializeBlockBody(bb)`, whose header `payloadRoot = ComputePayloadRoot(bb)` (`2030-2046`, `2113`); (b) the same at the second mint site (`2387`); (c) `GetBlockBody` of a connected block during reorg (`5138-5141`), which recurses to (2)/(3). It is keyed by block hash, and `UnindexBlock` removes disconnected entries.
2. The on-disk body at `idx->GetBlockPos()`. It is written by `SubmitBlock` only after `DeserializeBlockBody` and the `payloadRoot` equality check (`2850-2857`, write at `2946`), and by `BlockCommit::Connect` (`block_commit.cpp:235`) after `CoinStateCommitSink::GetPayload` re-derives effects through `DeriveCheckedEffects`, which checks `payloadRoot` first (`3849-3851`).
3. The pending sink. `SetPendingPayload` is called only at `2091`, `2336` and `2961`, each with the same bytes the caller hashed.

Re-parsing the stored bytes is deterministic, and relayed parse/serialize is a bijection (prior run, A.3). So `bb` is the payloadRoot-committed body. `SerializeProducerBody` -> `deserialize_producer_body_batch_v2` is lossless for every record the fold reads (prior run, B.2). The fold (`fold_core.rs:720-725`, `parse_block_body`) builds its segments, digests and signatures only from those records, plus the bundle's matured preimages (count-checked against the body, `prove.rs:299-302`) and bridge witnesses (matched per op, `fold_core.rs:742-770`). The honest prover therefore proves the committed body.

**A.2 No proof-only verdict path.** `AggproofAccept` (`4665-4682`) runs after `ReceivedBlockTransactions` on a block that already passed SubmitBlock's native body checks. It requires an aggregate for the ancestor A, which is on the node's active chain and therefore natively connected. Connect itself (`DeriveCheckedEffects` / `GetPayload`) re-checks `payloadRoot`, ring/exec roots and base fee for every block. Admission (`VerifyBlockRootsForAdmission`) also re-checks the `payloadRoot` of the body and of the N maturity ancestors. No path takes ring/state/exec values from a proof, so the native-only `payloadRoot` obligation holds on every verdict path (failure mode line 62 does not occur).

**A.3 Third-party aggregates (literal reading).** An aggregate for header X attests a trace whose roots equal X's roots. It does not attest that the trace's transactions equal the `payloadRoot` body. Variants that differ only in fields no root commits (expiry, fee_max, signature bytes) give the same roots, and the owner must have signed each variant. The spec states this division explicitly ("aggregate verification does not establish ... payloadRoot validity"; `ci/check_pow_weld_completeness.sh` waiver). Natively the node never accepts such a header unless its own committed body is valid. A light client following aggregates is shown only states reachable by a node-valid variant body. Treated as by-design, consistent with the parent run's ambiguity note. Not filed.

Confirm/refute scenarios: (i) a test that corrupts the on-disk body of an active block (`SetBodyReadFailForTest`-style seam writing different bytes) and checks that `BlockWireByHash` serves it unchecked. This would show that A.1 rests on write-time checking only, which is a state-consistency matter outside this audit. (ii) A functional test mining a block whose header roots come from body variant V2 while the payload contains V1 (V1 expired, V2 not). It should show SubmitBlock rejects, and that the fold, given V2's producer bytes, proves the header.

**Conclusion A.** The argument closes for all node verdicts and for the honest producer.

### B: Body size and count limits agreement

**Claim.** Every bound the circuit or fold imposes is no tighter than the node's, and any bound the node lacks would make the circuit accept more (that direction belongs to soundness siblings).

| Bound | Native | Fold / circuit | Verdict |
|---|---|---|---|
| MAX_PAYLOAD (33,488,896) | `SubmitBlock` size gate (relayed bytes) | no byte cap; B(h) exposed as u32 PI; producer frame `MAX_FRAME = 128 MiB` (`server.rs:67`) | circuit not tighter; class-bounded producer body is under 7 MiB |
| MAXIN / MAXOUT = 32 | parse (`ReadTxFrom`), `TxidWithDomain` | `NIN + NINCAP(6b) = 32`, `NOUT + NOUTCAP = 32` at `stxe` (`block_tx24.rs:3683-3688`); `DIG_MAXIN/MAXOUT = MAX_INPUTS/OUTPUTS` | equal |
| MAXCB = 2, n_cb >= 1 | parse + `validate_block` + `DeriveV9Transition` | `SCB` preprocessed at seg 0, `SCB2` only at seg 1 (`3340-3347`); fold `CoinbaseCountOutOfRange` (`fold_core.rs:729`) | equal |
| matured count | `n_mat <= MAXCB` at parse; equals ring pop | `HAS2MAT` boolean, `MAT2ACC` (`3440-3446`); fold `MaturedCountMismatch` vs bundle | equal (count identity belongs to the ring sibling) |
| bridge ops (locks+regs+releases) <= 32 | `BridgeOpsWithinCeiling` (`MAX_BRIDGE_PROOFS`) | `within_bridge_op_ceiling` (`registry_w24.rs:40`), bridge AIR `MAX_OPS = 32` | equal |
| batches <= 4, b_cnt 1..32 | parser (prior run A.2) | `MAX_RELEASE_BATCHES = 4`, `MAX_BATCHES` static assert | equal |
| signatures / segments per class | `block_capacity_load = max(inputs, s_real/8 + 1)` with matured, class in {128, 256, 512} (`ledger.hpp:94-105`, `ledger_abi.cpp:180`) | `n_real <= class`, `n_real_segs <= 8*class - 1` (`prove.rs:367-374`), segs = cb + matured + inputs + outputs + locks + regs + releases | equivalent: `floor(s/8)+1 <= c` iff `s <= 8c-1` |

Notes: (1) SubmitBlock's pre-screen passes `matured = 0` (`node_context.cpp:2869`). This is weaker than connect, which passes the real matured count (`3293`), so it never rejects a provable block. (2) The producer class comes from `BlockSegParams` with the real matured count (`node_producer_env.hpp:238`) and is exactly the node's class. (3) The fold's `LoadClassInvalid` requires the class to be in SIG_CLASSES, which it always is. (4) The aggregate response cap `kMaxResponseBytes = 1 MiB` (`prover_client.cpp:95`) bounds the aggregate size, not the block. Not argued further (liveness).

Confirm/refute: a capacity-boundary test at `s_real = 8c-1` and `8c` with matured = 2 through both `specie_block_capacity_class` and `parse_block_body`, and a 32-op bridge block with 4 batches through SubmitBlock and the fold.

**Conclusion B.** The argument closes.

### C: Transaction shape and version agreement

**Claim.** A transaction with a given (version, n_in, n_out, version-specific fields) is admissible natively iff the circuit can execute it, and the circuit admits no shape that has no native counterpart.

**C.1 Native.** `IsKnownTxVersion` {1,2,3}; `n_in, n_out <= 32` and v2/v3 `n_out == 1` at parse; `MalformedNoInputs`/`MalformedNoOutputs` in `validate_inner`/`validate`.

**C.2 Circuit tx structure** (`block_tx24.rs:3373-3426`, `4054-4088`):
- Tx start `STXSW = DEL*(1-PREVDEL)`, so a tx starts with a delete and has n_in >= 1. A start after an earlier delete requires `PREVOUT` or `PREVBRG`, and no start may follow a release (`stxs*anyrel = 0`).
- An output segment must follow a delete or output (`smlast*next[OUT]*(1-DEL-OUT) = 0`). A delete cannot be the last active segment.
- Tx end `STXEW = OUT*(1-next OUT) + STXLOCKW*(1-OUT)` with `STXLOCKW = STXEW*SLKTX`. Under economics, the final row requires `TXIDX == TXEND` (`3521`), so every started tx ends. A v1 tx can only end at an output, so n_out >= 1.
- v2: `STXEW*SLKTX*(1-next SLOCKW) = 0`, `smlast*next[SLOCKW]*(1-STXEW) = 0`, `STXEW*next[SLOCKW]*(1-SLKTX) = 0`, and `stxe*SLKTX*(NOUT-1) = 0`. So exactly one output, followed by exactly one lock segment.
- v3: the same with `SREGW`/`SRGTX`, plus `SREGW*(1-PREVOUT) = 0`.
- `SLKTX*SRGTX = 0`, and both are constant within a tx (`intra_tx`). The version limb in W0 is `1 + SLKTX + 2*SRGTX` (`4107-4110`), so the circuit's version is fixed by segment placement and appears in the signed digest.
- `fold_core` also screens the bridge-op ceiling and that lock/register witnesses match the ops.

**C.3 VK-committed shapes.** `BlockAir::preprocessed_trace` (`3237-3273`) depends only on `segs` (fixed per class), `ops[si] == CoinbaseInsert` (SCB), and `si == 1` (IS_SEG1). `fold_core.rs:827-828` maps every CoinbaseInsert at seg >= 1 to OutputInsert, so the preprocessed trace is the same for every block of a class. `height` and the other per-block values are not used in `eval` (only `economics`/`derive_emission`, both true in the fold). No per-tx shape is VK-committed, so the VK imposes no shape restriction a node-valid block could violate.

**C.4 Bijection.** Each native-valid tx maps to `del^n_in out^n_out [lock|reg]`. Each circuit tx has that form with 1 <= n_in, n_out <= 32 and n_out = 1 for v2/v3. Executed op kinds and `tx_index` per op go into `executionRoot`, which the node recomputes. Transactions with 0 inputs or outputs cannot be expressed in-circuit, and the node rejects them. A body containing them is a body variant (A.3), not a shape disagreement.

Confirm/refute: mock-prover runs (with `test-fixtures` forge seams) of a v2 tx with 0 or 2 outputs, a delete-only tx followed by a release, and a lock segment after a v1 tx. Each must fail the constraints named above.

**Conclusion C.** The argument closes.

### D: Transaction authorization agreement (partial; deferred)

**D.1 Signing-digest agreement (line 62): closes.**
- Initial Word: native `StructWord` (`transaction.cpp:84-103`) places [DOM_DIGEST, version, n_in, n_out, fee lo16, fee hi16, exp lo16, exp hi16, N0, N1, D0, D1]. Rust `struct_word_versioned` matches (version constants 1/2/3). The AIR `w0(i)` (`4103-4117`) places DOM, the version from selectors, `W0F[0..6]`, `PI_NETWORK[0..2]`, `FD_D[0..2]`.
- The `W0F` cells are bound to the values the AIR checks: `HCNT = W0F[0..2]` equals `NIN/NOUT` at `stxe`; `FMAX = W0F[2..4]` is range-checked by FMAXB bits and used in the fee-ceiling check; `W0F[4..6]` is recomposed from EXPB bits and compared with PI_HEIGHT (`4283-4345`). fee_max and expiry are `<= A_MAX = 2^32-1` on both sides, so the 16-bit split loses nothing.
- Domain: native `domain_limbs(network_id, height)` uses schedule {(0,0)} for all networks. The fold sets the trace domain via `TraceDomainGuard(network, h)`. In-circuit, `PI_NETWORK` equals the table network under a one-hot selection whose height window is bound to PI_HEIGHT, and the fold pins `PI_NETWORK` to genesis (`c_pin_network_from_genesis`, canonicity.rs). The mainnet genesis/table gap is already filed (`mainnet-genesis-pinned-natively-but-absent-from-fold-network-table`), and I do not re-file it.
- Last output: native `H2(H2([DOM_LAST_OUTPUT], owner), salt)` equals Rust `change_word`, equals the AIR `CWTAG`/`CWPERM` chain (`4091-4101`, `4180-4185`).
- Version suffixes: v2 (mint commitment, chain_id, lock word) and v3 (chain_id) are folded in the same order natively (`transaction.cpp:400-428`), in Rust (`seed_lock`/`seed_register`) and in the AIR (pp2/pp3/pp4 rows, `LKD == LK2D` weld, `3829-3850`).
- Message expansion: native `expand_seed_to_message` (lanes s[0..16] & 0xFFFF) equals Rust `blk[pend_out(i)] & 0xFFFF`, the final-round output lanes.

**D.2 Signature verification agreement (line 63): reference level only.**
- Native and Rust reference agree on: digits (2 bits per digit, lane-major), 5-digit base-4 checksum of `384 - sum`, chain tweak `[DOM_CHAIN, i, j, kp(5)]`, `compress_pk` fold plus `pk_tag`, per-leaf `kp` taken from the signature on both sides, tree node `H2(H2(l,r), [DOM_TREE, ht, idx>>1, kp_tree(4)])`, left/right by the low bit, `leaf_index < 2^16`, and the root compared with the owner.
- **Not argued**: that the AIR (`multi_wots_batch24`, `eval_xmss_inline`) accepts exactly this set. Deferred.

**D.3 Effect-summary binding (line 64): closes structurally.**
- `DIGACC` folds, per tx in segment order: W0 at the tx start, then each delete's commitment `oo` (the leaf commitment driving the tree delete; that equality is a P2 sibling), each non-last output's commitment, the last output's change word, then the version suffix. Gating: `SDIGFOLD = sc1*(DEL + OUT*ANYDEL) + SLF`.
- At the tx's single `SLO_SEG`, `MACC` (the message expanded from `DIGACC`) must equal `TXMSG`. `TXMSG` is fixed at the tx start and carried. Every active delete has `MSG == TXMSG` and contributes (owner, MSG) to `OWD`/`MSGD`, whose final values are the PIs `owner_digest` and `msg_digest`.
- These are order-sensitive hash chains with one entry per active delete. So each executed delete must be matched, in order and with multiplicity, by a verified signature under its owner over its tx's digest. An omitted or extra effect, or a reordering, changes the digest.
- Remaining dependency: the batch side folds only `IS_REAL` groups, in the same order (D.2 / padding sibling). Not argued.

## Issues filed
- None. Every gap I opened closed on further reading, except the AIR-level signature equivalence, which I defer instead of filing as a verification gap.

## Out-of-batch findings
- Correction to the parent run (`header-basefee-body-validtx-parents.md`, item D): nonempty inputs/outputs are not native-only. The circuit enforces them structurally (C.2). This affects the reject-channel inventory, not a verdict.
- `fill_fork_domain` asserts `block_height < 2^29` (panic in the prover) while the native fork lookup has no height cap. This is a completeness bound at very large heights, the same root cause as the existing `node-has-no-native-cap-at-hist-max-height-aggregate-does`. Cited, not re-filed.
- The known-pending VK/verifier-profile rebake (23/59/62) was not encountered in this batch.

## Unanchored findings
- None.

## Out-of-scope observations
- `GetBlockBody`'s on-disk read does not re-check `payloadRoot` (failure-modes line 377). A.1 relies on write-time checking, so disk corruption would feed the prover a different body. This is state consistency and is out of scope. The prover would fail its root welds rather than prove a wrong state.
- The aggregate response cap of 1 MiB (`prover_client.cpp:95`) is a liveness consideration if aggregates grow after the recursion-profile raise.

## Missing from targets
- None needed. A toolchain to run the mock-prover confirmations listed under C and D is absent (already recorded in `missing.md`).

## Items to add to enumeration lists
- **To `security-properties.md`** (under line 61): `Signature AIR matches reference verification — multi_wots_batch24 and the inline XMSS region accept exactly the signatures xmss_sig::verify accepts, and fold only IS_REAL groups in the same order as the block AIR's OWD/MSGD accumulators`. Under line 57: `Every body source read by the producer (in-memory index, body store, pending sink) contains only payloadRoot-checked bytes`.
- **To `failure-modes.md`** (Transaction shape): `Circuit tx-boundary equations (STXEW/STXLOCKW) admit a tx end at a non-output segment for lock/register selectors, letting a zero-output bridge tx or a never-ended tx pass when the TXIDX==TXEND check is gated off (economics=false)`. (Authorization): `Digest suffix cells (CPERM at lock-fold rows) constrained only by a secondary hash-chain weld (LKD == LK2D) rather than direct copy constraints; a weld over a different row set or order would leave suffix words free`.
- **To `code-locations.md`**: `prover/validity/src/air/block_tx24.rs` 3829-3850 (`LKD`/`LK2D` lock-suffix weld), 4054-4185 (W0 composition, fork-domain table selection, `PI_NETWORK` constraint), 4186-4282 (`DIGACC`/`MACC`/`TXMSG` message binding), 3521 (`TXIDX == TXEND` economics-gated); `node/src/node/node_context.cpp::IndexConfirmedBlock` (3093-3110); `prover/fold/specie-fold/src/server.rs::MAX_FRAME`; `node/src/consensus/fold/prover_client.cpp::kMaxResponseBytes`; `prover/fold/specie-fold/src/prove.rs::TraceDomainGuard`.
- **To `spec-statements.md`**: none new.

## Ambiguities / uncertainties
- A, literal reading: if the operator requires a valid aggregate alone to imply that the `payloadRoot`-committed body is node-valid, A.3 is a design-level gap. The spec explicitly disclaims this.
- D is deferred; its sub-leaf verdicts above are partial and should not be ticked.
