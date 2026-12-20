# Sub-property Audit Run: Soundness children — PI interpretation, cross-component consistency, fixed structure, ambient context

**Batch**: `security-properties.md` → "Soundness: circuit acceptance implies node acceptance" (line 142), children at lines 147, 148, 149, 151

**Items audited** (aviation readback):
- A (Public-input interpretation agreement — every consumer of a public input (aggregate, fold, node verifier) interprets its limb split, width, order and recombination, including limb-wise amount totals, exactly as the producing circuit encodes it): **the argument closes.** I checked every production consumer against the producer's layout: the fold reading block-wrap PIs (`canonicity.rs:711-847, 920-927, 1066-1072, 1113-1119, 1143-1148`), bridge-aggregate PIs (`gadgets.rs:165-233`, `fold_core.rs:888-891`), the inner aggregate (`canonicity.rs:1030-1038, 1061, 1089, 1161-1165`; `fold_core.rs:46-55, 179-185, 952-962`), and the node verifier (`abi.rs:104-195, 212-244`). Limb-wise amount totals (PIs [38,42)) have no production consumer, so agreement holds vacuously.
- B (Cross-component consistency — values shared among the composed component proofs (block AIR, signature batches, ring, work, bridge block, history) are equated, so every component attests the same block, trace and transaction set): **the argument closes for the production compositions:** classed fold, bridge uniform, bridge compressed, and the block wrap with signatures in the same trace. Every shared value (header fields, height, network, parent triple, coinbase and matured commitments, bridge-op digest, entering roots) is welded or shared as one PI cell. The non-production compositions (`direct`, `transition*_n12`, `transition_bridge_n12`) are test-only and are not reached from `FoldCore`, the ABI or `gen_fold_vk`.
- C (Fixed circuit structure — selector, op-class and layout columns that determine which constraints apply on each row are fixed by the verifying key rather than chosen by the prover): **partly holds, gap filed** as `block-air-op-class-selectors-witness-not-vk-fixed-docs-and-scan-assume-otherwise` (Info). Layout and row-role selectors are preprocessed (block AIR, WOTS batch, XMSS) or fully forced (bridge-block `RSEL`). The constraint set and degree are fixed in the wrap. Op-class columns are prover-chosen witness, bound only through commitments. The argument for the preprocessed selectors depends on grandchild 150, which I did not audit under its label.
- D (No ambient context in consensus values — thread-local or process-global context (signing domain, base fee, slots, parent values, network defaults) never substitutes for the block-authenticated value on either side): **the argument closes.** On the circuit side every ambient read is in a trace or PI builder (prover witness only), and each value it produces is pinned in-AIR or in-fold to an authenticated source. On the native side the C++ verdict paths take the network from chain params and the height and parent from the block index. Rust ABIs the node calls take network and height as explicit arguments.

**Items deferred**: none.

**Items skipped with reason**: none. I read the grandchildren at lines 150 and 152 as context only and did not audit them under their own labels (see Notes).

**Sub-leaves identified**:
- Inside A: `Producer/consumer offset agreement for block-wrap PIs — every literal offset the fold uses (26, 42, 106, PI_FEE, PI_HEIGHT, PI_BRIDGE_OP_DIGEST, PI_CCB1, PI_HAS2, PI_MCB1, PI_HAS2MAT, PI_PAYLOAD_LEN, PI_BLOCK_LOAD, PI_PARENT_*, PI_NETWORK, len-8) addresses the same field the block AIR and the wrap register there` — holds (see A.1).
- Inside A: `Aggregate PI byte/limb encodings at the node boundary (Word LE u32 limbs, 16 LE u16 id groups, cum-work BE→LE reversal and LSB-first groups, height field, network lo/hi, history anchor)` — holds (A.3).
- Inside A: `Unconsumed limb-wise PIs (emission, amount sums, owner/message/fee digests) have no production consumer that could misread them` — holds vacuously (A.4).
- Inside B: `Signature batch and block AIR share one trace and share the owner and message digest PI cells` — holds (B.1).
- Inside B: `Bridge aggregate attests the same block: digest, network, height and entering roots welded under bridge_sel, with bd_in = 0` — holds (B.4).
- Inside C: `Structural row-role selectors are preprocessed or fully forced` — holds, depending on 150 (C.1).
- Inside C: `Wrap constraint set independent of AIR instance fields that vary per block (ops beyond SCB, height), economics/derive_emission fixed true, degree_bits constant` — holds (C.2).
- Inside C: `Op-class selectors (DEL, INS, MAT, ISACT, SLOCKW, SRELW, SREGW, SCB2; bridge S_*; WOTS IS_REAL) are witness, bound by commitments` — the literal claim fails. Commitment binding holds except for the already-filed matured-position escape. Filed as Info (C.3).
- Inside C: `Compact (lane-shared) layout, whose request flags are witness-derived, is not in production` — holds (C.4).
- Inside D: `Every ambient read is witness-side and its consumer is pinned` — holds (D.1).
- Inside D: `Native verdict paths take network, height and parent from authenticated sources` — holds (D.2).

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; `security-properties.md` (header, lines 1-60, 120-214).
- Failure modes: §Soundness gap, lines 308-330: public input not bound, weld-gate incompleteness, selector/op-class not pinned, preprocessed pin per path, trace height from proof, thread-local context, ambient context crossing threads. Also lines 41, 55, 139, 290 and 348.
- Spec statements: `#blockproof-*` (PI layout, amount sums), `#bvpaper-limbwise-sums`, `#p3mod-preprocessed-commitment-pin`, `#p2mod-shared-verifier-guards`, `#rawwitness-structure-premise`, reject-channel "VK shape", fold class-key pin (1503), bridge_sel (765, 1831).
- Code:
  - `fold/specie-fold/src/canonicity.rs` (full), `gadgets.rs` (115-245, 380-575), `fold_core.rs` (56-330, 516-962), `pipeline.rs` (176-190, 699-1110, 1249-1760), `wrap.rs` (201-290, 640-690), `abi.rs` (56-295, 673-700), `pi_view.rs`, `sample_cache.rs` (20-220), `work_inline_lab.rs`, `bin/gen_fold_vk.rs`.
  - `validity/src/air/block_tx24.rs` (1160-1210, 1550-1640, 2160-2180, 2420-2445, 2765-3140, 3225-3475, 3770-3830, 4090-4290).
  - `block_tx24/compact.rs`, `block_wots24.rs` (280-632), `multi_wots_batch24.rs` (330-457), `bridge_block24.rs` (1-120, 1285-1403, 1560-1640, 2080-2136).
  - `signing_domain.rs`, `bridge_verify.rs` (20-135), `digest_w24.rs` (36-50), `tx_wire.rs` (929-938).
  - Node: `aggregate_verifier_fold.cpp`, `cum_work.hpp`, `node_context.cpp` (440-500, 870-912, 4365-4392), `block_commit.hpp/.cpp` (signing id), `mempool/release_admission.hpp`.
- Prior research consulted, not relied on: run logs `ceilings-enforcement-witness-pi-children`, `basefee-children`, `txauth-digest-sig-effect-realizedfee-children`, `coverage-verified-history-leaf-append-signing-domain-children`; issues `production-fold-compositions-outside-graph-pi-weld-gate`, `block-air-matured-insert-position-…`, `fold-class-selector-…`, `block-air-coinbase-presence-bit-…`.

## Argument summary

### A — Public-input interpretation agreement

**Claim (strongest reading).** For every PI a production consumer reads, the consumer's index, limb width, limb order and recombination equal the producer's encoding. Production consumers are the classed fold (block wrap, bridge aggregate, inner aggregate) and the node verifier through `specie_verify_aggregate` and `specie_verify_history_receipt`. Adversary: any prover. A misread would let a valid aggregate bind a value other than the one the circuit computed.

A.1 **Block wrap → fold.**
- The wrap registers the inner STARK PIs in order, then the 8 preprocessed-commitment limbs (`wrap.rs:251-260`: `pi_targets` first, then 8 `add_virtual_public_input` connected to `preproc_commit_t`). So wrap index i is STARK index i, and `len-8` is the commitment (`canonicity.rs:841`).
- The producer layout (`block_tx24.rs:2810-2837`, the PI builder at 3009-3118) matches spec `#blockproof-pi-layout`: [0,12) old root, [12,24) new root, [24,26) emission, [26,38) ccb0, [38,42) amount sums, [42,54) exec root, …, [90,94) base fee, [94,106) fee digest, [106,118) matured, 118-119 height, [120,132) bridge-op digest, [132,144)+144 ccb1/has2, [145,157)+157 mcb1/has2mat, 158/159 B/L, 160-163 parent triple, 164-165 network, 166 total.
- The fold's literals agree: `ccb_off = 2·12+2 = 26`, `opdig_off = 3·12+6 = 42`, `matured_off = 8·12+10 = 106 = PI_MATURED`. The fold reads the remaining fields through the AIR's exported constants.
- The AIR's own reads use the same offsets: `ccb_pi = 2·N2+2`, `ain = 3·N2+2`, exec root `3·N2+6` (`block_tx24.rs:3317-3328, 3817`).

A.2 **Scalar recombination inside the fold.**
- Height: the fold binds block `PI_HEIGHT` lo/hi to bits [0,16)/[16,32) of the canonical 31-bit decomposition of the fold height (`gadgets.rs:426-437`, `canonicity.rs:1106-1120`). The block AIR reads `lo + 2^16·hi` (`block_tx24.rs:4151-4153`). The bridge AIR reads the same (`bridge_block24.rs:2102-2106`) and is welded limb-wise to the same block limbs (`gadgets.rs:227-232`).
- Network: lo/hi 16-bit everywhere — the genesis table builds `net & 0xffff, net >> 16` (`canonicity.rs:86-89`), and the block and bridge AIRs sum the table's lo/hi (`block_tx24.rs:4165-4176`, `bridge_block24.rs:2122-2133`).
- Base fee: 4 LE 16-bit limbs. The header `pow_words[BASEFEE..+4]` is welded to `PI_FEE..+4`, the upper two limbs are asserted zero (`canonicity.rs:920-927, 1177-1178`; `block_tx24.rs:4037-4038`), and `bf_lo/hi_latest` are carried into the next block's `PI_PARENT_BF` lo/hi, which the AIR recombines as `bb0 + bb1·2^8` per 16-bit half against the 32 `BFN_BB` bits (`block_tx24.rs:3983-3984`).
- Payload length and load are single field elements on both sides (`canonicity.rs:1181-1182` → `:1171-1176` → `block_tx24.rs:3985-3986`).
- Cumulative work: 16 groups, LSB first, with 17-bit carry and a final carry of zero (`canonicity.rs:1073-1083`). The work AIR emits `PI_WORK` as LE groups of `le(work)` (`work24.rs:69-76`), and `PI_TARGET` as MSB-first bits, matching `c_nbits_to_target` (`gadgets.rs:566-571`) and the hash-bit indexing (`canonicity.rs:943-958`).

A.3 **Aggregate → node** (`abi.rs:135-192`).
- State root: `word_bytes12_kb` writes each limb as LE u32 (`pipeline.rs:178-183`). The same encoding is used in-circuit, where root limbs are hashed as canonical 32-bit LE (`gadgets.rs:473-480`), and in the header pow_words.
- Ids: `id_groups_kb` gives group g = `id[2g] | id[2g+1] << 8` (`pipeline.rs:185-187`). In-circuit groups are `le_sum(out[g/2][16(g%2)..])` (`canonicity.rs:938-940`). Blake3 output word w is LE bytes 4w..4w+3, so the two agree.
- Cumulative work: the node passes BE bytes (`cum_work.hpp`), reversed to LE and grouped LSB-first; it subtracts genesis work (`node_context.cpp:4368-4371, 4389-4392`), matching the base-case `cum_in = 0`.
- Height: `pis[73]` as canonical u32 equals node u64.
- Network: lo/hi at `NET_OFF_CLASSED = 149`. I recomputed it from the registration order (12+12+16+16+16+1+12+12+48+4).
- History: anchor at `HIST_OFF_CLASSED`. Receipts use `Frontier::from_authenticated(peaks, height+1)`, which matches the in-circuit occupancy (f1 = 1 leaf at base, append with `hbits(new_height)`).
- The production VK is always the bridge layout (`gen_fold_vk.rs:86`). The no-bridge variant is only measured (`--bridge`, which returns early), so the node's fixed `NET_OFF_CLASSED`/`HIST_OFF_CLASSED` cannot be misapplied to a no-bridge VK.

A.4 **Limb-wise amount totals.** PIs [38,40) and [40,42) carry the uncarried sums `L = Σ lo`, `H = Σ hi` (spec `#blockproof-amount-sums-no-wrap`, `#bvpaper-limbwise-sums`). The AIR binds them on the `SFIN` row (`block_tx24.rs:3770-3773`). No production consumer reads them: the fold, the node verifier and the receipt verifier do not, and the only readers are testkit compositions that weld [38] to zero (`testkit.rs:2249, 3242`). Agreement holds vacuously. Any future consumer must recombine as `L + 2^16·H` in 64-bit arithmetic and must not assume `L < 2^16`. Emission [24,26), the owner/message/fee digests and the first-input commitment are likewise unconsumed by the fold. They are bound in-AIR or shared with the signature constraints (B.1).

A.5 **Bridge aggregate offsets.**
- `bridge_block24.rs:51-70` gives REG_IN 0, NULL_IN 12, BD_IN 24, REG_OUT 36, NULL_OUT 48, BD_OUT 60, core 72.
- The uniform circuit re-registers the core, then network(2), then height(2) (`pipeline.rs:904-912`), and the compressed circuit re-exposes the first 76 (`:1041-1044`).
- `c_bridge_fold_weld` (offsets 0/12/24/36/48/60) and `c_bind_bridge_domain` (72..75) read exactly these, and so does `fold_core.rs:889-890` (36, 48).

Failure modes cross-checked: byte/limb order of cum work (line 55) — ok. Height truncation (41) — ok, canonical bits. 16-bit split width/endianness (348) — ok on every consumed scalar. Limb-wise sum carry (139) — no consumer.

### B — Cross-component consistency

**Claim.** In each production composition, every value that two components both depend on is copy-constrained or derived from one shared cell, so all components attest the same block (header), trace and transaction set. Adversary: a prover supplying independently valid component proofs for different blocks.

B.1 **Block AIR ↔ signatures.** Production uses one STARK, `BlockWotsAir`, whose trace is the block columns plus the WOTS batch plus inline XMSS (`block_wots24.rs:364-383`). There is no separate signature proof to weld. The block constraints, `mb::eval_embedded(..., msd = PI[78,90))` and `eval_xmss_inline(owner_pi = PI[54,66))` all constrain the same PI cells. The message and owner digests therefore force identical sequences, up to Poseidon2 collision. `IS_REAL` is constant per group (`multi_wots_batch24.rs:412-416`) and only gates digest accumulation.

B.2 **Block ↔ header ↔ work** (`canonicity.rs:890-960`):
- `pow_words` stateRoot = block new_root.
- execRoot = op digest.
- baseFee = `PI_FEE`.
- ringRoot = ring q_new.
- bridgeRoot = `c_bridge_root(reg_latest, null_latest, block digest)`.
- nBits → target bits = work statement target.
- Work PI_WORK → cum.
- The id from the in-circuit Blake3 → `id_latest` and the history leaf.
- hashPrev = inner id_latest, or genesis.
- Inline work: a single-row evaluation of the work AIR's symbolic constraints with no row selectors (`work_inline_lab.rs:13-36`).

B.3 **Block ↔ ring**:
- leaf_new = `perm(ccb ‖ has2·ccb1)`; leaf_old = `perm(matured ‖ has2mat·mcb1)` (`canonicity.rs:877-888`).
- q_old = inner q_latest, or the `q_genesis` constant (`:1047-1053, 977-984`).
- Ring slot = low `ring_depth` canonical bits of the fold height (`:1106-1111`).
- The same sibling vector is used for the old and new paths (`:851-872`).

B.4 **Block ↔ bridge aggregate**:
- `bridge_sel = (block PI_BRIDGE_OP_DIGEST ≠ 0)`.
- Under `bridge_sel`: agg reg_in/null_in = entering roots, agg bd_in = 0, agg bd_out = block digest, agg network = fold network, agg height lo/hi = block height limbs (`gadgets.rs:175-233`; `canonicity.rs:1122-1157`).
- The bridge leaf (`bridge_block24.rs:1621-1633`: op_tag, TXI, slot, gross on release) has the same shape as the block exec/bridge leaf (`block_tx24.rs:3798-3806`). Digest equality therefore binds op type, tx index, slot, gross and the right-hand commitment.
- Inside the bridge aggregate:
  - The stage-1 bridge-block wrap pins its preprocessed limbs to the dummy commitment `d_bb` (`pipeline.rs:865-868`).
  - Each release batch is welded to its summary under `active`: vk_commit, chain, anchor, burn contract, digest, count (`:886-898`).
  - `D_release` is pinned on every slot (`:878-881`).

B.5 **History**: the fold appends `c_hist_leaf(id_latest)` to the inner peaks (or to f1 from `id_initial`) at `hbits(new_height)` (`canonicity.rs:1086-1105`). Both inputs come from the same id and height cells used above.

B.6 **Cyclic step**: every carried PI (state, id, cum, q, reg, null, bf/pl/load, network, history) is read from the inner proof at the same offsets the outer circuit registers, and welded or selected against the genesis constants. I recomputed `bf_inner_off = qi_off + 6·RW` and `NET_OFF_CLASSED`.

B.7 **Shared height and network**: one fold height drives the block PI_HEIGHT bits, ring slot, history bits, bridge height and (via PI_HEIGHT) the block's emission and fork-domain derivation. One fold `network` (genesis-pinned) drives block PI_NETWORK and bridge network.

Non-production compositions (`build_cyclic_ivc_canonicity_direct`, `build_cyclic_ivc_transition*_n12`, `build_cyclic_ivc_transition_bridge_n12`) are callable only from `vk.rs:296` (a direct test fixed point) and tests. The production paths `FoldCore::new`, `gen_fold_vk` and `testkit:4011` all call `derive_fold_fixed_point_classed`. The existing issue `production-fold-compositions-outside-graph-pi-weld-gate` already records that the automated weld gate does not cover the classed fold. My hand check of the classed fold found no unwelded shared value.

### C — Fixed circuit structure

**Claim.** Columns that decide which constraints apply on a row are fixed by the verifying key. Adversary: any prover.

C.1 **Structural selectors.**
- Block AIR preprocessed (`block_tx24.rs:3237-3273`): SC0, SC1, SM, SMLAST, PLO/PHI, FMID, IS_SEG1, SCB/SCBC1, P2-4, LEXP/LFOLD/LCMP, SGEN, SFIN.
- WOTS batch preprocessed: PCHIDX…PGLINK, PESDBIND, PMSDBIND (`multi_wots_batch24.rs:360-366`).
- XMSS preprocessed: PA_ROW, PA_FIRST, PA_LAST, PA_LINK, PA_HT, PA_SEAM, PA_RSDBIND (`block_wots24.rs:302-352`).
- These are pinned per class in-fold: the wrap exposes the inner preprocessed commitment as its last 8 PIs (`wrap.rs:247-260`), and the fold connects them to `class_set.canonical_preproc[selected]` (`canonicity.rs:837-847`).
- The bridge-block AIR has no preprocessed table. Its row role `RSEL` is forced exactly by a first-row one-hot plus a cyclic-shift transition (`bridge_block24.rs:1299-1307`). Its stage-1 wrap pins the dummy commitment.
- Gap dependency: the canonical class commitments come from a honest sample proof (`sample_cache.rs:68-74`; `gen_fold_vk.rs:34`), not from a fresh AIR derivation. That is grandchild 150's question and was not audited here.

C.2 **Constraint set and shape fixed.**
- The wrap's constraint list is `get_symbolic_constraints` of a fixed `BlockWotsAir` instance (`pipeline.rs:1253-1266, 1519-1529`: depth 30, `segs = 8·NTX−1`, economics and derive_emission true, `n_tx = NTX`).
- `BlockAir::eval` reads no per-instance field other than `economics`/`derive_emission` and the constants. A grep finds no `self.ops`, `self.height` or `self.segs` in eval; `ops` is used only for SCB in `preprocessed_trace`.
- The inner degree is a circuit constant (`wrap.rs:236-237`), and the class circuits are cached `OnceLock` slots (`pipeline.rs:1551-1564`).
- The fold's own structure is fixed by its pinned VK, and the cyclic VK is checked by `check_cyclic_proof_verifier_data` (`abi.rs:128`).
- The class selector is one-hot (`canonicity.rs:700-710`), and each muxed key is a baked class key (`lab_selected_block_key`). Which class is chosen is the existing Info issue `fold-class-selector-not-bound-to-smallest-fitting-class`.

C.3 **Op-class selectors — gap.**
- The block AIR's DEL, INS, MAT, ISACT, SLOCKW, SRELW, SREGW and SCB2 are main-trace witness columns, with only booleanity, per-segment constancy, exclusivity and grammar gates (`block_tx24.rs:3333-3426`). Bridge `S_*`/`BSEL` and WOTS `IS_REAL` are also witness.
- They bind to the node only through commitments: exec leaf `op_type` → header executionRoot, bridge-op digest → bridge aggregate, owner/message digests → signatures, coinbase/matured commitments → ring.
- So the sub-property's literal claim fails for op-class.
- The project docs (`PLONKY3-MODIFICATIONS.md` #1, the "VK shape" rows of `REJECT-REASON-CHANNELS.md`) still describe op shape as preprocessed or VK-committed, and the free-witness scan's "structure premise" (`formal/docs/raw-witness-inventory.md:25`) fixes op-class on real rows. The evidence therefore never examines the one freedom that remains.
- The known escape (matured position) is already filed.
- Spot checks of the gates I found present: release suffix `:3413`, bridge-tx suffix `:3411`, inactive suffix `:3352-3354`, SCB2 only on seg 1 `:3343-3345`, SREL ⇒ insert `:3363`, op-type values matching the native `bridge_op_digest_of_slots` (0/1/2/3/4/5).
- Filed as Info.

C.4 **Compact layout**: `CompactBlockAir`/`CompactBlockWotsAir` derive lane-request flags from witness op columns (`compact.rs:135-166`). If used, every reader of a shared lane's output would need gating by the same request. Neither type is referenced from fold or production code (grep), and production `BlockWotsAir::eval` uses `eval_layout::<false>` (`block_wots24.rs:364-367`). Out of production. Noted as a fragility.

Failure-modes cross-check: selector not pinned (317) — structural ones are pinned, op-class is not (filed). Pin on some paths only (318) and pin from a different AIR (319) — that is 150. Trace height from proof (320) — fixed in the wrap and the fold VK.

### D — No ambient context in consensus values

**Claim.** No thread-local or process-global value stands in for a block-authenticated value in either the native verdict or the circuit's constrained values.

D.1 **Circuit side.**
- The thread-locals are `TRACE_DOMAIN` (`signing_domain.rs:88-104`), `TRACE_BASE_FEE`, `TRACE_PARENT` (`block_tx24.rs:1591-1601`) and `TRACE_SLOTS`/`LAST_SLOTS` (`:1165-1170`). The forge and escape flags are gated by `test-fixtures`.
- Every reader is a trace or PI builder: `block_tx_dig_seeds`, `dig_thread`, `build_from_witnesses`, `fill_fork_domain`, `public_inputs_fee_msgs_active_slots`, `bridge_block24::build_trace_and_pis`, `digest24/digest_var24::build_trace`, `burn_domain`, and the fold's `parse_block_body`. None is `eval` or `preprocessed_trace`.
- Each ambient-derived constrained value is pinned to an authoritative source:
  - Domain: digest initial-word limbs 8/9 = `PI_NETWORK`, which the fold sets to the genesis-pinned network. Limbs 10/11 = `FD_D`, selected from the fork table at `PI_HEIGHT`, which the fold sets to the fold height (`block_tx24.rs:4103-4176`). The bridge AIR uses the same table and is welded to the block (`bridge_block24.rs:1426-1427, 2080-2133`).
  - Base fee: the AIR prices fees from `PI_FEE` (`block_tx24.rs:3622-3624`), and `PI_FEE` = header baseFee in-fold.
  - Parent triple: `PI_PARENT_*` = `BFN` bits (`:3983-3986`) = inner-aggregate latest values or genesis constants (`canonicity.rs:1159-1176`).
  - Slots: `IDXLO_W/HI_W` are tied to the path bits through PLO/PHI (`block_tx24.rs:3450-3468`).
- A stale or default ambient value can only make the honest prover fail (`check_trace` → `BlockTraceUnsatisfiable`). It cannot change what an accepted proof attests.
- The bake runs under `TraceDomainGuard(Mainnet, 1)` (`fold_core.rs:248`), and the cached dummies (`dummy_batch_burn_wrap`, the dummy bridge block at height 0) use ambient domain values. None of this affects the constraint systems or pins: dummies are used only where unwelded (inactive slot or `bridge_sel = 0`).
- I found no rayon or thread fan-out in the trace builders (grep). The `server.rs` threads enter `FoldCore` methods that set their own guards.

D.2 **Native side.**
- Block connect uses `m_signing_network_id`, set from chain params right after `BlockCommit` is constructed (`node_context.cpp:474-479`), with the block height.
- `VerifyPendingPayload`/reconstruct use `SigningNetworkId(m_params.GetChainType())` and the block height (`node_context.cpp:2801, 2876, 3050`).
- The Rust ABIs the node calls take network and height explicitly: `specie_tx_digest` (`tx_wire.rs:929-934`), `specie_accept_batch_release_stateless` (`abi.rs:673-690`; `screen.rs` passes `network.domain_limbs(height)`), and `specie_verify_aggregate` (network from the genesis id).
- Base fee and parent come from the block index (base-fee children run).
- Defaults that exist but are always overwritten before use: `BlockCommit::m_signing_network_id{3u}` and `ReleaseAdmissionEnv::network_id{3u}` (mempool policy, set at `node_context.cpp:874`).

## Issues filed

- `block-air-op-class-selectors-witness-not-vk-fixed-docs-and-scan-assume-otherwise` (Info, C).

## Unanchored findings

None.

## Out-of-scope observations / out-of-batch findings

- `FoldCore::fold` restores `TRACE_BASE_FEE`/`TRACE_PARENT` with explicit `restore()` calls on each exit (`fold_core.rs:838-869`), not with a drop guard. A panic between set and restore leaves the previous block's values on that thread. Every production reader sets them again before reading, so there is no current effect. This belongs to grandchild 152 (per-thread scoping) and should be checked there.
- `BlockCommit::m_signing_network_id{3u}` is a regtest default in a member initializer. It is safe only because of the set-after-construct ordering in `NodeContext`. Same family as failure mode line 290; not filed.
- `sample_cache::fresh` and `gen_fold_vk` derive `canonical_preproc` from an honest sample proof's commitment rather than from `BlockWotsAir::preprocessed_trace` directly. This is relevant to grandchild 150.
- Known pending rebake (fold VKs / verifier profile vs 23/59/62): recorded once as known; no effort spent.

## Items to add to enumeration lists

- **To `security-properties.md`** (under Fixed circuit structure): `Op-class selectors bound by commitments — on real rows, every op-class assignment (DEL, INS, MAT, ISACT, SLOCKW, SRELW, SREGW, SCB2; bridge S_*; WOTS IS_REAL) the AIR grammar admits yields an exec leaf / bridge-op digest / signature / ring commitment set that some node-valid body produces.`
- **To `failure-modes.md`**:
  - `Documentation or automated evidence assumes op-class selectors are preprocessed or VK-committed (a "VK shape" reject channel, or a determinacy-scan structure premise) while the production AIR carries them as witness columns.`
  - `Lane-shared (compact) layout: a shared permutation lane's output is read on a row whose request flag is 0, so the output is unconstrained.` This is latent, since compact is not in production.
- **To `code-locations.md`**:
  - `prover/validity/src/air/block_tx24/compact.rs` `requests()` / `constrain_schedule()` (witness-derived lane flags; non-production).
  - `prover/validity/src/air/multi_wots_batch24.rs:412-456` (`IS_REAL` gating of the ESD/MSD folds).
  - `prover/validity/src/air/bridge_block24.rs:1299-1386` (`RSEL` forcing, per-segment op-class constancy).
  - `formal/docs/raw-witness-inventory.md` (structure premise).
  - `prover/validity/vendor/PLONKY3-MODIFICATIONS.md` #1.
- **To `spec-statements.md`**: none new. The relevant statements are already extracted.

## Missing from targets

None needed.

## Ambiguities / uncertainties

- C as worded ("op-class … fixed by the verifying key") does not match the production design, where op-class is witness bound by commitments. I read it in its strongest form and filed the gap. The coordinator may want to reword C to the structural-selector claim and add the op-class sub-leaf above.
- The C argument depends on grandchild 150 (the preprocessed commitment pinned and derived from the AIR). D's completeness side depends on grandchild 152 (per-thread scoping and panic reset). Neither was audited under its label.
- Every conclusion is from static reading; no build or test was possible. Concrete confirmations:
  - A: a KAT that recomputes `NET_OFF_CLASSED`/`HIST_OFF_CLASSED` and the PI layout table from `build_cyclic_ivc_canonicity_classed`, run against `abi.rs`.
  - B: mutate one weld in the classed fold (for example drop `c_bind_bridge_domain`) and confirm a forged-height bridge aggregate fails.
  - C: delete `block_tx24.rs:3413` in a scratch copy and confirm the free-witness scan still passes.
  - D: run `FoldCore::fold` on a non-genesis base-fee block from a rayon worker thread and confirm the result is `BlockTraceUnsatisfiable`, not a wrong proof.

## Coordinator note (audit-execute, 2026-12-19)

- The readback labels A–D matched the dispatch. Lines 147, 148, 149 and 151 of security-properties.md were ticked. Their grandchildren (150, 152) were not ticked.
- Under the operator's instructions for this run, the proposed list additions above (one sub-property, two failure modes, four code locations) were **not applied** to the list files. They are recorded here only.
- Missing from targets: none reported.
