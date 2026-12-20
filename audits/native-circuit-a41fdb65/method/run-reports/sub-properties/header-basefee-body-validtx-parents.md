# Sub-property Audit Run: header / base-fee / body / validtx parents

**Batch**: `security-properties.md` top-level parents at lines 38, 46, 52, 59 (internal nodes, audited as parents: the parent claim plus whether the children compose to it)

## Items audited
- A (Header-field rules agree between node and proof): the parent argument closes. All 13 header fields are assigned to a side. Each field is either welded in the classed fold (`canonicity.rs:build_cyclic_ivc_canonicity_classed`) and checked natively, or is native-only and enforced on every header path (`AcceptBlockHeader` -> `CheckBlockHeaderFields` / `ContextualCheckBlockHeader`; `SubmitBlock`; `DeriveCheckedEffects` / `VerifyBlockRootsForAdmission`). The fold adds no restriction on native-only fields that a node-valid header could break. No issue filed.
- B (Base-fee update agreement): the parent argument closes. Native `RequiredBaseFee` (`node_context.cpp:153`) and the AIR base-fee fragment (`block_tx24.rs:3937ff`, `base_fee_next_model.rs`) use the same formula. Their B(h)/L(h) inputs are determined by header-committed data, either `executionRoot` + `ringRoot`, or the AIR accumulators bound to the same trace. The fold carry (`canonicity.rs:1155-1180`) matches the node's parent-index derivation, including the genesis base step. In-circuit widths cover the node domain. No issue filed.
- C (Block body interpretation agreement): the argument closes for the post-state. It closes for the verdict only under the spec's stated division of labour: `payloadRoot`, and therefore "which body", is native-only. The node parses the relayed framing (`DeserializeBlockBody`) and re-serializes a producer framing (`SerializeProducerBody`), which the Rust fold parses (`deserialize_producer_body_batch_v2` -> `parse_block_body`). Post-state agreement does not depend on the body bytes the prover used: every effect is bound through header roots that the node recomputes from its own parse. Codec-level agreement (C++ codec vs `tx_wire`) is a child and needs its own dispatch. No issue filed. One design-level ambiguity is recorded below.
- D (Transaction validity agreement (`rule:validtx`)): the parent argument closes. Each native per-tx check in `specie_core::validate_inner` / `validate` / `validate_bridge_lock` / `validate_bridge_register` / `validate_block` (`node/consensus/ledger.hpp:331-616`) has an in-circuit counterpart with matching integer semantics and widths (`block_tx24.rs`: fee ceiling 4296-4327, expiry 4329-4347, conservation 3596-3608, realized fee 3665-3681, security fee 4367-4420, counts 3683-3691, floor 3698-3707, lock minimum 3709-3721). The only native-only per-tx rules are nonempty inputs/outputs, which are native by necessity and cannot be expressed as a circuit trace. No issue filed.

## Items deferred
- None of A-D. Children I touched but did not argue fully, listed so future dispatches label them:
  - Inside C: "Transaction wire decode agreement" (C++ `ReadTxFrom` vs Rust `parse_tx`/`xmss_sig::deserialize`). I compared only the top-level grammar and the signature-length rule. Re-dispatch focused on `node/src/tx/transaction.cpp:ReadTxFrom/Serialize` vs `prover/validity/src/tx_wire.rs:parse_tx` and `xmss_sig.rs:deserialize`.
  - Inside D: "Transaction authorization agreement" and its three children (digest, WOTS/XMSS, effect-summary binding). Not argued. They need the digest and signature AIRs loaded.
  - Inside A: "Proof-of-work and cumulative-work agreement". I checked only the nBits exponent band against ASERT outputs; `c_nbits_to_target` and the work AIR were not argued.

## Items skipped (with reason)
- None.

## Sub-leaves identified
- Inside A: `Header-field coverage table complete`: every one of the 13 header fields (nVersion, hashPrevBlock, payloadRoot, nTime, nBits, nNonce, stateRoot, rulesVersion, extraNonce, ringRoot, executionRoot, bridgeRoot, baseFee) is assigned to exactly one of: fold weld + native check, native-only, or free (nNonce, extraNonce). The argument closes (table below).
- Inside B: `Occupancy inputs are header-committed`: B(h) and L(h) are functions of per-tx (version, n_in, n_out), n_cb and n_rel. These are fixed by `executionRoot` (op type, tx_index, slot and commitment per op) and `ringRoot` (coinbase count via `ring_leaf` EMPTY padding). So native-from-body and circuit-from-trace values cannot differ for the same header. The argument closes, assuming collision resistance of `executionRoot`/`ringRoot`.
- Inside B: `In-circuit occupancy ranges cover the node domain`: PL_BITS=29 and LD_BITS=14 versus the node maxima (B(h) at most about 4.3 MB under the top class; L at most L_cap at most 512). The argument closes.
- Inside D: `Per-tx native-only residue`: nonempty inputs (`MalformedNoInputs`) and nonempty v1 outputs (`MalformedNoOutputs`) cannot be represented in the trace. A zero-output v1 tx cannot end (the `stxe` constraints), and a zero-input tx cannot start (`stxs` requires a DEL). The argument closes, provided the native check runs at connect (it does: `validate_inner` / `validate`).

## Context loaded
- `security-properties.md`: the full file, especially the four subtrees.
- `spec-statements.md`: header (395-419), payload/body (421-469), PoW (471-487), validtx (499-523), header/basefee (525-549), independence/coinbase (551-575), join/aggproof (577-601), reasons (603-639), proofs/blockproof (641-725), BLOCK-BODY-WIRE-FORMAT (945-970), NativeChecks inventory (1379-1442).
- `code-locations.md`: node chainstate entries (lines 1-160), producer/fold-client entries (404-445). I located others by grep.
- `failure-modes.md`: headings only. The file has no section headings, so I used the operator's four priors as my failure-mode checklist.
- Code read: `node/consensus/ledger.hpp` (1-700), `node/src/consensus/block_shape.hpp`, `node/src/consensus/base_fee.h`, `node/src/ledger/ledger_abi.cpp`, `node/src/node/node_context.cpp` (`RequiredBaseFee`, SubmitBlock 2840-2935, `DeriveV9Transition` 3270-3315, `DeriveCheckedEffects`/admission 3850-3960), `node/src/chainstate/validation.cpp`, `node/src/tx/transaction.cpp` (Serialize/ReadTxFrom/VerifyTxSignatures), `prover/validity/src/state_machine.rs` (fee model), `prover/validity/src/air/base_fee_next_model.rs`, `prover/validity/src/air/block_tx24.rs` (selectors 3325-3480, economics 3560-3720, base fee 3937-4010, floor/lock 4060-4090, fee ceiling/expiry/sec fee 4290-4420), `prover/fold/specie-fold/src/canonicity.rs` (direct 380-647 and classed 676-1206 lanes), `prover/fold/specie-fold/src/gadgets.rs` (`c_pow_hash_combiner`, nBits band), `prover/fold/specie-fold/src/prove.rs` (`parse_block_body`), `prover/validity/src/tx_wire.rs` (`deserialize_producer_body_batch_v2`), `prover/validity/src/xmss_sig.rs` (`deserialize`).

## Argument summary

### A: Header-field rules agree

Claim (strongest reading): for every header H on a path whose verdict the property covers, the node's header verdict equals the fold's, except for rules the spec assigns as native-only (ASERT nBits, MTP-11, future-time, payloadRoot). Those must run natively on every such path, and the fold must not reject any value the node accepts for them.

Field table (fold side = production classed lane `build_cyclic_ivc_canonicity_classed`; native side = `AcceptBlockHeader`/`SubmitBlock`/`DeriveCheckedEffects`):

| Field | Native | Fold | Composition |
|---|---|---|---|
| nVersion | `CheckBlockHeaderFields` exact `== 1` (`validation.cpp:21-31`) | `c_pin_header_limb` to FORMAT_VERSION=1 (`canonicity.rs:906-910`) | Identical, exact on both sides. (The informative NativeChecks inventory #3 says the native check is "a minimum". That is stale; the code is exact.) |
| hashPrevBlock | parent lookup by hash, `MISSING_PREV`/`bad-prevblk` | `id_in == pow_words[HASHPREV]` (`canonicity.rs:1037-1043`), base step `id_initial` bound externally to genesis | Identical: linkage over the same hashPow. |
| payloadRoot | `ComputePayloadRoot` at SubmitBlock (`node_context.cpp:2853-2857`), `DeriveCheckedEffects`, admission | 16-bit range split only (`canonicity.rs:900-901`, `gadgets.rs:482`) | Native-only by spec (#proofs-coverage-remark). The fold imposes no restriction. |
| nTime | MTP and future-time in `ContextualCheckBlockHeader` and again at SubmitBlock (2843) | 16-bit split only | Native-only. The fold accepts every u32. |
| nBits | `ContextualCheckBlockHeader` exact `== GetNextWorkRequired` (ASERT); `CheckProofOfWork` decode | `c_nbits_to_target`, exponent band [1,32], sign bit zero (`gadgets.rs:515-531`), target welded to work proof | ASERT is native-only. The node pins nBits to `GetCompact(T)` with T in [1, powLimit], so the exponent is in [1, 30] and the sign bit is never set. Every node-valid nBits is inside the fold's band. |
| nNonce / extraNonce | free | 16-bit splits | Free on both sides. |
| stateRoot | `PowWords` canonical (limb < p); compared to `ApplyPlaced` root at connect | `c_canonical_msg_word`, welded to block PI `new_root` | Identical. |
| rulesVersion | exact `== RULES_VERSION` | pinned | Identical. |
| ringRoot | `DeriveV9Transition` ring derivation at receipt, connect and admission | welded to ring proof `ring_q_new` | Identical (ring parent). |
| executionRoot | `DeriveV9Transition` `ComputeExecutionRoot` | welded to block PI `op_digest` (offset 42) | Identical. |
| bridgeRoot | `BlockCommit::Connect` 336-345 | `c_bridge_fold_weld` (bridge lane) or zero (no-bridge lane) | Identical (bridge parent). |
| baseFee | `RequiredBaseFee` at receipt (2905-2915), connect (`DeriveCheckedEffects` 3866-3877) and admission (3928-3935) | `pow_words[BASEFEE] == PI_FEE`, upper limbs zero (`canonicity.rs:921-928, 1176-1180`) | Identical (see B). |
| height (derived) | `AddToBlockIndex` parent+1 | `new_height = condition*inner_height + 1`, welded to `PI_HEIGHT` via `c_bind_height_limbs` | Identical. |

Path coverage: the native-only rules run on every path that leads to a connect verdict. Headers enter through `AcceptBlockHeader` (contextual checks are skippable only by the regtest test flag). Bodies enter through `SubmitBlock` (payloadRoot) or are re-derived at connect (`DeriveCheckedEffects` checks payloadRoot, ring/exec roots and baseFee). I found no path where coverage or reconstruct relies on the proof for a native-only field. The coverage gate binds only A's stateRoot, hashPow, height and cumulative work from the node's own index, and every activated block still passes native connect (`rule:aggproof` has no native fallback).

Gap check against prior (1), "field checked natively only at connect but relied on from the proof at coverage or reconstruct": none found. A wrong `baseFee`, `ringRoot` or `executionRoot` discovered at connect yields `BODY_MISMATCH` (block parked, not activated), not acceptance. That is a liveness and disposition question outside this property.

### B: Base-fee update agreement

1. Formula. Native `specie_core::base_fee_next` (`ledger.hpp:120-150`) and `consensus::BaseFeeNext` (`base_fee.h`) compute: selection by cross-multiplication `payload_len*TARGET_LOAD >= load*TARGET_PAYLOAD` (ties to bytes), 128-bit intermediates, `max(1, ...)` step, floor F_FEE and clamp BASE_FEE_MAX before narrowing. The AIR fragment (`block_tx24.rs:3937ff`) follows `base_fee_next_model::check`. It uses the same K_SEL = TP/TL cross-multiplication with ties to bytes (`sel = pl >= K_SEL*ld`), exact byte-limb convolution with signed carries, `dz` bump for the max(1) step, `fl`/`cp` for floor and clamp. The model has an exhaustive-grid test against `state_machine::base_fee_next`. Native and Rust `base_fee_next` are textually equivalent.
2. Inputs B(h), L(h). Native: `TallyTxShape` over the parsed body plus `bb.coinbase.size()` and `bb.releases.size()` (`node_context.cpp:184-186`, `block_shape.hpp`, `ledger.hpp:56-67, 200-213`). Circuit: `VSACC` adds `vsize = WIRE_FIXED + SLKTX*WIRE_LOCK_EXTRA + SRGTX*WIRE_V3_EXTRA + NIN*WIRE_PER_INPUT + NOUT*WIRE_PER_OUTPUT` at each `stxe` row. Framing is `BODY_FRAMING_BYTES + (1+PI_HAS2)*COINBASE_OUTPUT_VBYTES`, and the release term is `RELACC*RELEASE_VBYTES` (`block_tx24.rs:3626-3664`). L is `max(NINACC, ceil(SEGACC/8))` with `segc = scb + SCB2 + sdel + out + SLOCKW + SREGW + srel` (excludes matured, matching S_fee). The constants are equal on both sides (`ledger.hpp:193-213` vs `state_machine.rs:241-268`; static_asserts in `ledger_abi.cpp`). The trace's per-tx shape, n_rel and n_cb are fixed by `executionRoot` (op type and tx_index per op) and `ringRoot`. The node recomputes both from its own body, so the values agree for the same header.
3. Ranges. The AIR range-checks the parent triple as bb < 2^32, pl < 2^29, ld < 2^14. Node maxima: baseFee <= BASE_FEE_MAX = 2^32-1; B(h) is at most about 4.3e6 under TOP_SIG_CLASS = 512 (512 inputs times 7300 bytes plus at most 4095 outputs times 104 bytes); L <= L_cap <= 512. The domain is covered. delta < 2^32 holds because byte occupancy can never exceed TARGET_PAYLOAD under the class bound, and load gives (U-tau)/(8 tau) <= 1/8.
4. Carry and base step. The fold selects `par = condition ? inner_(bf, pl, load) : (BASE_FEE_GENESIS, 0, 0)` and exposes this block's `(header baseFee, PI_PAYLOAD_LEN, PI_BLOCK_LOAD)` as latest (`canonicity.rs:1155-1180`). Natively, block 1's parent is genesis, which has no stored body, so `RequiredBaseFee` takes the (b(0), 0, 0) sentinels. Even with a genesis body, b(1) = F_FEE because the step only decreases from F_FEE = 2 and clamps. The two sides agree.
5. Single base fee. Native `BlockCommit::Connect` receives `base_fee = header.baseFee` (`coin_state_commit_sink_graft.cpp` OnConnect) only after `GetPayload`/`DeriveCheckedEffects` has checked `index.baseFee == RequiredBaseFee`. It uses that value for `realized_fee` and `BurnedFeeAt`. The AIR's realized-fee convolution reads `b0 = PI_FEE`, `b1 = PI_FEE+1` (`block_tx24.rs:3621-3681`), and PI_FEE is welded to the header limbs. Same value on both sides.

Gap check against prior (2), "base fee derived in-circuit from values the node computes from a different byte count or framing": none. B(h) is a count-derived vbyte metric on both sides and never a raw body length. Neither the relayed body's `tx_len` prefixes nor the producer body's emission field enter it.

### C: Block body interpretation agreement

1. Native parse: `tx::DeserializeBlockBody` (relayed framing: no emission field, u32 tx_len per tx, exact parse) is used at SubmitBlock, connect (`BlockCommit::Connect`), `DeriveCheckedEffects`, admission and `RequiredBaseFee`. Every native verdict uses this one parser.
2. Prover input: `BlockWireByHash` serves `header || SerializeProducerBody(bb)`, which the node builds from the parsed bb. The Rust `deserialize_producer_body_batch_v2` re-parses it. Its bounds are no tighter than the node's: n_cb in [1, MAXCB], amounts <= A_MAX, emission == sum(cb) (the node writes it that way), release bounds equal, and no n_tx <= 0xFFFF bound, so it is looser. `parse_block_body` then takes emission from `emission(h)` (`prove.rs:277`), not from the wire field, and derives coinbase salts from height, so the producer-only emission field cannot steer the proof.
3. Interpretation to effects: native `BuildBlockOps` (matured inserts at tx_index 0; per tx: inputs, outputs, then the lock or register op; releases at tx_index n_tx) and the prover's `parse_block_body` segment order (coinbase, matured, then per tx inputs, outputs, lock/register, then releases) yield the same operation list. `executionRoot` (native recompute vs fold weld) equates them.
4. Uncommitted counts: n_tx and the release and batch counts are not payload items. The parse is exact, and items are unambiguous by length and position (tx items are over 7000 bytes, release items 188, coinbase item 57 or 113, matured item 4, 8 or 12). The witness section is committed by SHA-256 in each release leaf.
5. Body committed vs body proved: the fold never sees `payloadRoot`. A third-party aggregate attests only that some trace yields the header's roots. Post-state agreement still holds because every post-state value is a header root the node recomputes from its own body. Verdict agreement for body-only rules (expiry, fee_max, signature) depends on the native-only payloadRoot check, which the spec states explicitly (#proofs-coverage-remark). See Ambiguities.

Gap check against prior (3), relayed vs producer framings: no divergence found in the fields the fold consumes. Codec-level differences between C++ and Rust tx parsing remain for the child dispatch.

### D: Transaction validity agreement

Native per-tx checks and their circuit counterparts:
- Version {1,2,3}: `ReadTxFrom` `IsKnownTxVersion`, `validate_block` 568. Circuit: the SLKTX/SRGTX selectors and `slktx*srgtx = 0` (4078). Version-specific digest is a child.
- Counts: native n_in, n_out <= 32 (`ReadTxFrom`, `validate_inner`). Circuit: `NIN + ninc = 32`, `NOUT + noutc = 32` with 6-bit slack (3683-3687). For v2/v3, native requires n_out == 1; circuit `SLKTX*(NOUT-1) = 0`, `SRGTX*(NOUT-1) = 0` (3690-3691). Same.
- Amount ranges A_MAX = 2^32-1: native explicit; circuit uses two 16-bit limbs. Same.
- FLOOR: native applies it when `outputs.size() >= 2 || v2` (`validate_inner` 365-368; the register single output is exempt). Circuit: `g_floor = sflr + ocm0*SLKTX + ...` with `sflr = ocm0*(prevout OR hasnext)` (3473-3475, 3698). A single-output v3 is exempt because the next row is SREGW, not OUT. Same.
- Fee ceiling: native `(int128)realized + sec > fee_max` with `fee_max <= A_MAX`. Circuit `FSUM = FEE + SEC` with carry, `FMAX - FSUM >= 0` via 32-bit FDB, `fcb2 = 0` (4296-4327). When FEE+SEC >= 2^32 the circuit is unsatisfiable, and the node rejects because fee_max < 2^32. Same verdict.
- Realized fee: native `floor(b*vsize/VSIZE_REF)`. Circuit byte-limb convolution with 18-bit signed carries and remainder `rr + rd = VSIZE_REF-1` (13 bits; VSIZE_REF = 7527 < 8192) (3665-3681). vsize < 2^18 under the 32-in/32-out maximum. Exact.
- Security fee: native `floor(bps(k)*sum_in/1e4)`, k = floor(h/HALVING_INTERVAL), with the table for k >= 11 giving 20. Circuit: era one-hot ERA2[0..27] plus a terminal bit, rem < HALVING_INTERVAL (18 bits), and `bps*IAMT_lo - 1e4*SEC_lo - rr - 2^16 cc = 0`, `bps*IAMT_hi + cc - 1e4*SEC_hi = 0`, rr <= 9999 (4350-4410). All terms stay below p (worst case about 1.78e9 < p), so the identity is exact over the integers.
- Conservation: native exact int128 (`sin - sout - extra == realized + sec`, plus `sout >= sin -> reject`, which is implied because realized >= 1 for b >= 2). Circuit: two limb equations with signed carry q in [-64, 63] (3596-3608). Per-limb magnitudes stay below 2^22, so the identity is exact. Lock amount (`stxlock*LKA`) and registration fee (`SRGTX*REGISTRATION_FEE`) are included on both sides.
- Expiry: native 1 <= expiry <= A_MAX and h <= expiry, at the authenticated index height. Circuit: 32-bit EXPB, HB = PI_HEIGHT, `expiry - h >= 0` via 32-bit EDB (4329-4347). PI_HEIGHT is welded to the fold counter. Same.
- Lock amount: native MIN_LOCK_AMOUNT <= a_lock <= A_MAX. Circuit `g_lock` two-limb `INO - MIN_LOCK >= 0` (3709-3721). Same.
- Membership and slot rules (P2/P3), registry membership for locks and signatures are sibling or child properties outside this parent's composition step.

Composition: the per-tx children (shape, authorization, expiry, fee, conservation, floor/range, parent-root independence) together cover every native `Reject` that a connect-path `validate_block` can return for a single tx. The exceptions are `MalformedNoInputs`/`MalformedNoOutputs` (native by necessity, see the sub-leaf) and the block-level `InputReusedInBlock`/`BridgeTxNotLast` (siblings: state-tree P2 and the bridge-position parent). I found no rule that falls between children.

Gap check against prior (4), widths, limb carries and authenticated height: every width and carry I checked covers the node domain, and every height-dependent per-tx rule reads PI_HEIGHT.

## Issues filed
- None.

## Unanchored findings
- None.

## Out-of-batch findings
- Capacity-class parent: the classed fold takes `class_sel` as a free one-hot (`canonicity.rs:700-710`). It checks only that the selected key's preprocessed commitment is canonical. Nothing ties the selected class to the smallest class >= L_cap, although #def-capclass-selection says "MUST be the smallest". This causes no verdict divergence: the class does not change the post-state, and the node never learns the class. It does mean the "selected and bound in-circuit" part of "Class set and selection agreement" is not met as worded. Suggest the capacity-class dispatch check this.
- Capacity-class parent: `SubmitBlock` checks `BlockCapacityClass(..., matured=0, ...)` (`node_context.cpp:2869-2873`), which is looser than L_cap. This is not a gap: `DeriveV9Transition` (3293-3297) re-checks with the real matured count on receipt-with-parent, connect and admission.
- Build configuration: `SPECIE_FEE_TEST_NODE` (`node/src/node/init.cpp:213-216`, set only for the `specied_fee_fixture` test target in `node/test/CMakeLists.txt:13`) sets regtest `nBaseFeeTargetPayload = 2048`. The node then uses `consensus::BaseFeeNext(..., 2048)`, while the AIR fixes TARGET_PAYLOAD. That test node prescribes base fees no aggregate can prove. It is test-only, so I did not file it.

## Missing from targets
- None needed for this batch.

## Items to add to enumeration lists
- **To `security-properties.md`** (under A): `Header-field coverage table complete — each of the 13 header fields is assigned exactly one enforcement channel (fold weld plus native check, native-only on every header path, or free), and the assignment matches the spec's native-only list.`
- **To `security-properties.md`** (under B): `Occupancy inputs are header-committed — the per-tx version and counts, n_cb and n_rel that B(h) and L(h) are computed from are fixed by executionRoot and ringRoot, so the native (body) and circuit (trace) metrics cannot diverge for the same header.`
- **To `security-properties.md`** (under C): `Producer-only body fields cannot steer the proof — fields present only in the producer framing (the emission u64) are either recomputed by the prover from authenticated values or rejected on mismatch.`
- **To `failure-modes.md`**: `Configured base-fee target diverges from the circuit constant — a node build or chain parameter (nBaseFeeTargetPayload, load target) differs from the TARGET_PAYLOAD/TARGET_LOAD compiled into the block AIR, so the node prescribes base fees no proof can derive.`
- **To `failure-modes.md`**: `Body-variant attestation — an aggregate attests header roots reached by a trace whose transactions differ from the payloadRoot-committed body in fields not committed by any root (expiry, fee_max, signature), so a header whose committed body is node-invalid is still provable.`
- **To `failure-modes.md`**: `Free class selector — the fold verifies a block wrapper under a prover-chosen class key without binding the class to L_cap minimality.`
- **To `code-locations.md`**: `node/src/node/node_context.cpp: RequiredBaseFee()` (lines 153-195) — the native base-fee prescription, including the genesis sentinel and the target-dependent branch. `NodeContext::DeriveV9Transition()` (3270-3315) — the capacity class with the real matured count, the ring and the execution root.
- **To `code-locations.md`**: `prover/fold/specie-fold/src/canonicity.rs: build_cyclic_ivc_canonicity_classed()` (676-1206) — the production header weld table (version pins, root welds, baseFee weld and parent-triple carry, height binding).
- **To `code-locations.md`**: `prover/fold/specie-fold/src/prove.rs: parse_block_body()` (260-405) — the prover's body-to-segment interpretation, including emission from height and segment order.
- **To `code-locations.md`**: `node/src/consensus/base_fee.h: BaseFeeNext()` — the target-parametrised native base-fee kernel used when the target is not the default.
- **To `spec-statements.md`**: nothing new. The cited rules (#rule-basefee-*, #blockproof-basefee-binding, #proofs-coverage-remark, #def-header-*) are already extracted.

## Ambiguities / uncertainties
- Soundness "relative to the node" for body-only rules (C, D). The block AIR enforces expiry, fee ceiling and signatures on the trace, not on the `payloadRoot`-committed body. A tx author who signs two variants of a transaction can make the committed body node-invalid while a valid aggregate still exists for the same header: for example, the variants differ only in `expiry_height`, the committed one is expired, and the proved one is not. The spec accepts this explicitly ("aggregate verification does not establish ... payloadRoot validity"; native validation remains required). The node never activates such a block, and coverage from it only ever covers blocks the node validates itself. I treat this as by-design and did not file it. If the operator reads the main property as requiring the aggregate alone to imply node acceptance of the committed body, this is a design-level gap and a candidate for the design auditor.
- NativeChecks inventory #3 (informative) says the native `formatVersion` check is a minimum. The code (`validation.cpp:26-31`) enforces exact equality. This is stale documentation and does not change any verdict. The mirror-faithfulness dispatch should note it.
- Known and out of scope: the checked-in fold verifying keys and `verifier-profile.json` predate the 23/59/62 recursion-profile raise. I did not touch this.

## Confirmation scenarios (no build tools here; for a future dynamic run)
- B: run `base_fee_next_model::tests::honest_witness_matches_native_on_grid`, plus a differential that feeds `RequiredBaseFee` and the AIR the same `conformance/fee_model_kats.json` rows, including L = 512 and B(h) at the class maximum.
- A: a negative test that builds a header with nBits = GetCompact(1) (exponent 1) and confirms the fold's `c_nbits_to_target` accepts it, which would rule out a completeness gap at extreme difficulty.
- D: mutate `expiry_height` = 2^32-1 and `fee_max` = 2^32-1 in a node-valid block and confirm the fold proves it (32-bit expiry and fee limbs at the boundary).
- C: round-trip each `conformance/producer_body_kats.json` vector through `SerializeProducerBody(DeserializeBlockBody(x))` and Rust `deserialize_producer_body_batch_v2`, and compare segment lists.

## Coordinator note (audit-execute, 2026-12-19)
- Ticked in security-properties.md: A (line 38), B (line 46), C (line 52), D (line 59) — parents only; no children ticked.
- Per operator instruction for this run, the proposed list additions above were NOT applied to the list files; they are recorded here only.
- The design-level ambiguity (trace-vs-payloadRoot body attestation) and the out-of-batch capacity-class selector note are surfaced to the operator for a later spec-statements / capacity-class dispatch.
