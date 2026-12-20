# Sub-property Audit Run: transaction-authorization children (digest, signature, effect summary) + realized fee / vsize

**Batch**: `security-properties.md` lines 62, 63, 64 (children of "Transaction authorization agreement") and line 67 (first child of "Fee agreement").

**Items audited** (aviation-style readback):
- A (Signing-digest agreement): argument closes. The node (`node/src/tx/transaction.cpp:StructWord`, `TxidWithDomain`), the circuit (`air/block_tx24.rs` 4054-4190 W0/DIGIN/CPERM/DIGACC, 4192-4280 message weld; fold screen `tx_wire::dig` + `digest_w24`) and the signer (`wallet/walletd/src/node_tx.cpp:node_digest`, which calls the node's own `specie::tx::Txid`) compute the same W0 layout, appended commitments, last-output change word and version suffix in the same order. Every W0 cell in the AIR is anchored.
- B (Signature verification agreement): argument closes. Native `VerifyXmssSig` -> `specie_xmss::deserialize` / `verify_wire` / `specie_wots::message_digits` (`node/consensus/xmss_w24.hpp`, `wots.hpp`) and the signature AIR (`air/multi_wots_batch24.rs::eval_embedded`, `air/block_wots24.rs::eval_xmss_inline`) define the same relation, against the deleted coin's owner and the same per-tx message: digits, checksum, chain tweak, compression, per-leaf kp, auth direction, level tweak, parent index and leaf index < 2^16.
- C (Effect-summary binding): argument closes. In segment order, each tx's DIGACC absorbs exactly its executed deletes, outputs (last as change word) and lock/register suffix. Signed counts equal executed counts. The fee ceiling and expiry are the signed limbs. The suffix cells are welded to the executed lock/register cells (LKD == LK2D). Each executed delete carries one verified signature, in order and with multiplicity.
- D (Realized-fee and vsize agreement): argument closes. vsize is `19 + {0,156,200} + 7300*n_in + 104*n_out` on both sides (`ledger.hpp:193-204`, `state_machine.rs:226-249`, AIR `block_tx24.rs:3626-3629`). The AIR's base-2^8 convolution with remainder in `[0, 7526]` is an exact integer identity, so `FEE = floor(b*vsize/7527)`. Its carry ranges admit every tx whose realized fee is < 2^32. The node rejects every tx whose fee is >= 2^32 (fee ceiling), so the verdicts coincide.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified** (each argued in this run):
- Inside A: `Digest W0 cells are anchored in-circuit` — the version limb comes from the tx-constant SLKTX/SRGTX selectors, which are tied to the following lock/register segment. `W0F[0..2]` -> HCNT == NIN/NOUT at tx end. `W0F[2..4]` -> FMAX (16-bit, fee ceiling). `W0F[4..6]` -> EXPB (16-bit, expiry). Limbs 8-11 come from PI_NETWORK and the fork table at PI_HEIGHT. Closes.
- Inside A: `Message expansion reads the canonical representative` — native `permute24` is canonical u32 arithmetic with `& 0xFFFF`. In-circuit, `MLANES = word16 + 2^16*high15` plus the MWZ/MWINV band check forbids the x+p alias. Closes.
- Inside A: `Signer digest path` — walletd `node_digest` -> node `specie::tx::Txid` at the fork's activation height. The C++ (weak) and Rust `specie_tx_digest` exports have identical parse/digest/return conventions. Closes.
- Inside B: `WOTS chain/digit/checksum AIR equals native` — closes.
- Inside B: `XMSS auth-path AIR equals native, including the leaf-index bound` — closes.
- Inside B/C: `Batch–block (owner, message) sequence correspondence` — RSD/MSD over IS_REAL groups vs OWD/MSGD over active deletes, welded through the same PIs. Closes.
- Inside C: `Suffix weld aligns per transaction` — LKD (host SLF rows 2-4, or row 2 for v3) vs LK2D (lock rows 0, 1, second-to-last; register row 0). Closes.
- Inside D: `Realized-fee division exact and complete over the node domain` — closes.

**Context loaded**:
- Native: `node/src/tx/transaction.cpp` (constants, `StructWord`, `LockWord`, `RegParamsChainId`, `derived_mint_commitment`, `ReadTxFrom`, `Commitment`, `TxidWithDomain`, `Txid`, `VerifyTxSignatures*`); `node/src/ledger/xmss_verify.cpp`, `sig_scheme.h`; `node/consensus/wots.hpp`, `xmss_w24.hpp`, `poseidon2_w24.hpp` (`permute24` canonicity, `mint_commitment_12`), `registry_tree.hpp` (DOM_CHAIN_ID), `ledger.hpp` (wire-size constants, `vsize`, `VSIZE_REF`, `realized_fee`); `node/src/tx/tx_digest_abi.cpp`.
- Signer: `wallet/walletd/src/node_tx.cpp` (`to_node_tx`, `node_digest`, `check_replay_wire`), `wallet/core/src/tx_sign.cpp` (header).
- Circuit/fold: `prover/validity/src/digest_w24.rs` (all), `tx_wire.rs::dig`/`specie_tx_digest`/`LockFields::mint_commitment`/`RegParams::param_words`, `hash.rs::mint_commitment_12`, `bridge_register.rs::chain_id_12`, `xmss_sig.rs` (`deserialize`, `verify`), `state_machine.rs` 220-275, `poseidon2_w24.rs` (`pend_out`, `perm_block`, `hash_two_n12`); `air/block_tx24.rs` 3565-3700 (NIN/NOUT/IAMT/OSUM, conservation, vsize, realized-fee convolution, caps), 3826-3900 (lock weld, fee digest, owner/message digests), 4054-4350 (digest gating, W0, fork table, CPERM/change word, DIGACC, message expansion/fold/LCMP, TXMSG latch, FMAX/HCNT, fee ceiling, expiry), preprocessed rows 3259-3263; `air/multi_wots_batch24.rs` (selectors, preprocessed, `eval_embedded`); `air/block_wots24.rs` (preprocessed, `eval_layout`, `xmss_root_from_leaf`, `fill_xmss_region`, `eval_xmss_inline`, XMSS_INLINE_PAD); `prover/fold/specie-fold/src/prove.rs::parse_block_body` (digest, segment construction, signature screen, padding), `fold_core.rs` 690-850 (BlockWotsAir construction, economics flag, n_tx).
- Spec statements: `#def-digest-initial-word`, `#def-digest-appended-words`, `#def-digest-message-expansion`, `#def-sig-encoding`, `#txwire-field-layout`, `#rule-validtx-4-realized-fee`, `#blockproof-tx-auth-eff`, `#blockproof-eff-digest-expiry-ceiling`, `#blockproof-padding-prefix`, `#blockproof-pi-digests`, `#bvpaper-realized-fee-bound`, constants line 885.
- Failure modes: lines 16-21, 95-137, 160, 309-310, 321-322, 341.
- Conformance (reference only): `xmss_signature_kats.json` (params, 11 negatives), `tx_kats.json`, `fee_model_kats.json`, `KAT-CONSUMERS.md`.
- Prior runs read as research: `body-commit-limits-txshape-auth-children.md` (D), `txauth-expiry-fee-conservation.md` (A, C).

## Argument summary

Adversary for all items: a transaction author or block producer choosing body contents within the encoding, and a prover choosing any witness. They cannot forge XMSS/WOTS signatures or find Poseidon2 collisions. The positive arguments below use collision resistance of `hash_two_n12` / the width-24 permutation (shared primitive; the hash-agreement sibling is out of batch).

### A: Signing-digest agreement

**Claim (strongest reading).** For every tx admitted by both parsers, three digests are equal: the native `TxidWithDomain(tx, domain_limbs(net, h))`, the digest whose expanded message the circuit checks for that tx at the authenticated (network, height), and the digest the signer signs. The circuit admits no other digest for the executed effects.

A.1 **W0 layout.** Native `StructWord` (`transaction.cpp:84-103`) is `[0x53505458, v, n_in, n_out, fee&0xFFFF, (fee>>16)&0xFFFF, exp&0xFFFF, (exp>>16)&0xFFFF, N0, N1, D0, D1]`, the same as `#def-digest-initial-word`. Rust `struct_word_versioned` (`digest_w24.rs`) gives the same limbs. AIR `w0(i)` (`block_tx24.rs:4103-4117`): limb 0 is the constant DOM_DIGEST; limb 1 is `1 + SLKTX + 2*SRGTX`; limbs 2..7 are `W0F[0..6]`; limbs 8, 9 are `PI_NETWORK`; limbs 10, 11 are `FD_D`. These enter `DIGIN` only at `grst = sc1*STXSW` (4119-4121); otherwise `DIGIN = DIGACC`.

A.2 **Every W0 cell is tied to an authoritative value (AUDIT-GUIDE §8).**
- Version: `SLKTX`/`SRGTX` are boolean, mutually exclusive and constant across a tx (`intra_tx`, 4084-4086). `STXEW*SLKTX` forces a following lock segment and `STXEW*next[SLOCKW]` forces SLKTX (4075, 4087). The same holds for register (4078-4080). So the signed version is the executed tx kind.
- Counts: `HCNT = W0F[0..2]` at grst, carried until the next `SDIGRST`, and equal to `NIN`/`NOUT` at `STXEW` (4286-4294). `NIN`/`NOUT` count the executed deletes and outputs of this tx (3576-3583).
- Fee ceiling: `FMAX = W0F[2..4]` at grst, carried, and 16-bit by `FMAXB` at `STXEW` (4280-4285, 4303-4304). Used in `FMAX - (FEE+SEC) = FDB >= 0` (4316-4318).
- Expiry: `W0F[4..6]` is 16-bit via `EXPB` at grst and `W0F[4..6] - PI_HEIGHT = EDB >= 0` (4330-4347).
- Domain: `PI_NETWORK` and `FD_D` equal the one-hot-selected table pair whose height window contains `PI_HEIGHT` (4124-4177). The fold pins `PI_NETWORK` to genesis (sibling, ticked).
- Width: native `fee_max`, `expiry` and `a_lock` are `<= A_MAX = 2^32-1` (`ReadTxFrom`, `TxidWithDomain`, `poseidon2.hpp:87`). The 16-bit two-limb split is therefore lossless on both sides (failure mode line 104 does not occur). All other limbs are `< 2^16` or the constant tags, so they are canonical and `PutU32LE`/`F::new` agree.

A.3 **Appended words.**
- Inputs: native `Commitment(amount, owner, salt)`. AIR `CPERM = oo` on `gnlast = sdf_v1*(1-SLASTOUT)` rows (4180-4182), where `oo` is the delete segment's row-1 commitment, i.e. the leaf deleted from the tree.
- Non-last outputs: the same, with `oo` = the inserted commitment.
- Last output: native `H2(H2([LAST,0^11], owner), salt)` (`transaction.cpp:384-390`). AIR `CPERM = cw_out` on `glast`, with `cw_in = [CWTAG out (H([LAST,0..], CWOWN)), INO[N2..] at row 1 = salt]` and `CWOWN` = row-0 owner (4091-4101, 4183-4185). The owner and salt are therefore the ones hashed into the inserted commitment, and the amount is free on both sides.
- `SLASTOUT = sdf_v1*OUT*(1-HASNEXT)`, so exactly the last output of each tx uses the change word, for v1, v2 and v3 alike (native: `if (n_out > 0)` irrespective of version).
- Fold gating `sdf = sc1*(DEL + OUT*ANYDEL) + SLF` (4062) folds once per active delete/output, at row 1.

A.4 **Version suffix.**
- v2: native folds `derived_mint_commitment()`, `chain_id`, `LockWord(a_lock)` (`transaction.cpp:401-412`). Rust `seed_lock` uses the same order.
- AIR: `SLF = HOSTW*(pp2 + (pp3+pp4)*(1-SRGTX))` folds `CPERM` on rows 2, 3, 4 of the host (last-output) segment (4067-4073). The `LKD == LK2D` weld (3830-3851) equates the sequence of those `CPERM`s with the lock segment's row-0 owner, row-1 salt and `LWORD` (= the lock segment's row-0 amount word, 16+16-bit range-checked, upper ten limbs zero). That equals native `LockWord = [lo16, hi16, 0^10]`.
- The fold builds the lock segment as `(amount = a_lock, owner = mint_commitment, salt = chain_id)` (`prove.rs:319-321`), so the honest suffix order equals native.
- v3: one suffix word. Host row 2 is welded to the register segment's row-0 owner = `RegParams::chain_id` (fold `prove.rs:323-325`). Rust `chain_id_12` (seed `[0x43484944, 0^11]`, folding burn_contract, anchor_genesis, recovery_rule, release_vk_commit, `[env, stale, 0^10]`) equals native `RegParamsChainId` (`transaction.cpp:146-158`).
- Rust `hash::mint_commitment_12(selector, chain_id, dest, nonce)` equals native `mint_commitment_12(chain_id, selector, dest, nonce)`: the parameter order differs but the computation is the same (`H(H(H([DOM_BRIDGE_MINT, selector], chain_id), dest), nonce)`).

A.5 **Finality of DIGACC at expansion.** The message expansion reads `DIGACC` at row 2 (`LEXP`) of the SLO segment. SLO is the last output for v1 (row 1 is that output's own fold) and the lock/register segment for v2/v3 (the host's suffix folds end at host row 4). So the expanded seed is the full digest. `SLO_SEG = SLASTOUT*(1-SLKTX-SRGTX) + SLOCKW + SREGW` at sc1, constant within the segment (4200-4205).

A.6 **Message expansion.** Native `expand_seed_to_message`: `s = [seed, DOM_DIGEST, 0^11]`, `permute24`, `msg[i] = s[i] & 0xFFFF`, with canonical u32 arithmetic (`poseidon2_w24.hpp:4,101-117`). Rust uses `blk[pend_out(i)] & 0xFFFF` over the final full-round outputs.
- AIR: `MEXP = perm([DIGACC, DOM_DIGEST, 0^11])`. `MLANES[i] = MEXP[pend_out(i)]` at LEXP (row 2). On each LFOLD row (2..17), the AIR decomposes `MLANES[0] = word16 + 2^16*high15` and folds `MACC <- H(MACC, [word,0^11])`, then shifts. At LCMP (row 18), `MACC == TXMSG` (4207-4268; preprocessed 3259-3263).
- Canonical read: `MWZ`/`MWINV` (4229-4237) force a lane with bits 24..30 all set to have low 24 bits zero, i.e. to equal `p-1`. The x+p alias is therefore excluded and `word` is the canonical low 16 bits, as natively (`#def-digest-message-expansion`).

A.7 **Signer.** walletd `node_digest` builds the node `SpecieTransaction` (`to_node_tx`) and calls `specie::tx::Txid(nt, network_id, h_fork)`, where `h_fork` is the activation height of the stamped fork. This is the native digest (`node_tx.cpp:141-160`). The Python functional lib uses `specie_tx_digest`, which is defined weakly in C++ (`tx_digest_abi.cpp`) and strongly in Rust (`tx_wire.rs:928`). Both parse strictly, map unknown networks to -1, return 1 on success and compute the same digest (A.1-A.4). Which symbol a binary resolves therefore does not change the value (that question belongs to the single-implementation-per-ABI-symbol sibling).

A.8 **Fold screen = native.** `parse_block_body` computes `d = dig(c, tx, trace_signing_domain())` and screens every input with Rust `xmss_sig::verify` (`prove.rs:302-345`). With the domain set by `TraceDomainGuard` (prior run; ambient-context sibling), `d` equals the native txid.

**Failure-mode cross-check (lines 103-109).**
- mod 2^32: not applicable (all values `<= A_MAX`).
- W0 limb order: same.
- Last-output encoding: same tag, no amount, owner then salt.
- Suffix order and derivation: same.
- Executed variant not tied to the wire: the circuit signs the executed segments, and a different variant needs a fresh owner signature. Body variants are the spec-waived `payloadRoot` division (prior run A.3).
- Default/thread-local domain in-circuit: no. Limbs 8-11 are PI/table-bound. The thread-local affects only witness generation, i.e. completeness.

**Confirm/refute.** (i) Mock-prove (`trace_check::check_trace`) a v1 tx whose trace `txfe` fee differs from the signed `fee_max` by 2^16: expect an LCMP failure. (ii) A v2 tx with the lock segment's salt changed: expect the weld (`LKD == LK2D`) or LCMP failure. (iii) Feed `tx_kats.json` through both `specie::tx::Txid` and `tx_wire::dig`, with fee/expiry at `A_MAX` and at 0x0001_0000.

**Conclusion A.** The argument closes.

### B: Signature verification agreement

**Claim.** For owner `o` and digest `d`: native accepts the wire signature iff `deserialize` succeeds and `verify_wire(o, s, message_digits(d))`. The AIR is satisfiable for that input iff there exist `(sigma[133], kp[5], auth[16], path bits, kp_tree[4])` over F with the same relation. Since every native-parseable value is a canonical field element and every field element has a canonical encoding, the two relations accept the same set.

B.1 **Digits.** Native `digits_from_message`: digit `8w+k = (msg[w] >> 2k) & 3`, and checksum `cs = 384 - sum` in 5 base-4 digits, LSB first (`wots.hpp:84-103`, Rust identical).
- AIR: `D0, D1` boolean per chain row with `d = D0 + 2*D1`. `WACC` resets at `PWSTART`. `WORD = sum_{k<8} d_{8w+k}*4^k` at `PWEND`. `MACC` starts at 0 at `sfirst` and absorbs `[WORD, 0^11]` at each `PWEND`, giving the 16-word message at row 127. `TACC + d*ptcoef` over rows 0..132 equals `CS_TOTAL = 384`, with `ptcoef = 1` for message rows and `4^(r-128)` for checksum rows (`multi_wots_batch24.rs:313-337, 435-445`).
- Since `0 <= sum <= 384` and base-4 with five digits in [0,3] is unique, the checksum digits equal native.
- `WORD < 2^16` and the block-side word is `< 2^16`. Equal hash folds force equal words, and so the same digits as `digits_from_message(expand(d))`.

B.2 **Chains.** AIR `a_{t+1} = perm([a_t, DOM_CHAIN, PCHIDX, d+t, KPW(5), 0^3])` for t = 0, 1, 2, and `E = a3/a2/a1/a0` for `d = 0/1/2/3` (372-398). Native `chain(sigma_i, kp, i, d, 3)` applies steps `j = d..2` with tweak `[DOM_CHAIN, i, j, kp(5), 0^4]`. Both use 3 - d steps at the same absolute positions, and `PCHIDX` is the preprocessed chain index.

B.3 **Leaf compression.** `LEFT_1 = E_0` (sfirst), `LEFT_{r+1} = H(LEFT_r, E_r)` (sadv, rows 1..131). `CPK = H(H(LEFT_132, E_132), [DOM_PK, KPW(5), 0^6])` at row 132. `KPW` is constant over rows 0..132 (`kplink`). This equals native `compress_pk(ends, sig.wots.kp)`. Neither side re-derives the per-leaf kp from `kp_tree`.

B.4 **Auth path and leaf index.** `PA_SEAM` sets `A_NODE` at row 133 to the row-132 `CPK`. On the 16 `PA_ROW`s, `A_BIT` is boolean, `inner = H(bit ? (sib, node) : (node, sib))` and `outer = H(inner, [DOM_TREE, PA_HT, A_PIDX, A_KPX(4), 0^5])`. `PA_LINK` carries node, KPX and `next GIDX = PIDX`. `GIDX = 2*PIDX + bit`, and `PIDX = 0` at `PA_LAST` (`block_wots24.rs:559-631`).
- So `GIDX_0 = sum bit_ht*2^ht < 2^16`, and the `PIDX` at level ht equals `GIDX_0 >> (ht+1)`. This is native `verify`: `pidx = i >> 1`, `(i&1)==0 -> (node, auth)`, tweak `[DOM_TREE, ht, pidx, kp_tree(4)]`, with `leaf_index < 2^16` enforced by `deserialize` and `verify_wire` (`xmss_w24.hpp`).
- No off-by-one: H = 16 on both sides, the bound is strict on both, and `XMSS_SIG_BYTES = 7192` on both.

B.5 **Owner and message anchoring (§8).**
- `A_RSDL` folds `outer_out` at `PA_LAST` for groups with `IS_REAL` (group-constant via `glink`). At `PA_RSDBIND` (the last group's last auth row) it must equal PI `[54,66)` (owner digest).
- The block AIR's `OWD` folds `INO[12..24)` at row 0 of each active delete, which is the owner Word hashed into the deleted commitment, and must equal the same PI (3874-3884).
- Messages: `MSD` (IS_REAL groups, row 127) and `MSGD` (`MSG` per active delete, with `MSG == TXMSG`) are both bound to PI `[78,90)` (3886-3896, 3898-3900).
- These are order-sensitive folds with one entry per element. So the j-th real group's XMSS root is the j-th executed input's owner, and its message is that input's tx message, with matching count.
- The fold pushes signatures in tx order, input order, matching the segment order (`prove.rs:302-345`).

B.6 **Completeness.** Native-valid implies the Rust screen passes: Rust `xmss_sig::deserialize`/`verify` checks exactly what native checks (exact length, canonical sigma/auth/kp/kp_tree, `leaf_index < 2^16`). The honest fill (`fill_xmss_region`, `build_trace_nreal`) then satisfies the AIR. Padding groups use `IS_REAL = 0` with checksum-valid pad digits (`prove.rs:358-368`).

**Failure-mode cross-check (lines 110-121).**
- Expansion and digits: same (B.1, A.6).
- Checksum width: 5 base-4 digits on both sides.
- Chain tweak, step index and kp placement: same.
- Per-leaf randomizer: taken from the signature on both sides.
- Auth direction, level tweak, parent index and leaf bound: same.
- Owner vs leaf: the root on both sides (`XMSS_CONSTRAIN = true`, ESD left unbound).
- Floating signature cells: anchored (B.5).
- Padding counted as real: excluded by the hash-chain count.
- Zero-input tx: the native gate rejects it (`validate_inner`), and the circuit cannot express it.
- Parse vs verify failure: both are block rejects natively, and unprovable in-circuit.

**Confirm/refute.**
- Mock-prove with: one checksum digit flipped (expect `PSLAST`); a root of another owner (expect `PA_RSDBIND`); `PIDX != 0` at the top level (expect `PA_LAST`); `IS_REAL` toggled mid-group (expect `glink`).
- Run every `xmss_signature_kats.json` negative through both `specie_xmss::verify_wire` and `xmss_sig::verify`, and through the AIR via `check_trace` with that signature substituted.

**Conclusion B.** The argument closes.

### C: Effect-summary binding

**Claim.** For every tx the circuit executes, its executed effects are exactly what the owner signed, with no omission, no extra effect and the right multiplicity: the deletes (as commitments), the outputs (non-last as commitments, last as owner/salt), the lock amount/mint commitment/chain id (v2) or chain id (v3), the fee ceiling and the expiry.

C.1 **Structure.**
- A tx starts at a delete (`STXSW = DEL*(1-PREVDEL)`).
- An output must follow a delete or output.
- A v1 tx ends at its last output. A v2/v3 tx ends at its single output and is followed by exactly one lock/register segment.
- Every started tx ends (`TXIDX == TXEND` at SFIN under economics; `economics: true` at `fold_core.rs:831`, `prove.rs:1134`).
- So each executed tx is `del^n_in out^n_out [lock|reg]`, and no active DEL or OUT lies outside a tx. This is the tx-shape sibling (ticked), re-checked against 3373-3426 and 4054-4088.

C.2 **Digest coverage.**
- Each active DEL/OUT contributes one fold at its row 1 (A.3).
- `HCNT == NIN/NOUT` ties the signed counts to the executed counts, and the fold has no padding or length suffix.
- An omitted or duplicated effect therefore changes either the count limbs or the fold. A reordering changes the fold.
- Inactive segments (`ISACT = 0`) have no DEL/INS, no tree effect (the leaf is a commitment only if ISACT) and no fold.

C.3 **Bridge-specific fields.**
- The lock amount used in conservation (`LKA` = the lock segment's row-0 limbs, 3853-3855), the lock's execution leaf (`ONODE = H(amount_word, owner)`) and the signed lock word (`LWORD`) are the same cells.
- The signed mint commitment and chain id are the lock segment's owner/salt (welded, A.4).
- The register's signed chain id is the register segment's owner, which also enters its execution leaf (`H(owner, owner)`).
- Whether those words also drive the registry/reserve update belongs to the bridge-lock and registration siblings (not in batch).

C.4 **Fee ceiling and expiry** use the signed limbs (A.2). The floating last-output amount is unsigned on both sides and is fixed by exact conservation (conservation sibling, ticked).

C.5 **Signature per executed input** (B.5): exactly one real signature group per active delete, in order, each over its tx's message.

**Failure-mode cross-check (lines 122-126).**
- Multiplicity: C.2.
- Lock/registration fields: C.3.
- Non-last output amounts: bound through their commitments.
- Witness cells consistent with the execution leaf but not with the tree update: the commitment `oo` folded into the digest is the same row-1 output used as the old/new leaf at level 0 (3490-3522) and as the execution-leaf right-hand word.

**Confirm/refute.** Mock-prove: a v1 tx with an extra active output segment not in the signed digest (expect LCMP or `HCNT` mismatch); a v2 tx whose lock amount differs from the signed `a_lock` (expect the weld); and a two-input tx with the two input segments swapped (expect LCMP).

**Conclusion C.** The argument closes.

### D: Realized-fee and vsize agreement

**Claim.** For each tx, natively `realized = floor(b*vsize(v,n_in,n_out)/7527)`, computed in u128 (`ledger.hpp:214-220`; Rust `state_machine.rs:272-274` identical). In-circuit, `FEE` equals the same integer for the same `b` (header baseFee = PI_FEE, single-base-fee sibling) and the same vsize.

D.1 **vsize identity.**
- Native (`ledger.hpp:193-204`) and Rust (`state_machine.rs:226-249`) both use `WIRE_FIXED = 19`, `WIRE_PER_INPUT = 8+48+48+4+7192 = 7300`, `WIRE_PER_OUTPUT = 104`, v2 extra 156, v3 extra 200, and `VSIZE_REF = 19+7300+208 = 7527`.
- This matches `#rule-validtx-4-realized-fee` ("canonical serialized length excluding placement fields"): per input, idx is excluded and sig_len is counted; per output, idx is excluded. Native valid signatures are exactly 7192 bytes, so the constant equals the true length.
- AIR (3626-3629): `vsize = WIRE_FIXED + SLKTX*WIRE_LOCK_EXTRA + SRGTX*WIRE_V3_EXTRA + NIN*WIRE_PER_INPUT + NOUT*WIRE_PER_OUTPUT` at `stxe`, using the Rust constants. `NIN`/`NOUT` are the executed (= signed) counts, and `SLKTX`/`SRGTX` are the signed version (A.2).
- walletd static-asserts its fee constants against `specie_core` (`node_tx.cpp:29-34`).

D.2 **Exact division.**
- `b = b0 + 2^16*b1` with 16-bit limbs (`PI_FEE+2,+3 = 0` at stxe; the fold welds PI_FEE to the header and range-checks it).
- `vsize = vw0 + 2^8*vw1 + 2^16*vw2` (8/8/2 bits; the maximum vsize 237,147 < 2^18).
- `FEE = FEE_LO + 2^16*FEE_HI` with 16-bit limbs (`FEEB`).
- `rr + rd = 7526` with both 13-bit, so `0 <= rr <= 7526`.
- The five carry equations (3666-3681), with `c_i in [-2^17, 2^17)`, telescope to `b*vsize - 7527*FEE - rr = 0`. Each per-equation magnitude is `< 2^26 << p`, so this is an integer identity and `FEE = floor(b*vsize/7527)` by Euclidean uniqueness.

D.3 **Completeness over the node domain.** For the honest witness:
- `c0 in (-26368, 2^16)`
- `c1 in (-7527, 2^16+2^8)`
- `c2 in (-26400, 66560)`
- `c3 = -b1*vw2`, with `|c3| < 7528` whenever `FEE < 2^32`

These fit `[-2^17, 2^17)`. A tx with `FEE >= 2^32` is unprovable, and the node rejects it too, because `realized + sec <= fee_max <= 2^32-1` (`FeeCeilingExceeded`). The verdicts coincide (`#bvpaper-realized-fee-bound`).

D.4 **Gating.** The block is constrained under `economics`, which is true in both production `BlockWotsAir` constructions (`fold_core.rs:831`, `prove.rs:1134`) and in `pipeline.rs`'s chain AIR.

**Failure-mode cross-check (lines 133-134).**
- vsize definition: the same constants, one u32 per input, idx excluded, signature at full size.
- Quotient width: 32-bit `FEE`, matched by the native ceiling.
- Remainder range: `[0, VSIZE_REF-1]` exactly.
- Rounding: floor on both sides.
- 128-bit vs field: the AIR identity is exact over the integers (D.2).

**Confirm/refute.** KAT sweep comparing `specie_core::realized_fee(vsize(v,i,o))` with the AIR witness (`build_from_witnesses` + `check_trace`) at:
- `b in {2, 65535, 65536, 2^32-1}`;
- `(v,i,o) in {(1,1,1), (1,32,32), (2,32,1), (3,32,1)}`;
- plus a tx with `realized = 2^32-1` exactly (accept iff `fee_max = 2^32-1` and `sec = 0`).

**Conclusion D.** The argument closes.

## Issues filed
- None. Every step closed on the code. No step needed a check I could not locate.

## Unanchored findings
- None.

## Out-of-batch findings
- `#blockproof-padding-prefix` says "real flags MUST form a prefix". The signature batch's `IS_REAL` is only boolean and group-constant (`multi_wots_batch24.rs:409-413`); there is no `real_{k+1} => real_k` constraint (the block AIR's `ISACT` does have one). No agreement impact: RSD and MSD both filter on the same group-constant cell, so a non-prefix assignment yields the same (owner, message) sequence and admits nothing more. This is a spec/code deviation relevant to "Segment and padding neutrality" (line 79, ticked). Not filed. The coordinator may want it noted for that node's re-audit or the spec.
- Prior observation re-confirmed (fee-ceiling sibling, line 69): `FSUMB` bits are recomposed but never booleanity-constrained (`block_tx24.rs:4322-4323`). No impact because `FDB` carries the inequality. Already in `txauth-expiry-fee-conservation.md`.
- The known pending fold-VK / verifier-profile rebake (23/59/62) was not encountered in this batch.

## Out-of-scope observations
- The wallet's `to_node_tx` does not copy v3 `reg_params`. A wallet-built v3 would sign and serialize default params consistently, so there is no native/circuit disagreement. This is a wallet completeness/UX matter.

## Items to add to enumeration lists
- **To `security-properties.md`** (under "Signature verification agreement"): `Batch–block signature correspondence — IS_REAL-filtered root-set and message-set digests of the WOTS/XMSS batch equal the owner and message digests over active deletes, in order and with multiplicity`. (Also proposed by the previous run; still missing.) Under "Signing-digest agreement": `Canonical message-lane read — the in-circuit low-16-bit extraction of each expanded lane uses the canonical representative (x+p alias excluded), matching native canonical u32 arithmetic`.
- **To `failure-modes.md`** (Signing-digest disagreement): `In-circuit message-lane decomposition (low16 + high15) admits the x+p alias for lanes < 2^24-1 when the band check (top-bits popcount) is missing or mis-set, so the circuit's message word differs from the native canonical lane & 0xFFFF`. (Padding): `Signature-batch real flags constrained group-constant but not prefix; padding neutrality then rests on every consumer of IS_REAL filtering identically`.
- **To `code-locations.md`**: `prover/validity/src/air/block_tx24.rs` 4207-4268 (MEXP/MLANES/MWZ/MWINV/MFOLD/LCMP message weld), 4270-4294 (TXMSG latch, FMAX/HCNT latches); `prover/validity/src/air/multi_wots_batch24.rs` `preprocessed_trace` 313-337 (word/checksum coefficient rows); `wallet/walletd/src/node_tx.cpp` `node_digest`/`to_node_tx` (signer digest path, producing tx bytes both sides interpret).
- **To `spec-statements.md`**: none new.

## Missing from targets
- None needed for the argument. A toolchain to run the listed mock-prover and KAT confirmations is absent (already recorded in `missing.md`).

## Ambiguities / uncertainties
- A/B, literal reading: the circuit attests that a valid signature exists over the executed digest, not the wire signature bytes. Agreement is on the relation, and body variants with identical roots are the spec-waived `payloadRoot` division (prior runs). Not filed.
- The arguments assume `emit_site`/`emit_perm` output lanes equal `hash_two_n12`/`permute24` output lanes (hash-primitive agreement sibling, out of batch). Honest traces would fail `check_trace` otherwise, so a mismatch would show up as a completeness failure rather than a silent disagreement.
