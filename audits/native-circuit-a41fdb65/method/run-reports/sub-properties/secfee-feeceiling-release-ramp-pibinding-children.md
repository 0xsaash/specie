# Sub-property Audit Run: security-fee schedule, fee ceiling, release ramp, release proof/PI binding

**Batch**: `security-properties.md#transaction-validity-agreement/fee-agreement` (A, B) and `security-properties.md#bridge-operation-agreement/release-agreement` (C, D)

**Items audited**:
- A (Security-fee schedule agreement: the era index, the `r_bps` table and the `sec_fee` floor over real input amounts are identical on both sides): the argument closes. Native `specie_core::sec_fee_bps/sec_fee` (`node/consensus/ledger.hpp:153-166`) and the block AIR's `ERA2` one-hot plus quotient/remainder (`prover/validity/src/air/block_tx24.rs:4350-4417`) give the same era, rate and floor for every height below p. The only gap is the height-mod-p alias, which is already filed as `block-air-sec-fee-era-reduces-height-mod-p-relies-on-fold-canonical-limbs.md`. I did not file it again.
- B (Fee-ceiling agreement: `realized_fee + sec_fee <= fee_max` is enforced on both sides against the signed `fee_max`): the argument closes. Native `validate_inner` compares in 128-bit against the wire `fee_max` (at most `A_MAX`), at `ledger.hpp:391-394`. In-circuit, `FSUM = FEE + SEC` uses 16-bit limbs with a carry, and `FMAX - FSUM >= 0` is checked with exact 16-bit borrows and `fcb2 = 0` (`block_tx24.rs:4281-4326`). `FMAX` is latched from the signed struct word at the transaction's digest-reset row.
- C (Release height ramp agreement: releases at `height <= AGG_LAG` are rejected identically on both sides): the argument closes. Natively, `PrescreenBody` in `BlockCommit::Connect` (the only connect path) rejects. In-circuit, `srel * (h - 7 - d) = 0` with `d` held to 29 bits (`block_tx24.rs:4041-4052`) leaves release rows unsatisfiable for h ≤ 6. The prover screens (`fold_core.rs:279`, `prove.rs:820`, `fold_core.rs:373`) draw the same boundary.
- D (Release proof and public-input binding agreement, internal node: batch proof, VK commitment, `D_release` pin, parameter opening, `chain_id`, contract, anchor, `b_cnt` and `batch_digest` equalities enforced identically by native release validation and by the aggregate): the argument closes for D's own claim. Every listed equality is checked on both sides against values derived the same way: native `screen::accept_batch_release_inner` plus `vk::verify_batch_burn_wrap`, and in-circuit `pipeline::bridge_block_uniform_circuit` plus the `bridge_block24` AIR plus `gadgets::c_bind_bridge_domain`. Where the two sides diverge, the divergence falls inside D's unlabeled children (proof shape and common data) or the known pending rebake. Details below.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Sec-fee base is the per-transaction input-limb accumulator`. The in-circuit `IAMT` (unnormalised 16-bit limb sums) equals the native u64 `sum_in` over the same transaction's inputs, and the quotient/remainder identity cannot wrap for that limb range. The argument closes (see A, step 4).
- Inside D: `Release statement domain binding`. The batch digest seed's network and fork-id limbs in the bridge AIR are tied to the block's network and height. The argument closes via `c_bind_bridge_domain`, gated on a nonzero `bridgeOpDigest`.

**Context loaded**:
- Lists: the property paragraph; `failure-modes.md` 132-137 (fee), 180 and 209-212 (ramp), 344 (bit decomposition at field width), 385 (mirror drift); `spec-statements.md` `#rule-secfee`, `#rule-validtx-4-realized-fee`, `#blockproof-eff-digest-expiry-ceiling`, `#rule-releaseheight`, `#secpaper-opdigest-omits-feemax-expiry`, and the native-checks premise at 1413/1437; `code-locations.md` entries for `ledger.hpp`, `block_tx24.rs`, `block_prescreen.hpp`, `bridge_state.cpp`, `state_machine.rs`.
- Code read: `node/consensus/ledger.hpp` (fees, `validate_inner`, `validate*`); `node/src/chainstate/{block_commit.cpp, block_prescreen.hpp, bridge_state.cpp, coin_state_commit_sink_graft.cpp}`; `node/src/tx/transaction.cpp:ReadBridgeInSections`; `node/src/consensus/fold/release_verifier_fold.cpp`; `prover/validity/src/air/block_tx24.rs` (3540-3680, 4030-4140, 4270-4420, witness 2120-2235 and 2445-2460); `prover/validity/src/air/bridge_block24.rs` (1340-1700, 2080-2136); `prover/validity/src/{bridge_verify.rs, bridge_register.rs, tx_wire.rs pw, signing_domain.rs}`; `prover/fold/specie-fold/src/{abi.rs, screen.rs, vk.rs, pipeline.rs 565-576/799-1010/1115-1145, prove.rs 270-290/805-840/1010-1110, fold_core.rs 365-380, gadgets.rs 121-142/209-234}`.
- Existing issues checked for duplicates: all 17 files in `issues/plausible/`.

## Argument summary

### A: Security-fee schedule agreement

Claim (strongest reading): for every node-admitted transaction at authenticated height h, the circuit's `SEC` cell at the transaction-end row equals `floor(r_bps[floor(h/210000)] * Σ_real a_in / 10^4)`, where `r_bps = [4×7, 12, 16, 18, 19]` and 20 for k ≥ 11. This is exactly what the node computes, and no other `SEC` value satisfies the AIR.

1. **Native.** `ledger.hpp:157-166` computes `k = h / HALVING_INTERVAL`, takes `SEC_FEE_BPS[k]`, or 20 when k ≥ 11, then `sum_in * bps / 10000` in u128. `validate_inner` calls `sec_fee(fx.height, (uint64_t)sin)`, where `sin` is the `__int128` sum of every input of the transaction (at most 32·A_MAX < 2^37). `validate_block` adds `sec_fee_of` (u64 sum, same value) to the coinbase requirement. Every node caller (`ledger_abi.cpp:164`, `fee_assembly.hpp`, `bridge_state.hpp:148`, mempool, RPC) forwards to `specie_core::sec_fee`, so there is one native table. `fx.height` is `index.nHeight`, passed through `CoinStateCommitSink → BlockCommit::Connect → specie_ledger_check_block_view`.
2. **Table identity.** The AIR imports `SEC_FEE_BPS`, `SEC_FEE_BPS_MAX` and `HALVING_INTERVAL` from `prover/validity/src/state_machine.rs:37,146-148`, which hold the same values as the C++ table. The Rust slots k = 11..26 and the terminal slot 27 all map to `SEC_FEE_BPS_MAX = 20` (`block_tx24.rs:4369`), which matches the native "k ≥ 11 → 20".
3. **Era index in-circuit** (`block_tx24.rs:4361-4395`). `ERA2[0..28)` are boolean and sum to 1. For non-terminal slots, `height = k·210000 + rem` with `rem + remd = 209999` and both 18 bits, so `rem ∈ [0, 209999]`. The terminal slot requires `height - 27·210000 >= 0`, using limb-wise 16-bit borrows with `tb2 = 0`. Since `26·210000 + 209999 < 27·210000`, exactly one slot fits each height, and it equals the native k (or the terminal slot for k ≥ 27, where the rate is 20 either way). `height` here is `PI_HEIGHT` recomposed in the field. The only gap is h_int ≥ p, which is the existing Info issue `block-air-sec-fee-era-reduces-height-mod-p-relies-on-fold-canonical-limbs.md`. I did not refile it; heights near 2^31 are also outside any reachable chain.
4. **Base and floor** (`block_tx24.rs:3565-3572, 3694-3697, 4398-4410`).
   - `IAMT` (lo, hi) accumulates the 16-bit-checked `INO` limbs (`ARLO`/`ARHI` on `sc0` rows) of delete segments within one transaction. It resets at `STXSW` and uses the same `glatch` gate as `NIN`, and `NIN ≤ 32` at the transaction end. So each IAMT limb is at most 32·65535 < 2^21, and `IAMT_lo + 2^16·IAMT_hi` is exactly the integer input sum. Padding deletes carry zero amounts (sibling "segment and padding neutrality", already ticked).
   - The identity is `bps·IAMT_lo − 10^4·SEC_LO − rr − cc·2^16 = 0` and `bps·IAMT_hi + cc − 10^4·SEC_HI = 0`. Here `SEC` limbs are 16-bit (`SECBITS`), `rr ∈ [0, 9999]` (14-bit pair summing to 9999), and `cc ∈ [−2^14, 2^14)`.
   - Worst-case magnitudes: the first expression lies in [−1.73e9, 1.12e9] and the second in [−6.56e8, 4.2e7]. Both stay strictly inside (−p, p) with p ≈ 2.13e9, so the field equations are integer equations.
   - Combining them gives `bps·sum_in = 10^4·SEC + rr` with `0 ≤ rr ≤ 9999`, so `SEC = floor(bps·sum_in / 10^4)` and it is unique. The largest possible `SEC` (20·32·A_MAX/10^4 ≈ 2.7e8) fits two 16-bit limbs.
5. **Completeness.** The witness builder (`block_tx24.rs:2134-2154`) sets `sec = state_machine::sec_fee(block_height, il + ih·65536)` and `c = sec_hi·10^4 − bps·ih`, which lies in [−10001, 640] and fits the 15-bit offset encoding. `forge_lock_word_delta` and `escape_v1_register` are constants unless `feature = "test-fixtures"` is enabled (`block_tx24.rs:1333-1335, 1576-1578`). Production `BlockAir` has `economics: true` (`prove.rs:1134`, `fold_core.rs:831`).
6. **Failure-mode cross-check.**
   - Era off by one / table length / in-circuit cap (FM 135): rule-equivalent.
   - Different base (FM 136): both use the gross sum of all of the transaction's inputs; the lock amount is excluded on both sides.
   - Field-width decomposition (FM 344): the 18-bit `rem` pair is below field width; height-mod-p is already filed.

### B: Fee-ceiling agreement

Claim: a transaction is accepted on each side only if `realized_fee + sec_fee <= fee_max`, where `fee_max` is the value the signature authorises, the comparison is over the integers, and neither sum can wrap.

1. **Native** (`ledger.hpp:382-396`). The parser and `validate_inner` require `fee_max ≤ A_MAX`. `realized + sec > fee_max` is evaluated in `__int128`, then rejected with `FeeCeilingExceeded`. This applies to v1, v2 and v3 alike, since all three call `validate_inner`. Native also verifies the wire signature over a digest containing the wire `fee_max` (`VerifyBlockBodySignatures` in `Connect`).
2. **In-circuit** (`block_tx24.rs:4281-4326`).
   - `FMAX` is latched from `W0F[2..4)` on `SDIGRST` rows and held until the next `SDIGRST`. `SDIGRST = sc1·STXSW` (`4063`), so each transaction latches exactly once, at its start. `W0F[2..4)` is the fee-ceiling pair inside the signed struct word `w0` (`4110-4120`).
   - At `STXEW`: `FMAX`, `FEE` and `FSUM` limbs are reconstructed from 32 boolean bits each. `FSUM = FEE + SEC` uses carry `cf`, with `FSUM_HI` held to 16 bits, so `FEE + SEC < 2^32` is enforced. `FMAX − FSUM = FD` uses 16-bit `FD` limbs, boolean `fcb1`, and `fcb2 = 0`.
   - All terms are below 2^18, so there is no wrap, and the check is `FMAX ≥ FEE + SEC` over the integers. `FEE` is tied to `floor(b·vsize/VSIZE_REF)` and to conservation (sibling "realized-fee", already ticked). `SEC` uses the same columns as A. This check is not gated on `economics`.
3. **Overflow agreement.** If `realized + sec ≥ 2^32`, the node rejects because `fee_max ≤ A_MAX < 2^32`, and the circuit cannot represent `FSUM`. Both reject.
4. **Anchoring (§8).** The circuit's `FMAX` is anchored to the fee ceiling in the verified signature digest. Native's is anchored to the wire field, which is under a natively verified signature. The proof does not bind the wire `fee_max`: an author who signs two variants with different `fee_max` on two XMSS leaves could have the executed variant differ from the wire. This is the documented native-only wire-head division of labour (`#secpaper-opdigest-omits-feemax-expiry`, FM line 108). Native `Connect` always runs the wire check on the single connect path, so node verdicts cannot diverge. Not filed.
5. **Completeness.** The witness takes `(fee_max, expiry)` per transaction from the parsed wire (`ParsedBlock`), and the borrow witness at 2601-2710 fills `FD` honestly.

### C: Release height ramp agreement

Claim: a block at authenticated height h ≤ AGG_LAG = 6 containing any release is rejected by the node and has no valid proof. At h ≥ 7, neither side rejects on ramp grounds.

1. **Native.**
   - `PrescreenBody` (`block_prescreen.hpp:39-41`) returns `ReleaseHeight` when `!bb.releases.empty() && height <= AGG_LAG`. `Connect` maps that to `VALUE_FAIL` (`block_commit.cpp:104-117`).
   - `Connect` is the only connect entry. Its sole caller is `coin_state_commit_sink_graft.cpp:325`, with `height = index.nHeight`. `SubmitBlock` (`node_context.cpp:2866`) adds the same early check.
   - Batch witnesses cannot exist without releases: `ReadBridgeInSections` (`transaction.cpp:690-757`) requires `nrel ≥ 1`, `nwit ≥ 1`, each `b_cnt ≥ 1`, and `Σ b_cnt == nrel`. So the prover's "releases or witnesses non-empty" screen is equivalent to the native "releases non-empty" check, not stricter.
   - The silent ramp skips in `exec_root.hpp:83`, `AppendBodyOps` and `apply_releases` are never reached with ramp releases, because the prescreen rejects first.
2. **In-circuit.** `block_tx24.rs:4041-4052`: on every `srel` row, `h − 7 = d` with d in 29 boolean bits.
   - For field h ∈ [0, 6], `h − 7 ≡ p − (7 − h) > 2^29`, so the row is unsatisfiable: `>` versus `≥` matches the native `<=` reject.
   - For 7 ≤ h ≤ 2^29 + 6 it is satisfiable, and the witness at 2455 sets `d = h − 7`.
   - Release ops cannot leave the block AIR while staying in the bridge AIR, because `bridgeOpDigest` is welded between them (sibling, already ticked).
3. **Prover screens.** `prove.rs:279`, `prove.rs:820` (`self.height + 1 <= AGG_LAG`) and `fold_core.rs:373` all use `h <= AGG_LAG`. `AGG_LAG` is the same constant everywhere (`state_machine.rs:39`, `ledger.hpp:33`, `consensus_constants.h:102`), and `ledger_abi.cpp:17` static-asserts the two C++ copies.
4. **Failure-mode cross-check.**
   - FM 210 (rejected vs ignored): the silent no-ops are unreachable behind the prescreen.
   - FM 211 (off by one / unauthenticated height): both sides use the authenticated height, and the boundaries match.
   - FM 212 (bit decomposition rejecting valid high heights): 29 bits covers h ≤ 2^29 + 6, which matches the sibling height-range item (already ticked).
   - The h_int ≥ p limb alias is already noted in the existing era issue.

### D: Release proof and public-input binding agreement (own claim only)

Claim: for each release batch, the native verdict (`BridgeState::ApplyBlock` → `FoldReleaseVerifier` → `specie_accept_batch_release_stateless` → `accept_batch_release_inner` → `verify_batch_burn_wrap`) and the aggregate verdict (`bridge_block_uniform_circuit` over the `bridge_block24` stage-1 proof) check the same set of equalities, against values derived the same way.

| Equality | Native | Aggregate | Same derivation? |
|---|---|---|---|
| Batch proof verifies | `verify_supplied_wrap`: `VerifierCircuitData{decoded vo, canonical_batch_burn_common()}.verify` (`vk.rs:64-89`) | `b.verify_proof(bp, bvd, batch_common)` with `batch_common = dummy_batch_burn_wrap().0.common` (`pipeline.rs:874-877`) | Same circuit family, but **different source objects** in production FRI mode: native loads `docs/spec/verifier-profile/release-common.bin` (`pipeline.rs:1130-1144`), recursion uses common data built from code. Equality depends on the pinned file matching the code. This is the known pending rebake (recorded once, below), and otherwise belongs to the unlabeled child "native and recursive proof-shape agreement". `CheckReleaseProfilePin` checks code-derived data against the JSON pin at startup, not against the `.bin` contents. |
| VK commitment | `verifier_only_commit_field(decoded vo) == reg_vk_commit`, and `param[VK_COMMIT] == reg_vk_commit` (`screen.rs:123-128`) | `c_vk_commit_field(bvd)` equals stage-1 `BATCH_OFF_VK_COMMIT`, which equals `W_PARAM[VK_COMMIT]` on release rows (`bridge_block24.rs:1468-1470`) | Same preimage (`DOM_VK_COMMIT`, cap length, cap leaves ‖ `circuit_digest`, chunked by 12) and the same H2 (`gadgets.rs:121-142` vs `vk.rs:31-48`) |
| `D_release` pin | `pis[49..57] == batch_release_preproc_commitment()` (`vk.rs:205-209`) | `bp.pis[49+k]` connected to the constant `d_rel[k]` on every slot (`pipeline.rs:879-882`) | Same function |
| Parameter opening | `param[VK]`/`param[BURN]` equal the registered words; `cfg[0] = V1`, `cfg[2..] = 0`; `chain_id_12(params) == chain_id` (`screen.rs:123-136`) | On `cmp_en` rows: CFG pins (`1473-1479`); `CHAIN_ID` equals the H2 chain over `W_PARAM` (pins 0..4, `bind_hp_out(4, cmp_en, CHAIN_ID)`) | Same `chain_id_12` fold. Native compares against stored `m_reg_words`; the circuit relies on hash-binding to the registered `chain_id`. These are equivalent under collision resistance. Neither side checks `cfg[1]` (staleness) or `param[ANCHOR_GENESIS]` at release. |
| `chain_id` | All releases in the slice share `cid`; registered; PI chain == cid | Per-row `CHAIN_ID` equals the selected slot's PI chain, and the registry opening (`H_REG_OLD`) runs on `s_active` rows | Yes |
| Contract | PI burn == `reg_burn_contract` | PI burn == `W_PARAM[BURN]` (`1465-1467`) | Yes (via the chain_id hash) |
| Anchor | PI anchor == `AnchorFor(cid)` = running registry leaf `anchor_state` (`bridge_state.cpp:561-566`) | `ANCHOR` column equals the selected PI anchor and is hashed into the registry-leaf preimage (pin 5) | Yes; both read the running registry after this block's registrations and locks |
| `b_cnt` / count | `1 ≤ b_cnt ≤ MAX_BRIDGE_PROOFS`, `Σ = n_rel`, 1..4 witnesses, `PI count == items.len()` | `count_pi` = number of rows with `BSEL[m]`; active implies count ≥ 1; inactive implies count = 0 and no selection; gated `bp.count == count_pi` | Yes: both describe the same partition. The wire `b_cnt` is native-only, the same division of labour as `fee_max`. |
| `batch_digest` | `batch_statement_digest(items, network.domain_limbs(height))`: seed `[DOM_BURN_BATCH, cnt, net lo/hi, fork lo/hi]`, then `H(acc, amount_word(gross))`, `H(·, dest)`, `H(·, nf)` (`bridge_verify.rs:36-75`) | `BACC` seed `[DOM_BURN_BATCH, cnt_pi, PI_NETWORK lo/hi, FD_D lo/hi]`, then pins 35/36/37 (`AMT`, `DEST`, `AUX` = nf); `FD_D` comes from the fork table at `PI_HEIGHT` (`2086-2133`); network and height are bound to the block by `c_bind_bridge_domain` when `bridgeOpDigest ≠ 0` | Yes |

- **Completeness cross-check.** The prover pre-screen (`prove.rs:1050-1105`) checks the same equalities, computing the anchor from `reg_sim` (the running registry), so it is no stricter than native.
- **Remaining non-equivalences, all outside D's own claim:**
  1. Common data: the `.bin` file versus code-built data. This is the known rebake, and in general the proof-shape child.
  2. The structural VK checks (length bound, cap height, canonical decode) that native runs before verifying. This is the registrant-chosen VK child.
  3. The native "verifier absent and `!require_verify` → accept without verifying" path. This is the sibling "release verification outcome classification".

  None of them is an equality that one side checks and the other omits.

**Known (recorded once, not pursued):** the production native release screen deserialises its common data from the checked-in `docs/spec/verifier-profile/release-common.bin`, while the aggregate's recursive verifier and the prover's `burn_common` are built from source. Until the pending rebake (recursion-profile raise 23/59/62) lands, the two can differ, and a release the node accepts may not be provable, or the reverse.

## Issues filed

None. Every gap I found either maps to an existing issue (height-mod-p era alias) or falls under the operator-declared known rebake.

## Unanchored findings

None.

## Out-of-scope observations

- `wallet` keeps its own copy of the sec-fee table (`sec_fee_bps` in the wallet core, code-locations 1782) that is not static-asserted against the vendored table. Wallet code is out of scope.
- The batch release screen (`accept_batch_release_inner`) no longer checks `param[ANCHOR_GENESIS] == reg_anchor`, which the legacy single-release gate (`accept_release_stateless`) did. The anchor is still bound through the `chain_id` hash and the PI anchor check, so this is not a disagreement.

## Items to add to enumeration lists

- **To `failure-modes.md`**: "The native release screen and the recursive release verifier take the release common data from different sources (a checked-in binary versus a code-built circuit), so a stale binary splits verdicts even when both pin the same `D_release`." (A sibling of the shape and rebake items; the startup pin checks only code-derived data.)
- **To `failure-modes.md`**: "A quotient/remainder fee identity over unnormalised limb accumulators, where the accumulator bound (count × 2^16) is not explicitly range-checked and safety rests on a separate count cap (NIN ≤ 32) keeping the limb equation inside (−p, p)."
- **To `code-locations.md`**: `prover/fold/specie-fold/src/pipeline.rs:bridge_block_uniform_circuit()` (lines 838-924), the in-circuit batch-proof verification and PI equalities; `prover/fold/specie-fold/src/pipeline.rs:canonical_batch_burn_common()` (1130-1150), the production native release common data loaded from `release-common.bin`; `prover/fold/specie-fold/src/gadgets.rs:c_bind_bridge_domain()` (209-234); `prover/validity/src/air/bridge_block24.rs` lines 1350-1480 (batch slot, count, `BACC` digest and selected-PI equalities) and 2086-2133 (fork-domain/network binding).
- **To `spec-statements.md`**: the `batch_statement_digest` seed and order definition (the spec text defining the batch release statement and its domain limbs), if it is not already extracted.

## Missing from targets

None beyond what `missing.md` already records (no toolchain to run `release_native_fold_parity` or a fault-injection harness).

## Ambiguities / uncertainties

- Confirming each argument needs a toolchain, which this container lacks:
  - A: a mock-prover run of `block_tx24` with `SEC` set to `floor + 1` and `rr` adjusted, expected to be UNSAT.
  - B: a run with `FMAX = FEE + SEC − 1`, expected to be UNSAT.
  - C: a block AIR with a release segment at height 6, expected to be UNSAT, and the same at height 7, expected to be SAT.
  - D: the existing `release_native_fold_parity` test, plus a mutation that flips one limb of the PI anchor, chain, burn, digest or count, which should be rejected both natively and by `bridge_block_uniform_circuit`.
- B assumes the transaction-boundary structure (one `SDIGRST` per transaction, before its `STXEW`) that the sibling effect-summary and shape items already cover.
