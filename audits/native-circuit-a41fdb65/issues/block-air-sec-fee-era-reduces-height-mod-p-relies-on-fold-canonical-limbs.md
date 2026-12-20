# Block AIR picks the security-fee era from the height reduced mod p, and is correct only because the production fold binds the height limbs canonically

**Severity**: Info
**Impact**: No exploitable path in the production fold. The block AIR alone lets a prover choose between two security-fee rates (and two emission values) for the same block whenever the 16-bit height limbs encode an integer at or above p. The only production protection is a separate binding in the classed fold. The test-only direct fold lane binds the limbs by field recomposition and would admit that alias.
**Validation Status**: Plausible
**Location**: `prover/validity/src/air/block_tx24.rs:4355-4395` (security-fee era selection), `:3921-3933` (emission from the same `ERA2` one-hot), `:4329-4347` (`HB` limb range check, gated by `grst`); `prover/fold/specie-fold/src/canonicity.rs:1106-1120` (classed lane, `c_canonical_msg_word` + `c_bind_height_limbs`) vs `canonicity.rs:579-586` (direct lane, field-only recomposition); `prover/fold/specie-fold/src/gadgets.rs:387-437`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#transaction-validity-agreement` (items: transaction authorization, expiry, fee, exact conservation agreement)
**Violates security property:** `security-properties.md#transaction-validity-agreement/fee-agreement` (child: security-fee schedule agreement — "the era index and `r_bps` table ... are identical on both sides"). This is a fragility, not a live violation.
**In scope of audit?** Yes. It concerns whether the circuit's sec-fee era equals the node's `floor(h / HALVING_INTERVAL)` at the authenticated height.

## Description
Natively the security-fee rate is `sec_fee_bps(h)` with `k = h / HALVING_INTERVAL` in exact u64 arithmetic (`node/consensus/ledger.hpp:156-165`).

In the block AIR the era is a one-hot `ERA2[0..27]` plus a terminal flag. The non-terminal branch is constrained over the field:

```rust
// prover/validity/src/air/block_tx24.rs:4380-4384
let height = pis[PI_HEIGHT].clone() + pis[PI_HEIGHT + 1].clone() * p16h.clone();
let nonterm = one.clone() - term.clone();
builder.assert_zero(nonterm.clone() * (rem.clone() + remd - AB::Expr::from(F::new((HALVING_INTERVAL - 1) as u32))));
builder.assert_zero(nonterm * (height - era_h - rem));
```

The terminal branch (`term = 1`, rate 20 bps, emission 0) is checked limb-wise against `27 * HALVING_INTERVAL` with exact 16-bit borrows (`4385-4394`).

The AIR constrains `PI_HEIGHT` and `PI_HEIGHT+1` only as 16-bit values (`HB` bits at `grst` rows, 4337-4340). They can therefore encode any integer `h_int < 2^32`, and the KoalaBear modulus is `p = 2^31 - 2^24 + 1 < 2^32`. For `h_int` in `[p, 2^32)` the field value `height` equals `h_int - p`. Two witnesses then both satisfy the AIR:
- terminal: `h_int >= 27*HALVING_INTERVAL` limb-wise, giving bps 20 and emission 0;
- non-terminal era `k = floor((h_int - p)/HALVING_INTERVAL)` when `h_int - p < 27*HALVING_INTERVAL`, giving `SEC_FEE_BPS[k]`, for example 4 bps, and emission `EMISSION_INITIAL >> k`.

The expiry comparison (`W0F[4..6] - HB - EDB`) is limb-wise, so it uses `h_int`. The fork-domain table (`FD_HB`, 29 bits) and the release ramp use the field value. One block proof can therefore be evaluated at two different heights.

Production is safe because of a check outside the AIR. The classed fold (the production VK path, `vk.rs:323` "the production VK path") splits `new_height` into a canonical 31-bit word below p (`c_canonical_msg_word`, `gadgets.rs:387`) and connects `PI_HEIGHT` / `PI_HEIGHT+1` to bits `[0,16)` / `[16,32)` (`c_bind_height_limbs`, `gadgets.rs:426-437`). With the history gate (`c_hist_height_bits`, h < 2^24, default `history` feature), `h_int = h < 2^24 < p`. So the alias cannot arise.

The direct lane (`build_cyclic_ivc_canonicity_direct`, `canonicity.rs:579-586`), and also `build_cyclic_ivc_transition_n12` / `_bridge_n12` when `bind_expiry_height` is set (`canonicity.rs:222-228, 284-290`), bind the height only by field recomposition (`h_hi*2^16 + h_lo == new_height`). The code also keeps a named copy of that pattern, documented as "Test-only field-reconstruction binding; never used in production" (`c_bind_height_limbs_field_only_for_test`). Those lanes are reached only from `testkit.rs` and `tests/`. They do not reject `h_int = new_height + p`.

## Attack Scenario and Steps
There is no production attack. It would take the following steps:
1. A fold lane that binds `PI_HEIGHT` by field recomposition only (today the test-only direct lane, or a future lane copied from it).
2. A block at authenticated height `h` (e.g. 1000) whose prover sets `PI_HEIGHT = (h+p) & 0xFFFF`, `PI_HEIGHT+1 = (h+p) >> 16` (both 16-bit; `0x03E9` and `0x7F00` for h = 1000).
3. The prover selects the terminal era: every transaction's `sec_fee` is computed at 20 bps instead of 4 bps, and emission is 0 instead of 50 coins. The coinbase sum and conservation equalities change accordingly, and the header roots commit that trace.
4. The node, computing at `h` = 1000, rejects the block (`CoinbaseWrongEmission` / `BadConservation` / root mismatch) while the aggregate verifies. This is soundness relative to the node.

**Attack Requirements and Assumptions:**
- A fold lane without canonical height-limb binding must be the deployed VK. Today it is not.
- Any prover can do this. No key material is needed.

## Impact on Users
None in the production configuration. The finding records that the block AIR's height-dependent schedules (security-fee rate, emission, and with them coinbase accounting) assume `PI_HEIGHT` limbs are the canonical decomposition of an integer below p. That invariant is established only by `c_bind_height_limbs` in the classed fold, and nothing inside the AIR documents or enforces it. A refactor that reuses the direct-lane binding, or an AIR reused outside the fold, would silently break native/circuit agreement on fees and emission.

## Technical Details / Code Analysis
- `block_tx24.rs:4337-4340`: `recon16(HB) - h_lo`, `recon16(HB+16) - h_hi` under `grst`. This only makes each limb 16-bit.
- `block_tx24.rs:4365-4395`: the era one-hot, `rem` 18-bit with `rem + remd = HALVING_INTERVAL - 1`, `nonterm*(height - era_h - rem) = 0` over the field, and the terminal limb-wise `h - T27 >= 0`.
- `block_tx24.rs:3926-3933`: emission `EMISSION_INITIAL >> k` from the same `ERA2` cells. The terminal contributes 0.
- `canonicity.rs:1106-1120` (production): `hcanon_bits = c_canonical_msg_word(new_height)` (31 bits, `c_assert_lt_p_band`), and `c_bind_height_limbs` connects each limb to its bit slice.
- `canonicity.rs:579-586` (direct lane): `recon = h_hi*2^16 + h_lo; connect(recon, new_height)`. This binds the field value only.
- `vk.rs:288-309`: `derive_fold_fixed_point` (direct) has callers only in `testkit.rs:3886` and `tests/`. `derive_fold_fixed_point_classed` is the production VK path.

## Reproduction
None (no toolchain in this container). To confirm, use the `test-fixtures` mock prover. Build a one-transaction block at h = 1000 and set `PI_HEIGHT` limbs to `(1000+p) & 0xFFFF`, `(1000+p) >> 16`. Fill the trace with the terminal era (`ERA2+27 = 1`, `ERATS` = limb difference to `27*HALVING_INTERVAL`), sec fee at 20 bps and emission 0. Check that `BlockWotsAir` constraints are satisfied, then check that the classed fold rejects it at `c_bind_height_limbs` while the direct lane accepts it.

## Recommendations
Make the block AIR self-contained on height: either (a) constrain `PI_HEIGHT+1 < 2^15` (or below `2^(24-16)` to match `HIST_MAX_HEIGHT`) inside the AIR, so `h_int < p` and the field and integer heights coincide; or (b) state the canonical-limb precondition next to `PI_HEIGHT` in the AIR and in the verifier profile, and delete or `cfg(test)`-gate the field-only binding in the non-classed lanes.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
