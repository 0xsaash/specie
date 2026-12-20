# The second-coinbase presence bit `has2` is boolean only because every class has a segment 1, and the fold uses it as a mask without checking it

**Severity**: Info
**Impact**: No exploitable path in the production class set. If a block-AIR class with a single segment were ever pinned, a prover could set `has2 = 1` with a free `ccb1`. That would plant an arbitrary second coinbase commitment in the ring leaf. The ring would then mature that commitment into the state tree as a coin the node never created, while the node rejects the block because its ring root differs.
**Validation Status**: Plausible
**Location**: `prover/validity/src/air/block_tx24.rs:3340-3346` (`scb2` and `has2` constraints), `:3753-3760` (coinbase commitment PIs), `:3441-3442` (sibling `has2mat`, which is explicitly boolean), `:3660` (`has2` in the payload occupancy); `prover/fold/specie-fold/src/canonicity.rs:781-784, 877-887` (fold selection and the `has2 * ccb1` mask)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#coinbase-and-emission-agreement` (children: emission, total equation, count/salt, public-input/presence-bit)
**Violates security property:** `security-properties.md#coinbase-and-emission-agreement/coinbase-public-input-and-presence-bit-agreement`. This is a fragility, not a live violation.
**In scope of audit?** Yes. It concerns whether the coinbase presence bits exposed by the block AIR describe exactly the node's coinbase list ("Presence bits are boolean", `def:blockproof`).

## Description
The spec requires: "Commitment and presence inputs MUST describe the actual coinbase and maturation lists. Absent commitments are zero; present commitments are nonzero. Presence bits are boolean, and a second commitment is present only if the first is present." (`def:blockproof`, spec-statements `#blockproof-presence-bits`).

The block AIR gives the matured presence bit `has2mat` an explicit booleanity constraint (`block_tx24.rs:3442`). It gives the coinbase presence bit `has2` (PI 144) none. `has2` is boolean only through this link to the witness flag `scb2`:

```rust
// prover/validity/src/air/block_tx24.rs:3340-3346
let scb2 = l(SCB2);
builder.assert_zero(scb2.clone() * (scb2.clone() - one.clone()));
builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[SCB2].into() - scb2.clone()));
builder.assert_zero(scb2.clone() * (one.clone() - sins.clone()));
builder.assert_zero(scb2.clone() * (one.clone() - is_seg1.clone()));
builder.assert_zero(is_seg1.clone() * sc0.clone() * (has2_pi.clone() - scb2.clone()));
```

`is_seg1` is a preprocessed column that is set only on segment 1's rows (`preprocessed_trace`, `block_tx24.rs:3253`). The only constraint linking `has2` to the trace therefore fires on segment 1's `sc0` row. The other constraints involving the second commitment are:

```rust
// prover/validity/src/air/block_tx24.rs:3755-3760
builder.assert_zero(scb2c1.clone() * (l(oo(i)) - ccb1_pi(i)));
builder.assert_zero((one.clone() - has2_pi.clone()) * ccb1_pi(i));
```

The classed fold reads `has2` and `ccb1` from the selected block proof and uses `has2` directly as a field multiplier. It never checks that `has2` is boolean (`canonicity.rs:781-784, 877-880`):

```rust
let ccb1_masked: Vec<Target> = (0..RW).map(|i| builder.mul(has2, ccb1[i])).collect();
let two_in: [Target; 24] = core::array::from_fn(|i| if i < RW { ccb[i] } else { ccb1_masked[i - RW] });
let leaf_new_fold = c_perm24(&mut builder, &c24, two_in);
```

In a trace with no segment 1, nothing ties `has2` to the trace:
- `scb2` is forced to 0 everywhere (`scb2·(1-is_seg1)=0`), so `scb2c1 = 0` and `ccb1` is never tied to a computed commitment.
- With `has2 = 1`, `(1-has2)·ccb1 = 0` holds for any `ccb1`.
- The fold computes `leaf_new = h2(ccb, ccb1)` with a prover-chosen `ccb1`, and welds the resulting ring root to the header `ringRoot`.

Today this cannot happen. Every production class (`SIG_CLASSES = [128, 256, 512]`) is pinned by its preprocessed commitment (`canonicity.rs:837-846`). Each class has `8·NTX − 1 ≥ 1023` segments (`pipeline.rs:1505-1506`), so segment 1's `sc0` row always exists and forces `has2 = scb2 ∈ {0,1}`.

## Attack Scenario and Steps
There is no attack on the current class set. It would take the following steps:
1. A block-AIR class (VK) with a single segment, a coinbase-only shape, is added to `SIG_CLASSES` and pinned in the classed fold.
2. The prover proves a block with one coinbase output `c0`. It sets PI `has2 = 1` and PI `ccb1 = C*`, where `C* = commitment(A_MAX, attacker_owner, any_salt)`.
3. Every block-AIR constraint holds: `ccb1` is only constrained by `(1-has2)·ccb1 = 0` and by `scb2c1`, which is identically 0.
4. The fold writes ring leaf `h2(c0, C*)` at slot `h mod 2^d`, and the header `ringRoot` commits to it.
5. N = 2^d blocks later, the ring pops `[c0, C*]`. The block AIR at that height must insert both matured commitments into S (`leaf_old = h2(matured_leaf, has2mat·mcb1)`). The aggregate state therefore gains a coin of up to A_MAX units that was never paid by the coinbase equation.
6. The node computes its ring root from the body's single coinbase output, so it rejects the block at step 4 (`ringRoot` mismatch). Proof-relying consumers (light clients, bridges) accept it.

**Attack Requirements and Assumptions:**
- A class whose block AIR has fewer than two segments must be pinned. None exists today, and the class sizes are fixed constants.
- Any prover could do it. No keys are needed.

## Impact on Users
None in the production configuration. The finding records that booleanity of a fold-consumed presence bit rests on an unstated structural invariant (every class has a segment 1). The matured sibling `has2mat` has an explicit `x·(x−1)=0` constraint, and nothing documents the asymmetry. If a small class is introduced, or the class schedule is refactored so that segment 1 is no longer marked, the coinbase public inputs would stop describing the actual coinbase list.

## Technical Details / Code Analysis
- `block_tx24.rs:3253`: `if si == 1 { for r in 0..h { v[(base + r) * PRE + IS_SEG1] = F::one(); } }`. `IS_SEG1` exists only when `self.segs >= 2`.
- `block_tx24.rs:3345`: `is_seg1·sc0·(has2 − scb2) = 0`. This is the only constraint on `has2` apart from its uses.
- `block_tx24.rs:3441-3442`: `has2mat` gets `when_last_row: has2mat − mat2acc − fire2 = 0` and `has2mat·(has2mat − 1) = 0`. It is explicitly boolean.
- `block_tx24.rs:3660`: `has2` also enters the payload-occupancy term `(1 + has2)·COINBASE_OUTPUT_VBYTES`. A non-boolean `has2` would also shift `B(h)`, and with it the next base fee.
- `canonicity.rs:781-784`: `has2 = Σ sel_i · pis_i[PI_HAS2]`, with no `assert_bool`.
- `canonicity.rs:877-887`: the mask and the ring-leaf weld.
- `pipeline.rs:1488, 1505-1506`: the class sizes and the per-class op schedule (`1 + 2·(4·NTX − 1)` segments).

## Reproduction
None (no toolchain in this container). To confirm, use the `test-fixtures` build:
1. Build `BlockAir { segs: 1, ops: vec![Op::CoinbaseInsert], economics: true, derive_emission: true, height: h }` with a coinbase-only trace.
2. Set PI `PI_HAS2 = 1` and `PI_CCB1` to any nonzero Word.
3. Run `trace_check::check_trace` and expect it to pass. The same trace with `segs >= 2` and `has2 = 1` but no second coinbase segment must fail at `block_tx24.rs:3345`.

## Recommendations
Add `builder.assert_zero(has2_pi.clone() * (has2_pi.clone() - one.clone()))` to the block AIR, mirroring `has2mat`. Also add `builder.assert_zero(has2_pi.clone() * (one.clone() - <segment-1 scb2>))`, or equivalently require `segs >= 2` with an `assert!` in `BlockAir` construction. Optionally add `builder.assert_bool(has2)` in the classed fold before it is used as a mask.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
