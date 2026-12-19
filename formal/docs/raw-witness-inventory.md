# Raw-witness influence inventory (`block_tx24`)

A block producer chooses which transactions go in a block, so most of the block trace is free by
design. What must hold is narrower: any free witness cell that can change a consensus value the
fold consumes must also change a signed or state-root commitment. Otherwise a prover could alter
that value without anyone noticing.

The test `raw_witness_influence_inventory_block_tx24` in
`prover/validity/tests/pq_w24_constraint_extract.rs` checks this for every cell of `BlockAir` at
production depth (`depth = 30`, 3 segments, 96 real rows padded to 128).

## Public inputs

`pi_class` sorts the public inputs into four classes.

| Class | Public inputs | Role |
|---|---|---|
| Input | `r_old`, matured leaf, `mcb1`, `height`, parent triple (`PI_PARENT_BF`), `PI_FEE` (the fold's `baseFee`) | Pinned by the fold from carried state |
| Commitment | `r_new`, owner digest, message digest | State root, or digests welded to the WOTS/XMSS signature AIR |
| ConsensusValue | emission limbs, `AIN`, `AOUT`, `has2`, `has2mat`, `payload_len`, `block_load` | Consumed by the fold as consensus facts |
| Unconsumed | `spent_cin`, fee digest, op digest, bridge-op digest, `ccb`, `ccb1` | Not used for authorization by a proof-only verifier |

The op digest is welded to `header.executionRoot`, which full nodes check against the block body.

A cell is flagged when it is free, reaches at least one ConsensusValue input, and reaches no
Commitment input.

## How the test decides a cell is free

It extracts the symbolic constraints of `BlockAir` and works through every row.

1. Cells fixed by the preprocessed trace or by Input public inputs are grounded and never free
   (`grounding_from`).
2. On real rows the op-class selectors (`ISACT`, `DEL`, `INS`, `MAT`, `SLOCKW`, `SREGW`, `SRELW`,
   `SCB2`) take their honest values. They define which block is being proved, and varying them
   would describe a different block. On padding rows they stay free.
3. Boolean columns, the inductive carries (`ANYDEL`, `PREVDEL`, `PREVOUT`) and columns derived
   from them (`DCM0`, `OUT`, `SDIGFOLD` and others) form the regime.
4. A gate defines a cell when the cell's coefficient depends only on the regime, grounded cells
   and the preprocessed table. A product `x * P(raw...)` never counts. Regime covers are checked
   exhaustively up to 5 bits; beyond that only a gate with a constant coefficient, or a pair `P`
   and `1 - P`, is trusted. Gates that read non-Input public inputs never define a cell.
5. A row-major worklist marks a cell determined once it has a trusted definition, and free if it
   has none. Cells defined in only some regimes are free in the others. A bit decomposition
   (`x - sum 2^k * b_k`) defines each bit from the value, and each Poseidon2 permutation counts as
   one gate from its inputs.
6. An input is live when its partial derivative is nonzero over 12 sampled regimes. A boolean
   selector that only gates an equality already satisfied (`sel * (X - Y)` with `X = Y`) is not.
7. Public-input classes flow backward from live cells through the gates that read them, both ways
   across check gates (`LKD == LK2D`, `MACC == TXMSG`) and chosen affine relations (holds, resets,
   surplus identities), and never backward through a Poseidon2 output.

## Allowed flags and negative controls

On the honest padded trace, every flagged cell must fall in one of these ranges (`allow_range`).
Each is fixed by something the affine analysis cannot see.

| Columns | Why the value is not free |
|---|---|
| Fee derivation (`FEE_DERIV_COL_LO..FEE_DERIV_COL_HI`, tx-end rows) | Remainder, borrow and carry bits of `FEE = floor(baseFee * vsize / VSIZE_REF)` are unique given `PI_FEE` and `vsize` (`Extracted.FeeDeriv.fee_derived_protocol`) |
| Amount range bits (`ARLO_COL..ARLO_COL + 32`, commit rows) | The 16+16-bit split is unique given the amount limbs, which emission, conservation and leaf commitments bind |
| Coinbase carry (`CBK2_COL..CBK2_COL + 12`, finalization row) | The two-limb reward equation fixes it, and the 12-bit bound stops wraparound (`prover/validity/tests/sec_fee_soundness.rs`) |
| Block load (`BL_WIT_LO..BL_WIT_LO + 4`, last row) | `BL_R` is the remainder of `seg_total + 7` by 8, and `BL_GE` is forced by the 13-bit differences `BLOAD - NINACC` and `BLOAD - ceil(SEGACC / 8)` |
| `STXLOCKW`, `STXEW` on a non-output `smlast` row | `LKD` welds to `LK2D` on the last row, and the selector pins bind a lock segment to a v2 signature (`prover/validity/tests/pq_w24_bridge_selector_pins.rs`) |
| `SLKTX`, `SRGTX` on the leading coinbase segment | Read only by the `vsize` weld under `STXE = stxlock * (1 - out)`, reachable only through `STXLOCKW` |

A flag outside these ranges fails the test. Three negative controls run with it:

- `PaddingPin` drops the padding-row `ISACT` pin and expects the op-class selectors to be flagged.
- `LastRowBackstop` drops the last-row `STXEW` pin and expects the every-row pin
  `STXEW * ((1 - OUT) - DEL)` to still force `STXEW = 0` on the last row.
- `LastRowPair` drops both pins and expects `STXEW` to be flagged on the last row.

## Limits

- Fixing the op-class selectors on real rows means a missing link between two copies of a
  transaction-version selector does not show up here. Those links are covered by the negative
  tests in `prover/validity/tests/pq_w24_bridge_lock_l2.rs` and `ci/mutants_block_tx24.py`.
- Cells fixed by inequalities or hash chains rely on the allowed ranges above and their tests.
- Liveness and large regime covers are sampled. A clean run is strong evidence, not a proof.

## Terminal `STXEW` and `HASNEXT` have no booleanity gate

On the last row, `STXEW_COL` and `HASNEXT_COL` in `prover/validity/src/air/block_tx24.rs` are not
constrained to be 0 or 1. This is deliberate.

The Lean proofs need them boolean only when the last row is a real transaction row
(`Specie.Machines.DerivedRanges.Terminal`, used by `stxe_bool`). That can only happen in an
exact-fill trace with no padding. `terminal_of_padded` discharges `Terminal` from the padding
premise `ModPremises.hpad : segs * h < t.T`, which also carries the lock term and the v2 message
binding. Production always pads: `prover/fold/specie-fold/src/prove.rs` sizes every baked capacity
class so that `segs * h < t.T`.

In an exact-fill trace the premise is unavailable, so two last-row gates in `block_tx24.rs`,
`STXEW * SLKTX = 0` and `STXEW * SRGTX = 0`, reject any trace whose last row ends a lock or register
transaction.

A forged terminal `STXEW` can only reach the fee digest, which is Unconsumed.
`prover/validity/tests/coinbase_maturation.rs` checks that forged values are rejected in exact-fill
traces (`exact_fill_forged_terminal_stxe_unprovable`,
`exact_fill_forged_terminal_stxe_nonboolean_unprovable`) and in padded production traces
(`padded_production_forged_terminal_stxe_one_repaired`,
`padded_production_forged_terminal_stxe_nonboolean_repaired`).

Adding a booleanity gate would change the circuit and force a new verification key for no gain.
Before adding one, check that every baked class still pads and that the fee digest is still
Unconsumed.
