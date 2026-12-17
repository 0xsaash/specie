# Raw-witness influence inventory (`block_tx24`)

The test `raw_witness_influence_inventory_block_tx24` in `prover/validity/tests/pq_w24_constraint_extract.rs` inspects every trace cell of `BlockAir` at production depth (`depth = 30`, 3 segments, 96 real rows padded to 128) to check whether any unconstrained witness dimension can steer a consensus-bearing public input without also steering a consumed commitment.

## Public-input classification

On real block rows, transaction content is free by design because a block producer chooses which transactions to include. The invariant to check is not that every trace cell is uniquely determined, but that **every free witness dimension influencing a consensus value consumed by the fold also influences a signature-bound or state-root commitment**.

`pi_class` in `prover/validity/tests/pq_w24_constraint_extract.rs` partitions the public inputs into four classes:

| Class | Public inputs | Meaning |
|---|---|---|
| **Input** | `r_old`, matured leaf, `mcb1`, `height`, parent triple (`PI_PARENT_BF`), `PI_FEE` (fold-derived `baseFee`) | Authenticated inputs pinned by the fold from carried state |
| **Commitment** | `r_new`, owner digest, message digest | State root or signature-bound digests welded to the WOTS/XMSS signature AIR |
| **ConsensusValue** | emission limbs, `AIN`, `AOUT`, `has2`, `has2mat`, `payload_len`, `block_load` | Values the fold consumes as consensus facts |
| **Unconsumed** | `spent_cin`, fee digest, op digest, bridge-op digest, `ccb`, `ccb1` | Exposed PIs not relied on as authorization by a proof-only verifier (`op digest` is welded to `header.executionRoot`, which full nodes cross-check against the block body) |

**Flag condition:** a free cell that influences at least one `ConsensusValue` PI and no `Commitment` PI.

## Method

The test extracts the symbolic constraints of `BlockAir` and runs an automated dependency analysis across all rows:

1. **Grounding:** propagate determined cells from the preprocessed trace and `Input` PIs (`grounding_from`). Grounded cells are fixed by authenticated inputs and are never free.
2. **Structure premise:** fix the op-class selectors (`ISACT`, `DEL`, `INS`, `MAT`, `SLOCKW`, `SREGW`, `SRELW`, `SCB2`) to their honest values on real rows. The operation layout defines which block is being proved; sampling these selectors independently on real rows manufactures transitions belonging to different blocks. On padding-tail rows the selectors remain free.
3. **Regime variables:** collect pinned boolean columns, inductively boolean carries (`ANYDEL`, `PREVDEL`, `PREVOUT`), and derived columns (`DCM0`, `OUT`, `SDIGFOLD`, etc.) computed from the regime rather than enumerated.
4. **Definers:** a gate defines a cell when its coefficient on that cell depends only on regime bits, grounded cells, and the preprocessed table (a product `x * P(raw...)` is never treated as a definition). A definer with a constant nonzero coefficient across all regimes is total. Regime covers are checked exhaustively up to 5 bits; under sampled regimes only a total definer or a complementary pair (`P` and `1 - P`) is trusted. Gates reading non-`Input` PIs act as sinks, never definers.
5. **Elimination:** a row-major worklist marks a cell determined once a trusted cover is available (preferring total definers over bit decompositions) and records its live inputs. A cell with no definer is marked free. When the worklist stalls, cells with a partial cover are marked conditionally free in the uncovered regimes. A decomposition gate (`x - sum 2^k * b_k`) defines every bit from the value; each Poseidon2 permutation block is treated as one macro-gate from its true inputs.
6. **Liveness:** an input is live when its partial derivative is nonzero under sampled regimes (12 samples). A boolean selector is live only where it enters as a value coefficient, not where it gates an already-satisfied equality (`sel * (X - Y)` with `X = Y`).
7. **Class propagation:** PI classes propagate backward from live cells of PI-reading gates, symmetrically across check gates (`LKD == LK2D`, `MACC == TXMSG`) and chosen non-boolean affine relations (holds, resets, surplus identities), never backward through a Poseidon2 output.

## Allowlisted classes and negative controls

Every flagged cell on the honest padded trace must fall into one of the justified non-affine classes listed in `allow_range` in `prover/validity/tests/pq_w24_constraint_extract.rs`:

| Columns | Class | Why it is not a free dimension |
|---|---|---|
| Fee-derivation witnesses (`FEE_DERIV_COL_LO..FEE_DERIV_COL_HI`, tx-end rows) | Decomposition | Remainder, borrow, and carry bits of `FEE = floor(baseFee * vsize / VSIZE_REF)` are fixed by Euclidean division uniqueness given `PI_FEE` and the derived `vsize` (`Extracted.FeeDeriv.fee_derived_protocol`) |
| Amount range bits (`ARLO_COL..ARLO_COL + 32`, commit rows) | Decomposition | 16+16-bit decomposition is unique given the amount limbs, which are bound by emission, conservation (`AIN`/`AOUT`), and leaf commitments |
| Shifted coinbase carry (`CBK2_COL..CBK2_COL + 12`, finalization row) | Decomposition | Two-limb coinbase reward equation fixes the carry from the high-limb identity while the low-limb identity pins the limbs; the 12-bit shifted bound (`|kc| <= 2048`) prevents modular wraparound (`prover/validity/tests/sec_fee_soundness.rs`) |
| Block-load witnesses (`BL_WIT_LO..BL_WIT_LO + 4`, last row) | Inequality | `BL_R` (3 bits) is the unique remainder of `(seg_total + 7) = 8 * Q + R`, and `BL_GE` is forced by non-negative 13-bit differences `BLOAD - NINACC >= 0` and `BLOAD - ceil(SEGACC / 8) >= 0` |
| `STXLOCKW` and `STXEW` on a non-output `smlast` row | Hash chain | `LKD` advances on every `stxlock` row and welds to `LK2D` (which folds only lock segments) on the last row; with no lock segment every `stxlock = 0`, and with a lock segment the selector pins bind it to a v2 signature (`prover/validity/tests/pq_w24_bridge_selector_pins.rs`) |
| `SLKTX` and `SRGTX` on the leading coinbase segment | Hash chain | Read only by the `vsize` weld under `STXE = stxlock * (1 - out)`, reachable only via the `STXLOCKW` chain above |

Any flagged column outside `allow_range` fails the test. Three negative controls run alongside the honest case:

- **`PaddingPin`:** drops the padding-tail `ISACT` pin and asserts that the op-class one-hot is flagged on a padding row.
- **`LastRowBackstop`:** drops only the last-row `STXEW` pin and confirms that the every-row tx-end class pin `STXEW * ((1 - OUT) - DEL)` still forces `STXEW = 0` on inactive rows, including the last row.
- **`LastRowPair`:** drops both the last-row `STXEW` pin and the every-row tx-end class pin, asserting that `STXEW` is then flagged on the last row.

## Limits of the analysis

- **Implications between determined copies:** because the structure premise fixes op-class selectors on real rows, a missing implication between two independently determined copies of a transaction-version selector (for example, between a change-output segment and its funding delete run) is not a free dimension under this model. Those selector-consistency links are guarded directly by the negative tests in `prover/validity/tests/pq_w24_bridge_lock_l2.rs` and `ci/mutants_block_tx24.py`.
- **Non-affine constraints:** inequality- and hash-chain-determined witnesses fall outside affine elimination and rely on the allowlisted arguments and executable negative tests above.
- **Sampling:** liveness and large regime covers are sampled rather than symbolically proved; a clean run is automated evidence, not a formal proof.

## Terminal-row `STXEW` and `HASNEXT` are deliberately unconstrained

Terminal-row `STXEW` (`STXEW_COL`, column `2963`) and `HASNEXT` (`HASNEXT_COL`, column `2966`) in `prover/validity/src/air/block_tx24.rs` intentionally carry no booleanity constraint. Adding a gate here changes the circuit and requires a new verification key without closing any soundness gap, for three independent reasons:

1. **Accounted for as a discharged Lean premise.** `block_tx24.rs` does not assert booleanity of `STXEW`; its deriving gate is transition-guarded and inactive on the final row. In principle `preprocessed_trace` can produce an exact-fill trace whenever `real = segs * (depth + 2)` is already a power of two, leaving no padding tail. In Lean, `Specie.Machines.DerivedRanges.Terminal` states explicitly that if the last row is an `smlast` row then columns `2963` and `2966` are boolean, and `Specie.Machines.DerivedRanges.stxe_bool` takes `Terminal` as a premise. `Specie.Machines.DerivedRanges.terminal_of_padded` discharges `Terminal` from `Layout segs h t.pp` and `ModPremises.hpad : segs * h < t.T`; that premise also carries the lock term and the v2 message binding, not only the terminal booleans (it is consumed by `formal/Specie/Machines/AuthorizationModP.lean`, `formal/Specie/Block/LaneSelection.lean`, `formal/Specie/Machines/TxEconomics.lean`, and `formal/Specie/Machines/EconLift.lean`, with the concrete layout supplied by `Specie.Machines.LayoutJoint.layout_ppAll` via `formal/Specie/Machines/OwedOf.lean`). In production, `prover/fold/specie-fold/src/prove.rs` pads every baked capacity class so `segs * h < t.T` holds.
2. **The steered output is `Unconsumed`.** The `LAST`-guarded fee muxes that read terminal `STXEW` feed the fee digest, which sits in the `Unconsumed` PI class above and is not consumed as a consensus value by the fold.
3. **Pinned by regression tests.** `prover/validity/tests/coinbase_maturation.rs` tests exact-fill forged terminal `STXEW` values (`a26_exact_fill_forged_terminal_stxe_unprovable` at `x = 1` and `a26_exact_fill_forged_terminal_stxe_nonboolean_unprovable` at `x ∈ {2, 3, 97, p - 1}`) as well as padded production traces (`padded_production_forged_terminal_stxe_one_repaired`, `padded_production_forged_terminal_stxe_nonboolean_repaired`), and all are rejected. The non-boolean exact-fill test acts as a regression guard rather than independent evidence (the fixture already fails at `x = 1`): it catches any future refactor that turns an `STXEW * G` gate into a gate affine in `STXEW`.

The exact-fill case is closed at the lock and register corners by two last-row product gates, `STXEW * SLKTX = 0` and `STXEW * SRGTX = 0` (`block_tx24.rs`): when `segs * h = t.T` the `hpad` premise fails, so the `Terminal` discharge — and with it the lock term and the v2 message binding — is unavailable exactly on a trace whose last row ends a lock or register transaction, and those traces are now rejected outright instead. Bare `STXEW` and `HASNEXT` at the terminal row stay unconstrained for the reasons above.
