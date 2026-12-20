# `state_machine.rs` calls itself a test-only mirror "never on the proving path", but the block AIR, the fold and the node-linked release screen read their consensus rules from it

**Severity**: Info
**Impact**: The Rust mirror's header says it is a differential oracle that is not deployed. In fact it is the single source of the security-fee table the AIR constrains, the release-amount rule the node's linked release screen applies at connect, and the emission, base-fee and class constants the fold uses. A maintainer who trusts the header could change it as test code and silently change both the circuit and a node verdict. The C++ side keeps a separate hand copy. No current divergence was found.
**Validation Status**: Plausible
**Location**: `prover/validity/src/state_machine.rs:1-9` (module header), `:144-200` (`SEC_FEE_BPS`, `release_fee`, `check_release_amount`); consumers `prover/validity/src/air/block_tx24.rs:19, 294-310, 4351-4370`; `prover/fold/specie-fold/src/screen.rs:8, 100`; `prover/fold/specie-fold/src/prove.rs:277-279, 1027, 1255`; C++ copy `node/consensus/ledger.hpp:1-10, 40-200`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#mirror-and-reference-faithfulness/rust-native-mirrors`
**Violates security property:** `security-properties.md#mirror-and-reference-faithfulness/rust-native-mirrors` ("the Rust `state_machine`, release screening and other native mirrors used by the node or prover match both the C++ node and the AIR"). This is a hint-quality fragility, not a current mismatch.
**In scope of audit?** Yes. The scope names "the Rust `state_machine` and other Rust native mirrors where the node uses them".

## Description
`state_machine.rs:1-9`:
> Test-only and not deployed: the C++ engine is the single consensus implementation, and this independent mirror exists as the differential reference it is cross-checked against. It is never on the proving path; the prover proves a transition rather than validating one.

`node/consensus/ledger.hpp:1-10` makes the matching claim: "This is the authoritative implementation; the Rust port in the prover is the differential oracle".

Production consumers of `state_machine`:
- **Block AIR.** `air/block_tx24.rs:4351-4370` reads `SEC_FEE_BPS` / `SEC_FEE_BPS_MAX` / `HALVING_INTERVAL` to build the in-circuit security-fee era table. Lines 294-310 const-assert release-fee properties over the same table. Line 19 imports `realized_fee`, `vsize` and `BASE_FEE_GENESIS`.
- **Node-linked release screen.** `screen.rs:100` calls `state_machine::check_release_amount`, and the module doc says "so the rule has one home". The node reaches it through `specie_accept_batch_release_stateless` from `BridgeState::ApplyBlock` at connect. Its result decides `BadReleaseProof`.
- **Fold witness and rule screen.** `prove.rs:277-279` uses `emission` and `AGG_LAG`, and lines 1027 and 1255 use `release_fee`, `FLOOR`, `MAX_RELEASE_AMOUNT` and `release_net`. Also `SIG_CLASSES`, `TOP_SIG_CLASS` and `MAXCB` (code-locations: `SIG_CLASSES` / `class_ntx`).

So the "test-only differential mirror" is the circuit's and the linked verifier's source of these rules. The C++ "authoritative" engine is an independent hand copy (`ledger.hpp`). Their agreement is held by:
- `static_assert`s against the generated header for some scalars (`ledger_abi.cpp:17-32`);
- KAT consumers (`check_fee_model_kats.cpp` over `fee_model_kats.json`, with sec-fee heights covering epochs 0..12);
- hand vectors (`check_capacity_class.cpp`).

There is no `static_assert` tying `specie_core::SEC_FEE_BPS`, `SEC_FEE_BPS_MAX`, `SIG_CLASSES`, `BASE_FEE_MAX`, `BASE_FEE_MAX_CHANGE_DENOM` or `MAX_PAYLOAD` to the generated `consensus_constants.h`, even though the generated header has `SEC_FEE_BPS_BY_EPOCH`, `SEC_FEE_BPS_TERMINAL`, `SIG_CLASSES` and the rest.

Side-by-side values today (all equal):
| Item | C++ `ledger.hpp` | Rust `state_machine.rs` | AIR |
|---|---|---|---|
| sec-fee table | `{4,4,4,4,4,4,4,12,16,18,19}`, max 20, `k>=11` | same, `k>=len` | imports Rust table |
| release fee | `max(F_FEE, gross*2bps/1e4)` u128 | same | RELF = floor(2bps*gross/1e4) (F_FEE never binds above FLOOR, const-asserted) |
| release range | `gross>A_MAX || gross>MAX_RELEASE_AMOUNT` | `gross>u32::MAX` / `>MAX_RELEASE_AMOUNT` | `gross<=MAX_RELEASE_AMOUNT` borrow |
| capacity load | `max(in, s_real/8+1)`, classes {128,256,512} | same | fold `SIG_CLASSES` = Rust |
| base_fee_next | u128, min step 1, clamp [F_FEE, 2^32-1] | same | carried PIs |

## Attack Scenario and Steps
Fragility only:
1. A developer adjusts `state_machine.rs` (say the `SEC_FEE_BPS` table, or `check_release_amount`), believing from the header that it is a test oracle.
2. The block AIR and the node's linked release screen change at once. The C++ ledger does not.
3. The tests would catch it if they run. `check_fee_model_kats` catches a sec-fee change. The `diff_consensus` differential test (`node/test/equivalence/diff_consensus/diff_consensus_test.cpp:236-260`, `CheckMathSample`) compares `emission`, `base_fee_next`, `sec_fee(_bps)`, `release_fee(_bps)` and `release_net` against `check_release_amount` over edges and random samples. These are test gates, not build-time ties, so the header's "test-only" label also misdescribes what those tests protect. If they are skipped, native connect (C++ `CheckRelease` plus the Rust screen) would reject or accept differently from the C++-only paths (`AppendBodyOps`, admission), and the AIR would follow Rust.

**Attack Requirements and Assumptions:**
- A maintainer change. No external adversary.

## Impact on Users
None today. The documentation inverts which copy is live, which raises the chance of a one-sided consensus change.

## Technical Details / Code Analysis
See the citations above. Key lines:
- `prover/validity/src/air/block_tx24.rs:4351`: `use crate::state_machine::{HALVING_INTERVAL, SEC_FEE_BPS, SEC_FEE_BPS_MAX};`
- `prover/fold/specie-fold/src/screen.rs:100`: `use specie_prover::state_machine::{check_release_amount, ReleaseAmountError};`

## Reproduction
None.

## Recommendations
- Correct the module header to name its production consumers.
- Add `static_assert`s in `ledger_abi.cpp` tying `specie_core::SEC_FEE_BPS[k]` / `SEC_FEE_BPS_MAX` / `SIG_CLASSES` / `BASE_FEE_MAX` / `BASE_FEE_MAX_CHANGE_DENOM` / `MAX_PAYLOAD` to the generated header.
- Keep `diff_consensus` gating on every change to either file. Consider a committed release-amount KAT (`gross`, `height` → accept/fee/net) so the tie does not depend on the differential lane running.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
