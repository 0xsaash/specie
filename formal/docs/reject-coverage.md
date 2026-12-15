# Reject coverage

Soundness of the block proof means: if a proof verifies, the block is valid by the node's rules.
Equivalently, a block the node rejects has no accepted proof. (Completeness is the other direction:
every valid block can be proved.) This page describes how each reject rule is tracked toward
soundness. It locates where each rule is enforced and what evidence supports that; it does not by
itself prove the implication.

The rules are in the [consensus specification](../../docs/spec/specie-data-structures-spec.pdf), and
[reject reasons](../../docs/reject-reasons.md) lists where each one is enforced.

## The registry

`prover/validity/tests/consensus_coverage.rs` assigns every Rust `RejectReason` and `BlockReject`
a locus, using exhaustive matches so a new reason cannot be left out. For in-circuit rows it names
the constraint, a negative test and the Lean seam. `ci/check_reject_completeness.sh` checks that the
native reject codes (`node/consensus/ledger.hpp`) and the Rust ones (`state_machine.rs`) match. The
registry is the row-level record; this page does not repeat it.

| Locus | Meaning |
|---|---|
| `InCircuit` | enforced by an AIR or fold constraint |
| `OpSequenceVk` | enforced by the operation shape the verifier key commits to |
| `Poseidon2` | follows from the stated hash property |
| `Obligation` | a check the consumer must run, because the proof does not provide it |
| `Gap` | neither proof enforcement nor an obligation assigned |
| `Retired` | kept for numbering; canonical block input cannot produce it |
| `NotARule` | the success value or a wrapper |

In-circuit rows are graded by evidence:

| Rung | Meaning |
|---|---|
| `SEAM_DISCHARGED` | a constraint, a negative test that distinguishes it, and a Lean seam are all cited |
| `COVERED` | additionally, an extracted-gate implication discharges the seam's arithmetic premise |
| `PARTIAL` | in-circuit, with its parts named, but not yet `SEAM_DISCHARGED` |
| `UNPROVABLE_BY_CONSTRUCTION` | the argument relies on how the witness is built; reported separately |

Some negative tests run `check_constraints` rather than a full FRI proof.

## Current summary

`print_coverage_summary` prints these two lines, and `ci/check_coverage_ladder.sh` fails if this
page does not contain them exactly. The first counts transaction reject codes by locus; the second
counts the evidence rungs.

```text
consensus coverage (per-tx Reject): in-circuit=20 obligation=0 op-sequence-VK=5 poseidon2=1 GAP=0
evidence ladder: COVERED(extracted-fact discharge)=15 of SEAM-DISCHARGED=20 UNPROVABLE-BY-CONSTRUCTION=1 PARTIAL(in-circuit, legs named)=7 OBLIGATION(light-client gap, excluded from coverage)=0
```

There are no `Gap` or `Obligation` rows. Seven in-circuit rows are `PARTIAL`.

`DuplicateNewCommitment` and `CoinbaseDuplicateCommitment` are reserved: equal commitments in
different slots are allowed. `BridgeLockChainIdMismatch`, `BridgeLockFieldsInV1` and
`BridgeLockMalformedCommitment` are reserved on the canonical wire path. All five keep their numbers
in the native and Rust enums.

## Beyond this page

`COVERED` is a result about named extracted gates and a seam, not a proof that the deployed verifier
accepts only valid blocks. The [field map](validblock-field-map.md) records which theorem supplies each
part of block validity, and [`ModPremises`](modpremises.md) describes the steps from a verified proof
to the gate premises. Native checks, canonical decoding, field-to-integer ranges and fold bindings are
documented with those.
