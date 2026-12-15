# The `ModPremises` assumption

<!-- PINNED: fields=52 gates=1361 -->

The Lean library proves that a block satisfies the protocol's validity predicate
`Specie.Protocol.ValidBlock ctx st hdr body st'` from three things: what a verified block proof
establishes about the trace, the node's native checks, and the stated cryptographic assumptions.
The proof-side input is a premise bundle, `ModPremises`
([`Specie.Machines.AuthorizationModP`](../Specie/Machines/AuthorizationModP.lean)), which the library
assumes and never constructs. This page states what the bundle contains and what would have to hold
for a production node to supply it.

`ValidBlock` ([`Specie.Protocol.ValidBlock`](../Specie/Protocol/ValidBlock.lean)) is written from the
protocol rules alone, with no reference to traces, gates or proofs. The
[field map](validblock-field-map.md) records which theorem supplies each of its requirements.

## The bundle

52 fields of `ModPremises` are `SatAllModP` assumptions: every gate in a named list vanishes modulo
the field prime on the trace. Together they name 1,361 gates. The block-level theorems take the
bundle as a hypothesis, so a successful `lake build` proves a conditional result.

The release fields cover bridge releases. The two release-gross gates force the low and high gross
limbs to zero off release rows. The release-fee field constrains the fee limbs and their running
total, the pricing field checks the gross, quotient and remainder, and the bridge-suffix field checks
the sticky flag and which transaction may start after it. Their honest-witness proofs are in
`ReleaseGrossAtBlock`, `ReleaseFeeAtBlock`, `ReleasePricingAtBlock` and `BridgeSuffixRows`.

Adding a field would weaken the theorems without changing their statements or breaking the build.
`ci/lean/check_premise_obligations.py` prevents that: it pins the field and gate counts (the marker at
the top of this page must match them), fails on a new field until it is declared with a reason, and
fails if a declared field is renamed or removed.

The lift lemmas (`lift_ogcN`) take `SatModP` as a hypothesis and conclude `Sat` over the integers, so
lifted gates are assumed in the same way as gates used directly.

## From node acceptance to the bundle

| Step | Claim | Status |
|---|---|---|
| S1 | The node accepted the block, so a proof verified under the deployed key, with public inputs that identify this block's header, body and parent state. | Not formalized. It concerns the node implementation. |
| S2 | A proof verified under that key, so the trace satisfies the constraint system the key commits to. | The soundness of the proof system. It cannot be proved inside the library, which would be assuming what it checks. |
| S3 | The key commits to the constraint system in `formal/extracted/`. | Provenance, described below; not a proof. |
| S4 | That constraint system is satisfied, so every gate in the bundle vanishes. | Checked mechanically. |

### S4

`check_premise_obligations.py` resolves all 52 fields to their gates and requires each gate to be
either:

- **identity-pinned**: a `Specie.Extracted.<Region>.ogcN` alias that the generator resolves by exact
  expression against the extracted region, failing on no match or on more than one; or
- **golden-linted**: a hand-written gate whose `-- GOLDEN:` line `ci/lean/check_derived_gates.py`
  checks against `formal/extracted/block_tx24_all_small_gates.txt`.

So no premise assumes anything the AIR does not assert. Gates are referred to by identity, never by
extraction position, which `ci/lean/check_no_positional_refs.py` enforces; a positional reference
would silently point at a different gate after a constraint was inserted. The lift subject ledger
(`ci/lean/lift_subjects.tsv`, checked by `ci/lean/check_lift_subjects.py`) catches a regenerated lift
that proves fewer subjects than before.

The axiom audit checks that no declaration in `Specie.*` uses `sorryAx` or an axiom outside
`propext`, `Classical.choice` and `Quot.sound`. Its negative controls confirm it catches a `sorry`,
an opaque body and an added constructor. The only assumption is the named bundle.

### S3

`ci/rebake.sh` extracts the AIR fingerprint, the Lean model and the census inputs in one stage, so the
AIR the library reads and the AIR the bake used change together or the fingerprint check fails. The
fingerprint (`formal/extracted/block_tx24_full_fingerprint.txt`) is computed at Merkle depth 2;
`prover/validity/tests/fingerprint_depth_invariance.rs` shows the depth-30 AIR used by consensus has
the same constraint count, node count, preprocessed width and content digest.

`conformance/rebake_provenance.json`, written by `ci/rebake_stamp.sh`, records for the bake behind the
pinned keys: the source snapshot, the export version, the fingerprint and each network's
`fold_vk_sha256`. This shows the artifacts came from one source tree. It does not show that the key
commits to the extracted constraint system; that would need a checked statement comparing the two.

### S2

S2 is the soundness of the proof system at the deployed parameters, and the correspondence between the
verifier analysed and the verifier the node runs. It is the subject of the
[soundness analysis](../../docs/papers/specie-soundness-analysis.pdf) and of review of the vendored
proving code (`prover/validity/vendor`, `prover/fold/vendor`).

## The audit verdict

Because S1–S3 are not proved here, the formal audit reports `CONDITIONAL` (exit code 3) when every
check passes: the theorems hold, conditional on `ModPremises`. Exit code 1 means a check failed.

```sh
python3 ci/lean/check_premise_obligations.py   # fields, gates, pins; exit 3 while the bundle is assumed
python3 ci/lean/check_region_consumers.py      # identity references, none positional
python3 ci/lean/check_no_positional_refs.py
python3 ci/lean/check_lift_subjects.py
python3 ci/lean/check_derived_gates.py
./ci/check_lean_proofs.sh --require-lean       # proofs, axiom audit and the obligation
./ci/formal_audit.sh                          # every lane
```
