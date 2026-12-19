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

## From a verified aggregate to the bundle

The implication starts when the production verifier accepts a **new aggregate for an indexed
ancestor**. Native block acceptance can precede aggregate coverage for that block. Four steps
connect a successful verification to the Lean theorem.

### S1. Which chain statement did the node verify?

In the node, `DeriveAggVerifyInputs` reads the ancestor's serialized header, rules version and
height from the block index. It derives cumulative mined work by subtracting genesis work, reads
the genesis ID from that chain and supplies the protocol genesis state root.

* A verify-only node calls `FoldVerifier::Verify`, which selects the embedded key by the
  ancestor's rules version and the node's ring depth.
* A proving node uses `ProverClient::Verify`. In production FRI mode the client checks the
  daemon key against the node's pin for its configured rules version and ring depth. The daemon
  uses its initialized key for each request. The request's rules-version field does not select
  another key. Both paths call the same Rust aggregate verifier.

When verifying or proving, startup checks the embedded key digests. The [verifier profile][profile]
identifies the two key files and the reference verifier. The depth-seven key lives under
`conformance/mainnet`. The current baked genesis table binds testnet and regtest and has no
mainnet genesis entry.

The Rust entry point `specie_verify_aggregate` checks the cyclic verifier data and verifies the
proof under the selected key. It compares the authenticated public inputs with the expected genesis
and tip state roots, genesis and tip header IDs, cumulative work, height and network. With the
history feature it also checks the genesis history anchor. The [acceptance vectors][vectors]
exercise the reference binary at both ring depths.

The aggregate call receives the header and chain context. The body and immediate parent state
enter the argument elsewhere. On the parent-known path, `SubmitBlock` derives the execution and
ring commitments from the body. The recursive step connects the prior state and block ID and
binds the verified block's execution digest to the header. A formal correspondence still has to
show that the native inputs, circuit commitments and Lean block denote the same transition.

### S2. What follows from successful verification?

Inferring a satisfying witness requires cryptographic soundness of the outer recursive proof and
the inner STARK, including its polynomial commitments and FRI checks, at the deployed parameters.
It also requires the running verifier to implement the circuit and verification algorithms under
analysis. The profile pins the build inputs, parameters and reference binary. Replaying a finite
set of vectors tests that binary on those inputs. These assumptions remain external to the Lean
theorems. See the [soundness analysis](../../docs/papers/specie-soundness-analysis.pdf).

### S3. Which block equations does the recursive circuit check?

1. `FoldCore::new` obtains wrapper verifier data and the preprocessed-column commitment for each
   signature class (128, 256 and 512). In `build_cyclic_ivc_canonicity_classed` the selectors
   must choose exactly one class. The circuit selects its constants cap and circuit digest,
   verifies the block wrapper proof, and connects its eight public commitment elements to the
   selected class's commitment. This binds the fixed column values as well as the wrapper key.
2. The wrapper builder `real_wots24_ai_ntx` gets ordered symbolic constraints for the depth-30
   `BlockWotsAir`. Its evaluator emits the wide `BlockAir` equations first, then the signature
   equations. In `verify_membership_block_proof_with_pi` the wrapper translates the expressions
   into circuit operations, folds their values with the challenge and constrains the result
   against the opened quotient. The outer key authenticates this nested verifier circuit.
3. The extractor records an [ordered fingerprint][fingerprint] for the canonical depth-two
   `BlockAir`. The fold crate's `inner_air_crosscheck` compares its standalone block AIR with this
   golden. The validity crate's `fingerprint_depth_invariance` compares selected depth and height
   configurations. These tests cover expression shape and content. Fixed column values are a
   separate input to the circuit.

The [rebake record][rebake] links the source snapshot, extraction fingerprint and hashes of both
outer keys. The `fold_vk_pin` tests rebuild verifier data at the two ring depths and compare it
with the pins. Neither a key digest nor the block-expression fingerprint proves that every
accepted nested proof supplies the Lean trace. The remaining steps are: (a) a checked argument for
the wrapper's translation and the interpretation of its public inputs, fixed columns and witness
rows as the trace on which Lean evaluates these gates; and (b) correspondence between the
hand-written outer fold-step model (`AggInterface.lean`: `StepConstraints`, `StepComponents`,
`WorkComponents`) and `build_cyclic_ivc_canonicity_classed` (note that the production classed fold
checks coinbase-ring membership with an inline Plonky2 Merkle gadget rather than a separate
`Ring24Air` wrap proof; `Gen/ExtractedRing.lean` models a stand-alone AIR that production does not
verify).

### S4. Which extracted equations does Lean assume?

`check_premise_obligations.py` resolves all 52 `SatAllModP` fields to 1,361 gates. Each gate is
an identity-pinned alias that the generator resolves by exact expression against its region, or a
hand-written gate whose golden annotation is checked against the extraction. The checker also
accounts for 125 gate entries across five other bundle fields. The positional reference guard
prevents an insertion from silently retargeting a reference. The lift subject
ledger checks that regeneration preserves the declared subjects.

This inventory checks membership in the extracted equations. Applying it to a particular
verified aggregate still requires S1–S3. Independently, the axiom audit checks that declarations
in `Specie.*` use only `propext`, `Classical.choice` and `Quot.sound`. The production implication
is tracked as the explicit obligation `modpremises_supplied_by_production`.

[profile]: ../../docs/spec/verifier-profile.json
[vectors]: ../../docs/spec/verifier-profile/acceptance.json
[fingerprint]: ../extracted/block_tx24_full_fingerprint.txt
[rebake]: ../../conformance/rebake_provenance.json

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
