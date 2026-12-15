# Layout of `formal/Specie/`

The Lean library has four layers, one folder each. From lowest to highest:

| Layer | Contents |
|---|---|
| `Specie.Gen` | Generated from the deployed AIR and ledger. Never edited by hand. |
| `Specie.Protocol` | The specification model: what a valid block is. |
| `Specie.Machines` | Reusable proof machinery, not specific to the block AIR. |
| `Specie.Block` | The proofs about the block AIR, built from the layers below. |

A module imports only from its own layer or a lower one. The few exceptions are listed in
`ci/layer_classify.py`, which checks the rule and prints the import counts between layers. The list
may shrink but not grow.

## `Specie.Gen`

The extracted gate modules (`Extracted*`, in the `Specie.Extracted.*` namespaces), the column symbol
tables (`AirColumnSymbols`, the most-imported module), the permutation equations (`GenPerm*`), the
column congruence components (`ColCongr*`), the field lifts over the extracted gates (`Lift*`) and
`Poseidon2Consts`. These are regenerated when the circuit changes, and CI checks they are current.

The generated lift modules use helpers from Machines, which is the main exception to the import
rule. `PermWindowsOf`, `WiredBlk` and `PubOfBlock` also import block or protocol types.

## `Specie.Protocol`

`ValidBlock` (block validity and the `Params` record), `ExecLink`, `SigVerifyInst` and
`SupplyLedger`. This is the statement of what the chain is; the rest of the library proves the
implementation meets it. These four modules share a few helpers from Machines.

## `Specie.Machines`

Proof techniques that apply to any AIR with Merkle rails, fold chains or windowed layouts:

- rail induction (`FoldChain`, `RailSem`, `RailReg`, `RailSeg`) and the fold-chain pattern;
- segment grammar and the latch machines;
- permutation faithfulness (`PermFaithful`);
- message and digest folds, and canonicity;
- the lift machinery (`LiftCore`, `LiftRailSeeds`) and column infrastructure (`ColBuilder`,
  `ConstructProbe`, `CanonicalLayout`, `EnvOf`, `TraceSemantics`, `KoalaLift`);
- shared lemmas: `Lemmas`, and `LemmasCore`, which imports only Mathlib, for modules deep in the
  graph.

`ChainInv`, `LeafConversion`, `MaturedKnown`, `MaturedRest`, `RestInv` and `SupplyBlock` import
from Block and belong there.

## `Specie.Block`

Where the general machinery meets the deployed block AIR: `Assembly`, `ClassComplete`,
`BlockComposition`, `ChainComplete`, `NativeBlock`, `GatedDecode` and `DecodeGate`, `FreeSlot`,
`PayloadOcc`, and the connecting modules (`*Seam`, `*Conversion`, `*Link`).

## Outside the library

`formal/instances/` holds the reference-chain instances (`RefChain*`). `lake` does not build them;
the scripts `ci/lean/validate_refchain_*.sh` compile each instance against the library and audit
the axioms of every theorem they compile.

`formal/wire/` proves that the Rust block-body decoder agrees with `decodeBody`, the library's
`DecodeCorrespondsToRust`, through an Aeneas translation of the Rust. It is a separate Lean project
built with the Aeneas toolchain; see `formal/wire/README.md`.

## Where new code goes

- Proof machinery that is not specific to the block AIR: `Specie/Machines/`.
- Block-AIR proofs: `Specie/Block/`.
- The specification model: `Specie/Protocol/`, changed only with the spec.
- `Specie/Gen/`: never by hand; change the generator.
- The `Specie.Extracted.*` namespaces and the column names come from the extractor and change only
  when the AIR changes.
