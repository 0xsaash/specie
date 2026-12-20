# Lean `ModPremises` covers a strict subset of the block AIR, with no inventory of the excluded gates; whole extracted regions (fork domain, base-fee-next, ramp, bridge release, chained spend) sit outside it, so the completeness corollary proves satisfiability of a sub-AIR

**Severity**: Info
**Impact**: The Lean completeness corollary ("a valid block has a satisfying trace") is proved for `ModPremises`, which is a strict subset of the deployed block AIR's constraints. It therefore does not show that an honest prover can satisfy the full AIR. Nothing records which production gates are outside the model, so a completeness hole in an excluded region (for example a node-accepted value that the fork-domain or base-fee gates reject) would not appear in any formal lane.
**Validation Status**: Plausible
**Location**: `formal/Specie/Machines/AuthorizationModP.lean:82-147` (`ModPremises`); `formal/docs/modpremises.md` (S4); `ci/lean/check_premise_obligations.py:42-61, 493-535` (one-directional coverage); `formal/extracted/block_tx24_full_fingerprint.txt` (6938 constraints); `formal/extracted/block_tx24_{fork_domain,base_fee_next,ramp,bridge_release,chained_spend}_constraints.txt`; orphan modules `formal/Specie/Block/{ForkSchedule,BaseFeeNextSeam,ReleaseHeightBits,ExtractedRampProof,ExtractedBridgeReleaseProof,ExtractedChainedProof}.lean`; completeness corollary `formal/Specie/Block/GenesisComplete.lean:53` (`modPremises_from_genesis`), `formal/Specie/Block/ClassComplete.lean:388` (`modPremises_of_valid`)
**Found by agent:** sub-property-auditor, batch = security-properties.md#mirror-and-reference-faithfulness/lean-model-and-premise-inventory (children)
**Violates security property:** `security-properties.md#mirror-and-reference-faithfulness/lean-model-and-premise-inventory/extracted-gate-coverage`
**In scope of audit?** Yes. The gap bears on the completeness half of the property (node-accepted blocks must be provable).

## Description
`formal/docs/modpremises.md` and `check_premise_obligations.py` establish one direction: every gate a `ModPremises` field names is an extracted gate of the deployed AIR (identity-pinned, or golden-checked against `block_tx24_all_small_gates.txt`). The checker's own text says "no field assumes a fact outside the AIR". That direction is what soundness needs.

The converse is never checked or listed: which gates of the 6938-constraint `block_tx24` AIR are **not** in `ModPremises`. `ModPremises` names 1,361 gates in 52 `SatAllModP` fields plus 125 entries in five other fields. The extraction itself is regional: it covers gates touching anchor columns, and "1342 Poseidon2 consumers not expanded" plus `#LARGE` gates are recorded only by hash. Comparing the extracted regions with the namespaces that `ModPremises` and its sub-bundles (`DerivGates`, `MatGates`, `AccGates`, `SecAccGates`, `LaneMod`, the `Lift*.gates` lists) reference shows whole regions with no field:

| Extracted region (`formal/extracted/…`) | constraints in file | referenced by `ModPremises` | where else used |
|---|---|---|---|
| `fork_domain` (network selectors, `PI_NETWORK ∈ {1,2,3}`, `FD_D = 0`) | 141 lines | no | `ForkSchedule.lean` only; imported only by `Specie.lean` |
| `base_fee_next` | 365 lines | 2 gates (`ogc338`, `ogc344` in `DerivGates`) | `BaseFeeNextSeam.lean` (orphan); `ValidParent.base_fee` is a native assumption |
| `ramp` (release height > AGG_LAG) | 34 | no | `ExtractedRampProof`, `ReleaseHeightBits` (orphans) |
| `bridge_release` | 5 | no | `ExtractedBridgeReleaseProof` (orphan) |
| `chained_spend` | 29 | no | `ExtractedChainedProof` (orphan) |

A grep for `import Specie.Block.{ForkSchedule,BaseFeeNextSeam,ReleaseHeightBits,ExtractedChainedProof,ExtractedBridgeReleaseProof}` matches only `formal/Specie.lean`. These proofs are type-checked, but no soundness or completeness theorem consumes them.

The completeness corollary `modPremises_from_genesis` (via `ClassComplete.modPremises_of_valid`, whose `ClassCarried` has no fields and whose `ResidualsC` lists are all empty) concludes `ModPremises … ∧ SigPermBlocks …` on the constructed trace. It says nothing about the excluded gates. A concrete sign that `ModPremises`-completeness is not AIR-completeness: the corollary's network premise is `hnetid : 0 ≤ Q.netId ∧ Q.netId ≤ 4294967295`, and `auxOf` writes `lo16/hi16 Q.netId` into the network PI. So the corollary yields `ModPremises` for `netId = 7`. The deployed AIR's `fork_domain` gates (`ogc5`, `ogc9`, `ogc11`, `ogc13`, `ogc135`, `ogc136`) make that unsatisfiable, because `pub_ 164` must be 1, 2 or 3. Production network ids are 1-3 (`node/consensus/signing_domain.hpp:15`), so this is not a production completeness bug. It does show that the theorem's conclusion is strictly weaker than "the block AIR is satisfiable".

The fold side is not extracted at all (`formal/docs/bridge-fold-bindings.md`: "The Lean extractor reads ... `eval` functions, but not the fold's `connect` and `split_le` calls"). It is represented by hand-written `AggInterface.StepConstraints` ("nothing mechanizes the claim that the production builder emits exactly these constraints"), the `FoldWelds` and `RingWelds` premises, and the bridge table in `bridge-fold-bindings.md`. No list enumerates the fold's `connect`/`split_le`/range constraints against these models. Already-filed `fold-weld-evidence-for-extractor-gap-targets-legacy-flat-fee-release-composition` covers the bridge rows of that table only.

## Attack Scenario and Steps
No exploit today. This scenario shows what the gap hides:
1. A circuit change tightens an excluded region. For example, `base_fee_next` gains a bound, or `ramp` uses `>=` where the node uses `>`. A block the node accepts now violates one of those gates.
2. No honest prover can prove the block, so coverage halts (a completeness failure, in scope).
3. `check_premise_obligations.py` still passes, because every `ModPremises` gate is still in the AIR, and `modPremises_from_genesis` still type-checks. The formal evidence keeps claiming completeness.

**Attack Requirements and Assumptions:**
- Requires a native/AIR divergence inside an excluded region. None is known today.
- A miner only needs to produce such a block, with no special capability.

## Impact on Users
None directly. The formal completeness claim is read as covering the deployed block circuit, but it covers only the 1,361 + 125 modelled gates plus the permutation blocks. Completeness of the fork-domain, base-fee-next, ramp, bridge-release and chained-spend regions, and of all fold-level constraints, rests on tests alone.

## Technical Details / Code Analysis
`ci/lean/check_premise_obligations.py:49-54` (the direction that is checked):
```
'WHAT IS ALREADY MECHANICAL ... every gate any field assumes is traceable to the deployed AIR. `air_surface()` resolves all 52 fields ...
 So no field assumes a fact outside the AIR, which is the one failure the external argument could not absorb.'
```
`formal/extracted/block_tx24_full_fingerprint.txt:1`:
```
block_tx24 canonical AIR (economics=true, depth=2, prep_w=43): constraints=6938 distinct_child_nodes=163098 content=528c43630a51e1b4
```
`formal/Specie/Gen/ExtractedForkDomain.lean:154-176` (excluded gates, network membership):
```lean
def ogc5 ... := (((((0) + (l 5425)) + (l 5426)) + (l 5427)) - (1))
def ogc9 ... := ((l 5425) * ((l 5425) - (1)))
def ogc135 ... := ((pub_ 164) - ((((0) + ((l 5425) * (1))) + ((l 5426) * (2))) + ((l 5427) * (3))))
def ogc136 ... := ((pub_ 165) - ...0...)
```
`formal/Specie/Block/ClassComplete.lean:366-376` (`auxOf` writes `lo16 Q.netId` into the network PI) and `GenesisComplete.lean:53-90` (`hnetid : 0 ≤ Q.netId ∧ Q.netId ≤ 4294967295`).

## Reproduction
None (no toolchain). Static confirmation:
- `grep -o "Specie\.Extracted\.[A-Za-z0-9]*"` over `AuthorizationModP.lean`, `DerivedRanges.lean`, `MaturationGates.lean`, `AccumulatorRanges.lean`, `MsgLaneLift.lean`, `BridgeSuffix.lean`, `ReleaseFee*.lean`, `FeeCeilingSumLift.lean`, `LiftRailSeeds.lean` and the `Lift*.lean` files `ModPremises` names returns no `ForkDomain`, `Ramp`, `BridgeRelease` or `Chained`.
- With Lean, an `example` instantiating `modPremises_from_genesis` at `Q.netId = 7` type-checks. Evaluating the extracted `ForkDomain.ogc135` on the resulting public row is nonzero for every selector assignment.

## Recommendations
Add a generated reverse inventory: for each of the 6938 extracted constraints (including `#LARGE` and Poseidon2 consumers by hash), record whether a `ModPremises` field names it, a permutation-block field covers it, or it is explicitly excluded with a reason. Fail CI on any unclassified constraint. Bring `fork_domain`, `base_fee_next`, `ramp`, `bridge_release` and `chained_spend` into `ModPremises` and discharge them in `ClassComplete`, or list them as completeness residuals. Narrow the completeness premise `hnetid` to the designated network ids. Extend the same inventory to the fold's `connect`/`split_le`/range constraints against `StepConstraints`, `FoldWelds` and `RingWelds`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
