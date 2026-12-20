# Lean aggregate acceptance model omits the network-id, root(F_1) and PI-count bindings production relies on, and block soundness assumes the network binding (`DomainAgrees`) instead of deriving it

**Severity**: Info
**Impact**: The Lean soundness results say nothing about network separation or the history genesis anchor, even though production depends on both. A change that drops or misplaces either binding in the fold ABI would leave every Lean theorem and its CI lane green.
**Validation Status**: Plausible
**Location**: `formal/Specie/Block/AggInterface.lean:66-121` (`AggPIs`, `PiBindingsOk`, `Accepted`); `formal/Specie/Protocol/ValidBlock.lean:90-98` (`DomainAgrees`); `formal/Specie/Block/BlockComposition.lean:553` onward, `formal/Specie/Block/NativeBlock.lean:176`, `formal/Specie/Block/Summit.lean:74` (`hda` hypothesis); `formal/Specie/Block/ForkSchedule.lean` (imported only by `formal/Specie.lean`); production `prover/fold/specie-fold/src/abi.rs:104-196` (`verify_aggregate_impl`), `prover/fold/specie-fold/src/canonicity.rs:1061-1071`
**Found by agent:** sub-property-auditor, batch = security-properties.md#mirror-and-reference-faithfulness/lean-model-and-premise-inventory (children)
**Violates security property:** `security-properties.md#mirror-and-reference-faithfulness/lean-model-and-premise-inventory/model-bindings-and-residual-hypotheses-discharged`
**In scope of audit?** Yes. The scope names the Lean `formal/` model as a mirror component whose drift can hide a disagreement.

## Description
Production's external aggregate verifier, `verify_aggregate_impl` (`abi.rs`), binds the following after `vk.verify`:
1. genesis root, tip `stateRoot`, genesis id, tip id, cumulative work and height (`abi.rs:137-162`);
2. **network id**: `pis[NET_OFF_CLASSED..+2]` must equal `network_of_genesis(gid).network_id()` split into 16-bit limbs (`abi.rs:164-177`);
3. **`root(F_1)`**: with `history`, `pis[HIST_OFF_CLASSED..+12]` must equal `Frontier::genesis(gid).root()` (`abi.rs:179-191`);
4. **PI count**: `vk.common.num_public_inputs` and `pis.len()` must reach the network and history offsets (`abi.rs:167, 182-184`).

Inside the fold, every step connects its network PI to the inner proof's network PI and to the selected block proof's `PI_NETWORK` limbs (`canonicity.rs:1061-1071`). The ABI check in item 2 is therefore what ties every block AIR's `PI_NETWORK` to the node's network.

The Lean model of acceptance keeps only item 1:

```lean
-- formal/Specie/Block/AggInterface.lean:107-121
def PiBindingsOk (cfg : Config) (tip : TipValues) (pis : AggPIs) : Prop :=
  pis.rInitial = cfg.genesisRoot
  ∧ pis.rLatest = tip.stateRoot
  ∧ pis.idInitial = cfg.genesisId
  ∧ pis.idLatest = tip.id
  ∧ pis.cum = tip.cumWork
  ∧ pis.height = tip.height

def Accepted (V : ProofSystem) (cfg : Config) (tip : TipValues) (agg : V.Proof) : Prop :=
  V.DecodeOk cfg.vkTag agg
  ∧ V.CyclicVdBound cfg.vkTag agg
  ∧ V.VerifyOk cfg.vkTag agg
  ∧ PiBindingsOk cfg tip (V.pisOf agg)
  ∧ (cfg.historyEnabled = true → V.HistLayoutOk cfg agg)
```

`AggPIs` (lines 69-82) has no network field. `Config` has no network id. The history anchor is hidden inside the abstract `HistLayoutOk`. `StepConstraints` has no network weld. A grep for `network`, `netId` and `PI_NETWORK` over `Specie/Block/Agg*.lean` finds nothing.

At the block level, every soundness theorem takes the network binding as a hypothesis:

```lean
-- formal/Specie/Protocol/ValidBlock.lean:94-98
structure DomainAgrees (t : Specie.Trace.Trace) (Q : Params) (height : Int) extends DomainCanon Q : Prop where
  netLo : t.pub_ Specie.Gen.AirColumns.PI_NETWORK = lo16 Q.netId
  netHi : t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + 1) = hi16 Q.netId
  fork : ∀ r, t.main r Specie.Gen.AirColumns.FD_D = lo16 (Q.forkIdAt height)
            ∧ t.main r (Specie.Gen.AirColumns.FD_D + 1) = hi16 (Q.forkIdAt height)
```

It appears as `(hda : DomainAgrees …)` in `validBlock_scaffold` and its siblings (`BlockComposition.lean:553, 616, …`), in `NativeBlock.validBlock_native_derived` (line 176) and in `Summit` (line 74). Nothing discharges it. `ForkSchedule.lean` derives the fork limbs (= 0) and network membership in {1, 2, 3} from the extracted `fork_domain` gates. It says itself that it "cannot say which one" network. No theorem uses it: it is imported only from the library root `formal/Specie.lean:154`, and its gates (`ForkDomain.ogc5..ogc136`) are not a `ModPremises` field. The `fork` conjunct is therefore also assumed, even though the derivation exists.

The gap: production relies on three bindings (network id, `root(F_1)`, PI count). None of them is in a modelled acceptance predicate, and the block-level network and fork binding is an undischarged hypothesis. The sub-property requires these to be modelled, and they are assumed instead.

## Attack Scenario and Steps
No exploit exists today: production performs all three bindings. This scenario shows what the Lean evidence would miss:
1. A refactor of `verify_aggregate_impl` drops the `NET_OFF_CLASSED` comparison, or reads it at a stale offset after the 23/59/62 recursion-profile rebake moves PI offsets.
2. A testnet aggregate (network 2) then verifies on a mainnet node whose genesis-id pin it also satisfies (for example a shared test genesis), or a block AIR proof made under one network's signing domain is accepted under another.
3. `lake build`, `ci/lean/check_premise_obligations.py` and every formal lane still pass. `Accepted` never mentioned the network, and `DomainAgrees` is supplied by hand.

**Attack Requirements and Assumptions:**
- Requires a future production change. The Lean model's omission is what lets that change go unnoticed.
- No attacker capability beyond submitting an aggregate.

## Impact on Users
None today. Reviewers who read the Lean development as covering aggregate acceptance would believe network separation and the history genesis anchor are formally established. Both rest only on Rust code and tests.

## Technical Details / Code Analysis
Production network binding, `prover/fold/specie-fold/src/abi.rs:164-177`:
```rust
    {
        use crate::canonicity::{NET_LIMBS, NET_OFF_CLASSED};
        let net = crate::network_pins::network_of_genesis(gid_arr).ok_or(5)?;
        if vk.common.num_public_inputs < NET_OFF_CLASSED + NET_LIMBS || pis.len() < NET_OFF_CLASSED + NET_LIMBS {
            return Err(5);
        }
        let id = net.network_id();
        let want = [id & 0xffff, id >> 16];
        for l in 0..NET_LIMBS {
            if pis[NET_OFF_CLASSED + l].as_canonical_u32() != want[l] {
                return Err(5);
            }
        }
    }
```
Production `root(F_1)` binding, `abi.rs:179-191`:
```rust
    #[cfg(feature = "history")]
    {
        ...
        let anchor = specie_prover::history_w24::Frontier::genesis(&c24, gid_arr).root(&c24);
        if pis[HIST_OFF_CLASSED..HIST_OFF_CLASSED + 12] != anchor[..] {
            return Err(5);
        }
    }
```
Fold weld of each block's `PI_NETWORK`, `canonicity.rs:1061-1071` (classed lane): `builder.connect(network[l], inner_network[l])` and `builder.connect(network[l], Σ sel·block.PI_NETWORK+l)`.

Lean AIR-side network gates, `formal/Specie/Gen/ExtractedForkDomain.lean:154-176`: three boolean selectors at columns 5425-5427 that sum to 1, `pub_ 164 = s1 + 2 s2 + 3 s3`, `pub_ 165 = 0`, and `FD_D = FD_D+1 = 0`. These are consumed only by `ForkSchedule.lean`, which no theorem imports.

## Reproduction
None (no Lean toolchain in this container). To confirm:
- `grep -n "network\|netId" formal/Specie/Block/AggInterface.lean` returns nothing.
- `grep -rln "import Specie.Block.ForkSchedule" formal/` returns only `formal/Specie.lean`.
- With Lean: `#print axioms Specie.Block.BlockComposition.validBlock_scaffold`, then `#check @Specie.Block.BlockComposition.validBlock_scaffold`. The signature shows `hda : DomainAgrees …` as a binder.
- Fault injection: delete the `NET_OFF_CLASSED` block from `abi.rs` in a scratch copy and run `ci/formal_audit.sh`. It stays green.

## Recommendations
Add `network : List Nat` and `histAnchor : List Nat` to `AggPIs`. Add the network id and the genesis frontier root to `Config`. Add `pis.network = limbs cfg.networkId` and `pis.histAnchor = cfg.f1Root` to `PiBindingsOk`, and the exact PI count to `Accepted`. Model the per-step network weld in `StepConstraints`. Then discharge `DomainAgrees.netLo/netHi` from acceptance plus the weld, and `DomainAgrees.fork` from `ForkSchedule.fork_limbs_zero_modp`, after adding the `fork_domain` gates to `ModPremises`. Remove the `hda` binder from the top-level theorems.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
