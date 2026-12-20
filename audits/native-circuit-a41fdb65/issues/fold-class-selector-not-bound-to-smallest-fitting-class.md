# Fold circuit accepts any fitting capacity class, while the spec requires the smallest one

**Severity**: Info
**Impact**: No consensus impact today. An aggregate does not attest which capacity class its block was proved in, and a prover may prove a small block in a larger class. The spec's "MUST be the smallest" rule is enforced neither in-circuit nor natively. The protection depends on the undocumented fact that no public input the fold consumes depends on the class.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/canonicity.rs:688-710` (`build_cyclic_ivc_canonicity_classed`, the class selector), `canonicity.rs:651-675` (`lab_selected_block_key`), `canonicity.rs:837-846` (per-class preprocessed pin); `prover/fold/specie-fold/src/fold_core.rs:715-727` (`class_index` from the caller's `load_class`); `node/consensus/ledger.hpp:103-109` (`block_capacity_class`); `docs/spec/specie-data-structures-spec.tex` `def:capclass`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#capacity-class-agreement` (children)
**Violates security property:** `security-properties.md#capacity-class-agreement/class-set-and-selection` (as worded: "the smallest fitting class is selected and bound in-circuit")
**In scope of audit?** Yes

## Description
`def:capclass` says: "The selected class MUST be the smallest $c\in\{128,256,512\}$ satisfying $c\ge L_{\mathrm{cap}}$. If no class fits, the block is invalid (`BlockClassInvalid`)."

The classed fold step does three things:
- It takes a one-hot selector over the three baked class wrappers: each `class_sel[i]` is boolean and `Σ class_sel = 1`.
- It verifies the block-wrapper proof under the selected class's verifier data.
- It pins that proof's preprocessed commitment to the selected class's canonical commitment.

Nothing relates the selector to the block's `L_cap`. A class-`c` block wrapper accepts any block with at most `c` signatures and at most `8c-1` real segments; class padding covers the remaining slots. A block whose smallest fitting class is 128 can therefore be proved and folded in class 256 or 512.

The node also does not check minimality. `block_capacity_class` returns the smallest fitting class, and that value is used only (a) as a reject when it is 0 and (b) as the `load_class` the node's own producer passes to the prover (`node_fold_client.hpp`, `node_producer_env.hpp:BlockSegParams`). The aggregate verifier never sees the class.

## Attack Scenario and Steps
No consensus-relevant attack exists today:
1. A prover folds a node-valid class-128 block with `load_class = 512`. This means padding to 4095 segments and selecting `class_sel = [0,0,1]`.
2. The aggregate verifies. Every public input the fold consumes from the class proof is computed in the block AIR from real operations and does not depend on the class:
   - roots
   - `PI_PAYLOAD_LEN` and `PI_BLOCK_LOAD`
   - parent fee triple
   - coinbase and matured leaves
   - execution and bridge-op digests
   - height and network limbs
   - base fee
   `PI_BLOCK_LOAD = max(nin, ceil(segs/8))` counts real segments only (`block_tx24.rs:3633-3664`).
3. The node accepts it as coverage. It would also accept the class-128 proof, so the verdicts agree.

**Attack Requirements and Assumptions:**
- Any prover. The only effect is a larger, slower proof for the same statement.
- The gap would become exploitable only if a future change exposed a class-dependent value through the aggregate, or let the node rely on the class. Examples are a per-class limit, a class-indexed fee, or a padding-dependent digest.

## Impact on Users
None today. The verdict on every block is the same on both sides: the block is invalid iff no class fits. The finding records a mismatch between spec and implementation, and a fragility: "minimal class" is a spec MUST that neither side enforces, and the security-properties tree assumed it was bound in-circuit.

## Technical Details / Code Analysis
`prover/fold/specie-fold/src/canonicity.rs:693-710`:
```rust
class_sel.extend((0..class_commons.len()).map(|_| builder.add_virtual_bool_target_safe()));
let chosen = lab_selected_block_key(&mut builder, &class_sel, &class_set.block_wrap_vds);
let p = builder.add_virtual_proof_with_pis(&class_commons[0]);
builder.verify_proof::<C>(&p, &chosen, &class_commons[0]);
class_blocks.resize(class_commons.len(), p);
...
let mut sel_sum = builder.zero();
for s in &class_sel { sel_sum = builder.add(sel_sum, s.target); }
builder.connect(sel_sum, one);
```
No further constraint involves `class_sel`, except muxing PIs out of `class_blocks` (all the same proof target) and the preprocessed-commitment pin (`canonicity.rs:837-846`). Neither one ties the selector to a segment or signature count.

`prover/fold/specie-fold/src/fold_core.rs:715-727`: `class_index` is the position of the caller-supplied `load_class` in `SIG_CLASSES`. `parse_block_body` rejects only when the block does not fit (`prove.rs:364-371`: `n_real > load_class || n_real_segs > max_segs`), never when a smaller class would fit.

Native (`node/consensus/ledger.hpp:103-109`):
```cpp
inline uint64_t block_capacity_class(uint64_t load) {
  for (uint64_t c : SIG_CLASSES)
    if (c >= load)
      return c;
  return 0;
}
```
The result is compared only against 0 in every verdict path (`node_context.cpp:2869, 3293`).

## Reproduction
None. A Rust test would confirm it: in `fold_core`, call `fold_stateless` on a coinbase-only block with `load_class = 256`, then check that `specie_verify_aggregate` returns 0 against the same node inputs that accept the class-128 aggregate.

## Recommendations
Choose one:
- Update `def:capclass` (and the security property) to say that any fitting class is acceptable for a proof, and that only "no class fits" is a validity condition. Add a code comment at the selector recording the invariant that no consumed PI may depend on the class.
- If minimality is wanted, constrain it in-circuit. For example, when class `i > 0` is selected, require `PI_BLOCK_LOAD`-style real counts with `max(nin, floor(s_real/8)+1) > SIG_CLASSES[i-1]`. This needs a real-segment count that includes matured coins, exposed from the block AIR.

## Validation Information
[This section is to be filled in only by the issue-validator agent]
