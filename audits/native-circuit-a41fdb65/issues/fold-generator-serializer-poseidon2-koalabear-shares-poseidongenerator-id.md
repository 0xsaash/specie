# Fold cache generator tags are resolved by id string, and the KoalaBear Poseidon2 generator shares the id "PoseidonGenerator" with three other generators

**Severity**: Info
**Impact**: Nothing breaks today. The fold's cached prover data maps each witness generator to the right type only because exactly one generator with id "PoseidonGenerator" is in the fold's serializer list. If a second one is added (or the list is reordered with one), every cached recursion-Poseidon2 generator would decode as the wrong type. Every fold proof from that cache would then fail to verify, so node-valid blocks would get no proof until an operator deletes the cache.
**Validation Status**: Plausible
**Location**: `prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/poseidon2_koalabear.rs:568-570` (`Poseidon2KoalaBearGenerator::id`); `prover/fold/vendor/plonky2_goldibear/plonky2/src/util/serialization/generator_serialization.rs:58-73` (`get_generator_tag_impl!`); `prover/fold/specie-fold/src/fold_cache.rs:359-400` (fold generator serializer)
**Found by agent:** sub-property-auditor, batch = Arithmetic and encoding agreement / Hash-primitive agreement / Recursion-field Poseidon2 agreement (+ hash-injectivity children)
**Violates security property:** `security-properties.md#arithmetic-and-encoding-agreement/hash-primitive-agreement/recursion-field-poseidon2-agreement` (the recursion layer's Poseidon2 gate must compute the designated permutation on the proving path the node depends on for coverage). This is a completeness-side fragility.
**In scope of audit?** Yes. Vendored proof-system code that decides which constraints and witnesses a consensus circuit uses is in scope, and so is a completeness gap where a node-valid block cannot be proven.

## Description
`get_generator_tag_impl!` gives each generator a serialization tag. It walks the serializer's type list and takes the index of the first type whose `id()` string equals the generator's `id()`. On decode, `read_generator_impl!` maps that index back to the type at that position.

Four vendored generators return the same id, `"PoseidonGenerator"`:
- `gates/poseidon_goldilocks.rs:447`
- `gates/poseidon2_babybear.rs:562`
- `gates/poseidon2_risc0_babybear.rs:503`
- `gates/poseidon2_koalabear.rs:569` (the one the fold uses)

Today the fold's bespoke serializer (`fold_cache.rs:366-372`, and the matching read list) contains only `Poseidon2KoalaBearGenerator<F, D>` among these four, so the mapping is unambiguous. The fold's correctness therefore rests on a list-membership invariant that nothing documents or checks. The `fold_cache.rs` header says a bad prover key "yields non-verifying proofs, never a false accept". That is true. But the cache is accepted on the verifier-key sha256 alone, so a cache whose prover key decodes the wrong Poseidon generator would be accepted, and every proof made from it would fail.

## Attack Scenario and Steps
No adversary is involved, and nothing triggers this today. It is a latent maintenance hazard:
1. A developer adds `PoseidonGenerator<F, D>` (Goldilocks) or a BabyBear Poseidon2 generator to the fold's generator list ahead of `Poseidon2KoalaBearGenerator`, for example while experimenting with another hash config.
2. Baking the cache serializes every KoalaBear Poseidon2 generator under the earlier type's tag.
3. Loading the cache decodes them as the other generator type, which reads different wire layouts and computes another permutation. Witness generation produces wrong round wires.
4. The verifier-key digest still matches the pinned `fold_vk_sha256`, so the cache is accepted. Every fold proof fails verification, and coverage stops until the cache directory is deleted by hand.

**Attack Requirements and Assumptions:**
- This needs a code change to the serializer list. A block producer, relayer or prover cannot cause it from outside.

## Impact on Users
None today. If triggered, this is a completeness failure: no fold proof verifies, so node-valid blocks get no coverage. It is not a soundness failure.

## Technical Details / Code Analysis
`generator_serialization.rs:58-63`:
```rust
macro_rules! get_generator_tag_impl {
    ($generator:expr, $($generator_types:ty),+) => {{
        let mut i = 0..;
        $(if let (tag, true) = (i.next().unwrap(), $generator.0.id() == $crate::iop::generator::SimpleGenerator::<F, D, NUM_HASH_OUT_ELTS>::id(&<$generator_types>::default())) {
            Ok(tag)
        } else)*
```
`poseidon2_koalabear.rs:565-570`:
```rust
impl<...> SimpleGenerator<F, D, NUM_HASH_OUT_ELTS> for Poseidon2KoalaBearGenerator<F, D> {
    fn id(&self) -> String {
        "PoseidonGenerator".to_string()
    }
```
The fold list (`fold_cache.rs:366-372`) contains `Poseidon2KoalaBearGenerator<F, D>`, and no other generator in it has the id `"PoseidonGenerator"`.

## Reproduction
None (static reading; no toolchain). To confirm: add `PoseidonGenerator<F, D>` before `Poseidon2KoalaBearGenerator` in both fold serializer lists, bake a dev-FRI cache, reload it, prove one fold step, and observe that verification fails while the cache load still succeeds.

## Recommendations
Give `Poseidon2KoalaBearGenerator` a unique id, for example `"Poseidon2KoalaBearGenerator"`, and rebake the cache. Alternatively, add a unit test that asserts all generator ids in the fold serializer list are distinct, and bind a digest of the prover-key generator tags into the cache integrity check.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
