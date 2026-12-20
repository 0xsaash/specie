# C++ node domain tags are hand-written literals that the domain-tag registry lint never compares, so node and circuit agree on them only by coincidence

**Severity**: Info
**Impact**: If a C++ node tag drifts, the node and the circuit hash different preimages for the same object, and no registry check catches it. Today every value and position agrees.
**Validation Status**: Plausible
**Location**: `docs/spec/tools/check_domain_tags.py:17-18, 47-64`; C++ tag literals in `node/src/tx/transaction.cpp:40`, `node/consensus/wots.hpp:31-33`, `node/consensus/poseidon2_w24.hpp:162,181-182,247-248`, `node/consensus/xmss_w24.hpp:44`, `node/consensus/registry_tree.hpp:22-23,237`, `node/consensus/nullifier_tree.hpp:22`, `node/consensus/history_w24.hpp:15-17`; Rust owners in `prover/validity/src/{digest_w24,wots_w24,xmss_w24,hash,registry_w24,bridge_register,nullifier_w24,header,exec_root}.rs`, `prover/fold/specie-fold/src/vk.rs`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#network-and-fork-domain-separation-agreement` (children: network binding, per-network parameters, domain tags; plus `#completeness-every-node-accepted-block-is-provable/witness-bundle-construction-completeness`)
**Violates security property:** `security-properties.md#network-and-fork-domain-separation-agreement/domain-tag-agreement` (verification gap only: the "same registry" half of the claim does not hold for the node side, although the values do agree)
**In scope of audit?** Yes. It is a node/circuit agreement mechanism for consensus hash preimages, and `docs/spec` is in scope as a component that claims to mirror the code. Severity is Info because no value or position currently differs.

## Description
The spec's domain-tag registry (`specie-data-structures-spec.tex`, `\label{sec:domainsep}`) calls itself authoritative and says "Use sites name the tag; values are not restated." `docs/spec/tools/check_domain_tags.py` enforces this mechanically, but only against Rust. Its production arm scans `prover/validity/src` and `prover/fold/specie-fold/src` for `pub const DOM_*: u32`:

```python
# docs/spec/tools/check_domain_tags.py:17-18
RUST_DIRS = ("prover/validity/src", "prover/fold/specie-fold/src")
```

The circuit side is single-sourced. Every AIR or fold use site imports the Rust `DOM_*` constant; a search of `prover/fold/specie-fold/src` and `prover/validity/src/air` for 0x4…/0x5… tag literals found none outside `const DOM_*` definitions. So the Rust half of the registry is genuinely enforced.

The node side is not. Tags come from three kinds of source:
- **Generated from the Rust-sourced conformance JSON** (`conformance/consensus_constants.json` → `node/src/consensus/consensus_constants.h`): `POW_DOM`, `POW_DOM_OUTER`, `DOM_LAST_OUTPUT`, `DOM_BRIDGE_MINT`, `DOM_HIST_*`, `DOM_VK_COMMIT`, `DOM_BURN_BATCH`. These are anchored.
- **Hand-written literals, not tied to the generated header or the registry:**
  - `DOM_DIGEST` (`transaction.cpp:40` and again in `wots.hpp:33`)
  - `DOM_CHAIN`/`DOM_PK` (`wots.hpp:31-32` and again as `DOM_CHAIN_W24`/`DOM_PK_W24` in `poseidon2_w24.hpp:247-248`)
  - `DOM_TREE` (`xmss_w24.hpp:44`)
  - `DOM_NULLIFIER` (`nullifier_tree.hpp:22` and again in `poseidon2_w24.hpp:162`)
  - `DOM_BRIDGE_SALT_W24` (`poseidon2_w24.hpp:181`)
  - `DOM_REGISTRY`/`DOM_CHAIN_ID` (`registry_tree.hpp:22-23`)
  - `DOM_BRIDGE_ROOT` (`registry_tree.hpp:237`)
  - a second copy of `DOM_HIST_*` (`history_w24.hpp:15-17`)
- **One static_assert tie:** only `DOM_LAST_OUTPUT` in `transaction.cpp:42` is tied to the generated value.

I compared every one of these by hand with the registry and the Rust owners. All values are equal. The positions I checked are also equal:
- limb 0 of the tweak/tag Word for WOTS, XMSS, nullifier key, bridge salt, registry aux and `chain_id` seed;
- the `h2(h2(reg,null), dom)` placement for `bridgeRoot`;
- Word0 limb 0 for the digest and PoW.

So nothing disagrees today. The agreement rests on two things:
1. The hand copies happen to match.
2. The C++ reference KAT checks (`node/test/consensus/reference/check_{wots,xmss_kats,nullifier_kats,registry_kats,registration_kats,history_kats,bridge_release_kats}.cpp`, `header_kat_tests.cpp`, `transaction_tests.cpp`) reproduce Rust-generated outputs. These catch drift only for the preimage shapes the vectors exercise, and only when the test suite runs. They are not a registry check.

A related registry inconsistency: the lint lists `DOM_BRIDGE_COIN` in `NOT_IN_THIS_REGISTRY` as "retired from consensus; kept to build the pre-fix form in a negative test". Yet the production block AIR still emits a permutation site over `[oo, DOM_BRIDGE_COIN, 0…]` in its non-compact layout (`prover/validity/src/air/block_tx24.rs:3781-3786`, trace side `2891-2893`). The output (`_rc`) is discarded, so the site constrains nothing consensus-relevant. The tag is therefore not "only in a negative test", although its value cannot cause a node/circuit disagreement.

## Attack Scenario and Steps
There is no attacker-driven path today. The concrete failure is a maintenance one:
1. A future edit changes or re-points one of the hand-written C++ literals (for example, it merges `wots.hpp`'s `DOM_DIGEST` into a new header, or adds a tag while copying a neighbour's value). Alternatively, a registry row is changed and the Rust owner updated, but a C++ copy is not.
2. `check_domain_tags.py` passes, because it never reads C++.
3. If no KAT vector exercises the affected preimage (for example, a new tag), the node computes a different digest, nullifier key, `chain_id` or `bridgeRoot` than the circuit for every affected object.
4. The result is a node/circuit disagreement on every block that contains the object. Either the node rejects blocks the circuit proves, or a node-valid block cannot be proven.

**Attack Requirements and Assumptions:**
- No external attacker is needed. The precondition is a source change that only one side picks up.
- It is unrealistic today, because all values match and many shapes are KAT-pinned.

## Impact on Users
None at present. If the precondition occurred, the impact would be a network-wide disagreement: either liveness loss (valid blocks unprovable) or rejected proofs, depending on which side drifted.

## Technical Details / Code Analysis
Registry (spec, normative): `DOM_DIGEST 0x53505458`, `DOM_CHAIN 0x574F4348`, `DOM_PK 0x574F504B`, `DOM_TREE 0x584D5353`, `DOM_NULLIFIER 0x4E554C4C`, `DOM_BRIDGE_SALT 0x42534C54`, `DOM_REGISTRY 0x52454749`, `DOM_CHAIN_ID 0x43484944`, `DOM_BRIDGE_ROOT 0x42524F54`, `DOM_HIST_* 0x484C4546/0x484E4F44/0x48424147`.

The C++ hand copies (e.g. `node/consensus/registry_tree.hpp:237-245`):
```cpp
static const uint32_t DOM_BRIDGE_ROOT = 0x42524F54u;
static inline W12 bridge_root(const W12& registry_root, const W12& nullifier_root, const W12& bridge_op_digest) {
  W12 dom = W12ZERO;
  dom[0] = DOM_BRIDGE_ROOT;
  W12 state = h2(h2(registry_root, nullifier_root), dom);
  return h2(state, bridge_op_digest);
}
```
These match `prover/validity/src/hash.rs:59-76`. None is read by `check_domain_tags.py:production_tags()`, which only walks `RUST_DIRS`.

## Reproduction
None (no toolchain here). To confirm statically, run a fault-injection variant of the lint:
1. Change `node/consensus/registry_tree.hpp:237` to `0x42524F55u` in a scratch copy.
2. Run `python3 docs/spec/tools/check_domain_tags.py`. It still reports agreement, which shows the C++ side is unchecked.
3. Then run `check_registry_kats`. It fails only if a vector exercises `bridge_root`.

## Recommendations
- Extend `check_domain_tags.py` with a C++ arm that scans `node/consensus/` and `node/src/` for `DOM_*` constants, including the `_W24` suffix, and compares them with the registry.
- Better, generate all node tags into `consensus_constants.h` from the same Rust-sourced JSON and replace the hand literals and duplicates with references, adding `static_assert`s where a local alias is kept.
- Correct the `DOM_BRIDGE_COIN` disposition: either drop the dead permutation site from the production layout, or describe the tag as "used in a non-binding permutation site" rather than "negative test only".

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
