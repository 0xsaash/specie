# Vendored proof-system forks have no content pin, so their "every change is recorded" rule is not enforced and native-verifier edits move no pinned artifact

**Severity**: Info
**Impact**: An unrecorded edit to the vendored Plonky3 or plonky2_goldibear verifier code, especially to the native verifiers the node runs on untrusted aggregates, would pass every in-tree gate without a matching record. The records themselves have already drifted from the tree. No forged aggregate is possible today. This is a verification and enforcement gap.
**Validation Status**: Plausible
**Location**: `provenance/PROVENANCE.md:81-90`; `ci/vendor_integrity.sh` with `ci/consensus_pin_surface.txt`; `ci/node-gate.sh:126-129`; `ci/prover-gate.sh:5`; `prover/fold/vendor/PLONKY2-MODIFICATIONS.md:9`; `prover/validity/vendor/PLONKY3-MODIFICATIONS.md:11`; `prover/fold/vendor/PATCHES.md:87,96`; `prover/fold/vendor/VENDOR-README.md:9`; the trees `prover/validity/vendor/plonky3/`, `prover/validity/vendor/p3-uni-stark/`, `prover/fold/vendor/plonky2_goldibear/`
**Found by agent:** sub-property-auditor, batch = security-properties.md#vendored-proof-system-fork-integrity
**Violates security property:** `security-properties.md#vendored-proof-system-fork-integrity`
**In scope of audit?** Yes

## Description

The node claims that the vendored Plonky3 and plonky2_goldibear forks "differ from their upstream bases only by documented, soundness-reviewed changes". The repository supports that claim only with a process rule in two Markdown files:

- `PLONKY2-MODIFICATIONS.md:9`: "**Rule:** any change to a file under `prover/fold/vendor/plonky2_goldibear/` gets an entry here in the same commit, and a `// SPECIE LOCAL MODIFICATION ...` comment at the edit site".
- `PLONKY3-MODIFICATIONS.md:11`: "Every change to these two directories gets an entry here in the same commit, and a `// SPECIE LOCAL MODIFICATION ...` comment where the code changed."

Nothing in the tree enforces the rule or records what the vendored files contain:

1. **No content pin.** The repository pins other vendored code by git blob hash. The four C/C++ third-party trees use `provenance/PROVENANCE-third-party.tsv`, and Bitcoin Core uses `PROVENANCE-bitcoin-shell.tsv`. `ci/node-gate.sh:127-129` checks both. Consensus headers, conformance vectors and fold VKs are pinned by `ci/vendor_integrity.sh`, which reads its list from `ci/consensus_pin_surface.txt`. The proof-system forks are in neither set. `PROVENANCE.md:81-82` lists them as "Cargo-pinned". They are not. Every `p3-*` and `plonky2*` crate in `prover/fold/Cargo.lock` and `prover/validity/Cargo.lock` is a `path` dependency with no `source` and no checksum (I checked this), so Cargo pins nothing. `ci/prover-gate.sh:5` still says "Plonky3 is a pinned cargo git dependency that cargo fetches", which is no longer true.
2. **No CI search covers them.** A search of `ci/`, `cmake/` and `CMakeLists.txt` for the vendor paths, `LOCAL MODIFICATION` or the `*-MODIFICATIONS.md` names finds only mutation-test path lists (`ci/mutants_lib.py`) and a release-profile scope test. None compares the trees against a recorded state, against their marker set or against the base.
3. **Native-verifier edits move no pinned artifact.** An edit to the in-circuit verifier gadgets changes the fold circuit, which moves the pinned fold VK hash (`conformance/*/fold_vk.*`, pinned by `vendor_integrity.sh`), so that kind of edit is caught indirectly. An edit to native verification code changes no VK, KAT input or conformance vector. That code is `plonky2/src/plonk/verifier.rs`, `plonk/validate_shape.rs`, `fri/verifier.rs`, `fri/validate_shape.rs` and `recursion/cyclic_recursion.rs::check_cyclic_proof_verifier_data` in plonky2, plus `fri/src/verifier.rs`, `two_adic_pcs.rs::verify`, `merkle-tree/src/mmcs.rs::verify_batch` and `p3-uni-stark/src/verifier.rs` in Plonky3. The node relies on the plonky2 functions to accept untrusted aggregates. The aggregate KATs (`conformance/regtest/aggregate_kats/vectors.json`) carry six mutation cases and one byte flip. An edit that drops a single shape or query check would usually still pass them.
4. **The records have already drifted from the tree.** I found these mismatches in this run. They are not in the already-filed `plonky2-recursion-core-edits-recorded-as-type-instances`:
   - `VENDOR-README.md:9` names the only local delta against the upstream clone as "`plonky2/Cargo.toml`'s `specie-prover` path made relative". `PATCHES.md:87` lists "the `specie-prover` path dependency" in `plonky2/Cargo.toml`. That manifest has no `specie-prover` dependency. `specie-prover` appears only in `prover/fold/specie-fold/Cargo.toml`.
   - `PATCHES.md:96` says "The Goldilocks/BabyBear recursion paths are unmodified upstream logic; only the KoalaBear path is ours." Two edits contradict it. PLONKY2-MODIFICATIONS #7 changes the field-generic `assert_canonical_bits` in `gadgets/range_check.rs`, which runs for every field. #10 edits field-generic `plonk/vars.rs`, `gadgets/select.rs` and `gadgets/arithmetic_extension.rs`.
   - `prover/validity/vendor/plonky3/fri/tests/fri.rs:137` carries a Specie edit (the GHSA-f69f multi-height negative). It is in neither `PATCHES.md` nor `PLONKY3-MODIFICATIONS.md`.

The rule was evidently not applied to every change (point 4 and the earlier filing). No mechanism detects a change it misses. So "differs only by documented, reviewed changes" cannot be established or maintained from the repository, even once a pristine base is available, without a fresh full diff each time.

## Attack Scenario and Steps

There is no external attack on the current tree. The risk is the "minimal malicious or mistaken patch" path:

1. A commit edits `plonky2/src/fri/verifier.rs::verify_fri_proof`, for example removing the `num_query_rounds == query_round_proofs.len()` check, or making `fri_verify_proof_of_work` compare against a smaller bound. Alternatively it edits `p3-uni-stark/src/verifier.rs` or `plonky3/fri/src/verifier.rs`. It adds no `PLONKY*-MODIFICATIONS.md` entry and no marker.
2. The fold circuit is unchanged, so the fold VK hash, `ci/vendor_pin.manifest`, conformance vectors and aggregate KATs all stay green. `verify_provenance.py` does not cover the trees. Nothing compares the trees with the records.
3. Nodes built from that commit accept aggregates that the unweakened verifier would reject. The plonky2 native verifier is the node's acceptance check for P2P and stored aggregates, so a weakened check there lets a false aggregate be accepted, relayed and served.

**Attack Requirements and Assumptions:**
- An unreviewed or mistaken change lands in the vendored tree. This is a supply-chain and maintenance risk, not a remote attack.
- It is realistic because the tree already contains changes the records do not describe (point 4, and the recursion-core mismatch filed earlier), and because the pinning the project uses for its other vendored code was not extended to these trees.

## Impact on Users

None today. The issue weakens the evidence behind a sub-property that every proof layer depends on. A reviewer cannot tell from the repository whether the vendored verifiers equal "upstream plus the listed patches". A future regression in native verification code would not be flagged by any gate that exists today.

## Technical Details / Code Analysis

`provenance/PROVENANCE.md:81-90`:

```
| `prover/validity/vendor/plonky3/`, `p3-uni-stark/` | Cargo-pinned | STARK proving components, with local patches listed in [PATCHES.md](...) | ... |
| `prover/fold/vendor/plonky2_goldibear/` | Cargo-pinned | Recursive proving, with local patches listed in [PATCHES.md](...) | ... |

The four C/C++ third-party trees (`blake3`, `libevent`, `secp256k1`, `utf8proc`) are pinned by blob hash in [PROVENANCE-third-party.tsv](PROVENANCE-third-party.tsv) and checked in `ci/node-gate.sh`:
...
Rust dependency revisions are recorded in the component Cargo manifests and lockfiles.
```

`ci/vendor_integrity.sh:17-31` (the pinned set: consensus headers from `ci/consensus_pin_surface.txt`, conformance JSON, fold VKs and aggregate KATs only):

```bash
vendored_files() {
  grep -vE '^[[:space:]]*(#|$)' "$SURFACE"
  for f in "$REPO_ROOT"/conformance/*.json "$REPO_ROOT"/conformance/VERSION; do
  ...
    for f in "$REPO_ROOT"/conformance/"$net"/fold_vk.json "$REPO_ROOT"/conformance/"$net"/fold_vk.bin; do
  ...
    for f in "$REPO_ROOT"/conformance/"$net"/aggregate_kats/*; do
```

`ci/consensus_pin_surface.txt` lists only `node/consensus/*.hpp` (and `node/consensus/vendor/picosha2.h`).

`ci/prover-gate.sh:5`:

```bash
# Plonky3 is a pinned cargo git dependency that cargo fetches.
```

Lockfile check (both lockfiles): every `p3-*`, `plonky2`, `plonky2_field`, `plonky2_maybe_rayon` and `plonky2_util` package has no `source =` line, so all are path dependencies on the in-tree directories.

`prover/fold/vendor/PATCHES.md:87,96`:

```
| `plonky2/Cargo.toml` | dependency and path adjustments, including the `specie-prover` path dependency | — | — |
...
- The Goldilocks/BabyBear recursion paths are unmodified upstream logic; only the KoalaBear path is ours.
```

`prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/range_check.rs:44-66` (field-generic; the #7 sign change applies to every `RichField`):

```rust
    pub fn assert_canonical_bits(&mut self, bits: &[BoolTarget]) {
        assert!(bits.len() <= F::EXP0);
        if bits.len() <= F::EXP1 {
            return;
        }
        ...
        // SPECIE LOCAL MODIFICATION (see PLONKY2-MODIFICATIONS.md #7).
        let hi_bits_sum_minus_exp0_plus_exp1 =
            self.add_const(hi_bits_sum, -F::from_canonical_usize(F::EXP0 - F::EXP1));
```

`prover/validity/vendor/plonky3/fri/tests/fri.rs:135-137` (an edit recorded nowhere):

```rust
#[test]
fn test_fri_ldt() {
    // Single-height LDT verifies cleanly; multi-height LDT is rejected below (GHSA-f69f-5fx9-w9r9).
```

## Reproduction

Static. Everything above can be checked with `grep` and by reading the listed files. No toolchain is in this container. Two tests would settle the enforcement point:
1. Copy the tree. Delete the `params.config.num_query_rounds == proof.query_round_proofs.len()` `ensure!` in `plonky2_goldibear/plonky2/src/fri/verifier.rs`, with no record entry. Run `ci/node-gate.sh` and `ci/prover-gate.sh` (fast and full tiers). If every gate passes, the gap is confirmed.
2. Run the same test against `prover/validity/vendor/plonky3/fri/src/verifier.rs`, removing the `index >= config.blowup()` terminal check.

## Recommendations

- Add the three vendored trees to a blob-hash manifest checked by CI, either `provenance/PROVENANCE-*.tsv` with `verify_provenance.py` or `ci/vendor_pin.manifest`. Any edit then needs a manifest update in the same commit, and the manifest update can be required to come with a `*-MODIFICATIONS.md` entry.
- Better: check in, or fetch in CI by pinned hash, the pristine Telos Plonky3 @ `cf7bd91` and plonky2_goldibear @ `3244adf7`. Generate the divergence mechanically (`diff -r`) and require every hunk to map to a numbered entry or an explicit cosmetic waiver.
- Fix the stale statements: "Cargo-pinned" in `PROVENANCE.md`, `ci/prover-gate.sh:5`, the `specie-prover` path claims in `VENDOR-README.md`/`PATCHES.md`, and the "Goldilocks/BabyBear paths are unmodified" note. Record the `fri/tests/fri.rs` edit.
- Add negative tests that target the native verifiers (plonky2 `verify`, p3 FRI/PCS/MMCS) one check at a time, so a removed native check fails a gate even when no VK moves.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
