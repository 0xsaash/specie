# Upstream advisory record names no source, cutoff or scope, and the plonky2 lookup advisory's "not reachable" verdict rests on a no-lookup-table invariant nothing asserts

**Severity**: Info
**Impact**: Verification gap only. No in-tree evidence shows a missed advisory, and the six recorded dispositions hold in code today. But nothing would detect an advisory published after the list was written, or one against the Telos forks or plonky2 that was never considered. A later circuit that registers a lookup table would silently reopen GHSA-hj49 (lookup zero-padding forgery) in the fold or release verifier.
**Validation Status**: Plausible
**Location**: `prover/validity/vendor/PATCHES.md:48-57` (the only advisory record); `prover/fold/vendor/PATCHES.md`, `PLONKY2-MODIFICATIONS.md`, `VENDOR-README.md` (no advisory section); `prover/fold/specie-fold/src/gate_serializer.rs:20,60` (`LookupTableGate` decodable); `prover/fold/specie-fold/src/sample_cache.rs:169` (the only `luts.is_empty()` check, in a dev cache); `plonky2/src/plonk/vanishing_poly.rs:30-45` (lookup argument, zero padding retained); pinned artifacts `conformance/{mainnet,regtest}/fold_vk.bin`, `docs/spec/verifier-profile/release-common.bin`
**Found by agent:** sub-property-auditor, batch = security-properties.md#vendored-proof-system-fork-integrity/upstream-advisory-coverage
**Violates security property:** `security-properties.md#vendored-proof-system-fork-integrity/upstream-advisory-coverage` ("each published advisory against Plonky3 or plonky2 is patched or genuinely unreachable in the production configuration"). This is a gap in the evidence, not a known violation.
**In scope of audit?** Yes

## Description

The sub-property needs two things: a complete list of published advisories against Plonky3 and plonky2 (and the Telos forks the bases come from), and a correct disposition for each.

The only advisory record in the tree is the six-row table in `prover/validity/vendor/PATCHES.md:48-57`: GHSA-m23j, GHSA-3g92, GHSA-hj49 (plonky2), GHSA-vrmm, GHSA-f69f and GHSA-vj64. I re-checked each disposition against the code (native and in-circuit; see Technical Details), and all six hold.

Completeness cannot be shown from the tree:

1. The table records no source, query date or cutoff. Nothing says which repositories were searched (Plonky3/Plonky3, 0xPolygonZero/plonky2, telosnetwork/plonky3, telosnetwork/plonky2_goldibear), or whether an advisory published after the table was written has been reviewed. No CI script or gate refers to advisories. A grep of `ci/`, `docs/` and every `*.md`, `*.py`, `*.sh` and `*.toml` file outside `third_party` finds only this table.
2. The plonky2 fork, which is the soundness-critical recursion stack (`prover/fold/vendor/PATCHES.md:7-10`), has no advisory section of its own. Its single advisory (GHSA-hj49) is recorded in the Plonky3 fork's file.
3. The operator's `ADVISORIES.md` and the upstream bases are not in the container (`TARGET.md`, "Not fetched"; `targets/upstream/` does not exist).

One recorded disposition, GHSA-hj49 "Not reachable in Specie's baked circuits", depends on a configuration invariant that nothing enforces. The vendored lookup argument still uses zero padding (`PATCHES.md:54`), and `SpecieGateSerializer` still decodes `LookupGate`/`LookupTableGate`. Unreachability therefore depends on every pinned common data having `luts` empty. That holds today. A byte scan of the pinned artifacts finds `num_lookup_polys = num_lookup_selectors = luts.len() = 0` in `release-common.bin` (10 gates) and in both fold VKs (16 gates). See Reproduction. But no build-time, startup or test check asserts it for the production circuits or the pinned artifacts. The only `!data.common.luts.is_empty()` check is in the dev sample cache loader (`sample_cache.rs:169`). This is the listed failure mode "Advisory disposition 'not reachable' relying on a configuration invariant (no lookup tables, …) that a production path violates": no production path violates it now, and nothing would stop one from doing so.

## Attack Scenario and Steps

No attack exists in the current tree. Two ways the gap could become one:

1. Unreviewed advisory. Upstream publishes a soundness advisory against FRI, MMCS, the challenger or the recursive verifier after the table was written. It affects a primitive Specie still runs (for example the in-circuit FRI replay in `specie-fold/src/wrap.rs`, or plonky2's `recursion/`). No in-tree mechanism notices it, so the vendored verifier keeps accepting the forgery class.
2. Lookup regression. A future fold or release circuit gains a lookup table, either directly or through a library gadget. Its VK is regenerated and re-pinned (the pin only checks the new digest). The GHSA-hj49 zero-padding weakness then sits in the production verifier. The "not reachable" record still stands and no gate fails.

**Attack Requirements and Assumptions:**
- Scenario 1 needs an advisory that exists upstream and applies to the vendored code. I cannot check either from inside the container.
- Scenario 2 needs a developer change. The attacker is then any prover who exploits the reopened advisory.

## Impact on Users

None today. The risk is assurance decay. The sub-property "every published advisory is patched or unreachable" is not checkable from the tree, and one of its unreachability claims is not protected against regression.

## Technical Details / Code Analysis

Disposition check (all hold):

- GHSA-m23j (missing per-query openings). Native: `plonky3/fri/src/verifier.rs:35-40` requires `query_proofs.len() == num_queries` and every query to have `commit_phase_openings.len() == rounds`, and `zip_eq` pairs them (l.71-74). `two_adic_pcs.rs:385-397` requires `input_proof.len() == rounds.len()` and per-batch matrix counts. In-circuit: `wrap.rs:218-222` asserts the query count equals `fri_params()`. The loop at l.379 and the per-round loop at l.520 are fixed when the circuit is built, and the class VK is pinned, so a proof of another shape cannot satisfy the pinned circuit.
- GHSA-f69f (mixed-height roll-in). Native: `fri/src/verifier.rs:110-112` requires `reduced_openings.len() == 1 && reduced_openings[0].0 == log_max_height`, and l.148 requires the iterator to be exhausted. `specie-fold/src/native.rs:252-255` makes the same assertion for witness generation. In-circuit: `wrap.rs:516-524` inserts a reduced opening only at `trace_log_height`.
- GHSA-vrmm (batching challenge drawn before the claimed values are bound). Native: `two_adic_pcs.rs:401-413` observes every opened value before `alpha`. In-circuit: `wrap.rs:287-297` does the same before `pcs_alpha_b`.
- GHSA-3g92 (variable-length sponge input). `p3-uni-stark/src/verifier.rs:122-132` checks widths against the AIR, `two_adic_pcs.rs:393-395` checks each claimed point width against the opened row, and `merkle-tree/src/mmcs.rs:125-130` checks opened widths against the dimensions. In-circuit row lengths come from the circuit.
- GHSA-vj64 (`MultiField32Challenger`). The only challenger in `prover/validity/src`, `prover/fold/specie-fold/src` and the vendored plonky2 is `DuplexChallenger<_, _, 16, 8>` (`config.rs:60,159`). No production crate instantiates `MultiField32Challenger`, `SerializingChallenger` or `HashChallenger`.
- GHSA-hj49 (plonky2 lookup zero padding). No production builder calls `add_lookup_table*`. The only callers in the vendored plonky2 are in `recursion/recursive_verifier.rs` under `#[cfg(test)]` (l.209). The pinned commons have `luts.len() == 0` (Reproduction). Nothing enforces this.

## Reproduction

`audits/aggregate-soundness/poc/advisory-dispositions-unanchored-and-lookup-unreachability-unasserted/`: `find_lookup_counts.py` locates the `num_partial_products | num_lookup_polys | num_lookup_selectors | luts.len() | gates.len()` tail in each pinned common data. The output is in `output.txt`. This is a static byte scan, not the real decoder. To confirm the regression risk, add a one-entry lookup table to a production builder and re-bake. Every existing gate passes, and no test names lookups.

## Recommendations

- Add an advisory ledger next to the patch inventories. It should record, for each of Plonky3, plonky2 and the two Telos forks, the query source, the cutoff date and every advisory considered, with its disposition. Re-check it in the release gate against a fetched advisory export.
- Assert `common.luts.is_empty()` (and zero lookup polys and selectors) on every production circuit at bake time, and on the pinned fold VK and `release-common.bin` at load or startup. Alternatively, remove `LookupGate`/`LookupTableGate` from `SpecieGateSerializer`, or patch the zero padding.
- Copy the GHSA-hj49 row into the plonky2 fork's own `PATCHES.md`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
