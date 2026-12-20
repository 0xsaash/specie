# Verus and CBMC agreement evidence for the node-linked release screen, the aggregate ABI and the C++ ledger is pinned to superseded sources, and no gate runs it or the full-block differentials

**Severity**: Info
**Impact**: No verdict disagreement is shown. Formal and differential evidence that the repository cites as tying the node, the Rust reference and the circuit together is stale or never run. A regression in the release screen, the aggregate public-input binding or the C++ fee and emission maths would get past every lane that runs, while the READMEs still report the old passing results.
**Validation Status**: Plausible
**Location**: `formal/verus/fold_screen/verify.sh:42-53`, `formal/verus/fold_screen/README.md:24-33`; `formal/verus/fold_abi/verify.sh:47-72`, `formal/verus/fold_abi/README.md:38`; `formal/verus/state_machine_econ/verify.sh:37`; `formal/verus/tx_wire/verify.sh` (pin on `hash.rs`); `formal/cbmc/verify.sh:39-54`, `formal/cbmc/README.md:1-12, 39-46`; `formal/verus/README.md:45, 73`; `RELEASING.md:66-75`; `ci/release_record.py:5-9`; `ci/test_map.txt` (`formal/ none`); `node/test/equivalence/full_block_diff/README.md`, `node/test/equivalence/diff_consensus/` (not referenced by any `ci/` script, CMake test or Makefile)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#mirror-and-reference-faithfulness/agreement-evidence-establishes-what-it-is-cited-for` (line 195)
**Violates security property:** `security-properties.md#mirror-and-reference-faithfulness/agreement-evidence-establishes-what-it-is-cited-for/agreement-evidence-is-current-and-gating` (line 198). This is a verification gap.
**In scope of audit?** Yes. The scope covers "components that claim to mirror one side (the Lean `formal/` model, ...)" and "the full-block C++/Rust/AIR differential harness and the diff_consensus harness, read to judge what agreement they do and do not establish".

## Description

Sub-property 198 asks that the formal, differential and conformance evidence cited for agreement be regenerated from the current source, run as a gate on consensus source changes on both the C++ and Rust sides, and fail rather than skip when a pin is stale. For three bodies of evidence, none of these holds.

1. **The Verus suites that cover production code the node links have stale source pins.** Each suite's `verify.sh` first checks a SHA-256 pin for every source file it binds to, and exits with an error if the pin has drifted. The current tree no longer matches the pins on the suites that cover code the node actually executes:

   | Suite | File | Pinned SHA-256 (prefix) | Current SHA-256 (prefix) | Role in production |
   | --- | --- | --- | --- | --- |
   | `fold_screen` | `prover/fold/specie-fold/src/screen.rs` | `4ab25e9e460c` | `b765ac663de8` | release accept screen the node calls at connect (`specie_accept_batch_release_stateless`) |
   | `fold_screen` | `prover/validity/src/bridge_verify.rs` | `574f7f43d96b` | `bb4104fde993` | release proof layout and wrapper verification |
   | `fold_abi` | `prover/fold/specie-fold/src/abi.rs` | `36fad622750a` | `ccfd0bfcf821` | `specie_verify_aggregate` PI binding, release ABI |
   | `fold_abi` | `prover/fold/specie-fold/src/canonicity.rs` | `29368fe71bbb` | `83f4ccb375a3` | aggregate PI offsets, the in-circuit network and history binding |
   | `state_machine_econ`, `tx_wire` | `prover/validity/src/hash.rs` | `e2bb1b786857` | `b26fee19a1d1` | commitment and amount-word hashing used by AIR and screen |

   Run today, these suites would stop at the binding step. Their READMEs still report the earlier results: `fold_screen/README.md:33` and `fold_abi/README.md:38` say "35 verified, 0 errors", and `formal/verus/README.md:45` gives the 755-verified total.

2. **The CBMC harnesses over the production C++ consensus maths have stale pins too.** `formal/cbmc/verify.sh:39-54` pins `node/consensus/ledger.hpp` (`3c170953615a…`, current `90d47e91b6f0…`) and `node/consensus/signing_domain.hpp` (`7496782a7aa8…`, current `8eba4b65b227…`). It then extracts 15 "verbatim" function bodies from `ledger.hpp`. `ledger.hpp` holds `validate_block`, which the connect path calls through `specie_ledger_check_block_view` (`node/src/chainstate/block_commit.cpp:126`), and the fee, emission, release-fee, load and capacity-class functions. `formal/cbmc/README.md:39-46` still reports "9/9 proofs verified".

3. **Nothing runs these suites or the full-block differentials.**
   - The Verus lane is optional by policy. `formal/verus/README.md:73` says it is "run on demand ... rather than as a per-PR CI gate". `RELEASING.md:68-75` lists `verus` as "Required: no", and says attaching it "never changes a release's `COMPLETE` / `INCOMPLETE` verdict". `ci/release_record.py:5-9` says the same.
   - CBMC is not mentioned by any `ci/` script, by `RELEASING.md`, or by the release record.
   - `node/test/equivalence/full_block_diff/` (the "Full-Block C++ <-> Rust/AIR Consensus Differential Harness") and `node/test/equivalence/diff_consensus/` are run only through their own `run.sh`. No `ci/` script, CMake `add_test`, `node/consensus` Makefile target or workflow refers to them. `formal/cbmc/README.md:4-7` nonetheless cites `diff_consensus` as the place where "Cross-language C++ <-> Rust equivalence is verified directly".
   - In `ci/test_map.txt`, changes under `formal/` route to `none`. Changes under `node/src/chainstate/` route only to unit suites. So neither a C++ connect-path change nor a change to the Rust release screen triggers any of the above.

The gated agreement evidence that does exist (`ci/conformance.sh`, the `consensus_differential` corpus and `check-differential` in `ci/prover-gate.sh:526-563`, the fold VK pin in the full tier) does not cover the properties these suites claim. Those properties are: the bijection and fail-closed shape of the batch release gate, the aggregate ABI's PI-binding model, UB freedom and the formulas of the C++ fee maths, and the full-block `validate_block` and `executionRoot`/`bridgeOpDigest` round-trips against the Rust side.

## Attack Scenario and Steps

There is no direct attack. The concern is the change-control path that the evidence is meant to close:
1. A maintainer edits `screen.rs` or `abi.rs` (for example, the order of the cheap checks before wrapper verification, or a PI offset in `verify_aggregate_impl`), or edits a fee function in `node/consensus/ledger.hpp`.
2. `ci/change.sh` routes the change to `prover-fast`, `circuit`, `fallback` or unit suites. None of them runs Verus, CBMC, `full_block_diff` or `diff_consensus`.
3. The release record can be `COMPLETE` without Verus. CBMC and the two differential harnesses are not part of it.
4. If the edit introduces a node/circuit or C++/Rust divergence that only those suites would have caught, it ships, and the READMEs keep reporting the earlier passing results.

**Attack Requirements and Assumptions:**
- No attacker capability is needed beyond the normal adversary exploiting whatever divergence slips through. The gap is in assurance, not in a check on the verdict path.

## Impact on Users

Nothing today. Users and auditors who read the recorded Verus/CBMC results and the "C++/Rust/AIR differential" harness as current, gated evidence of agreement are relying on evidence that describes superseded source and that no lane re-runs.

## Technical Details / Code Analysis

`formal/verus/fold_screen/verify.sh:42-53`:
```python
EXPECTED_SHAS = [
    ("screen.rs",        screen, "4ab25e9e460c1f7ccc8660e67fd18a6125e27d34cd5e4d38432e132fad091b30"),
    ("state_machine.rs", sm,     "afa64d4ca290792152ec904073d3b1eecf464177540116a127d2278b7786faea"),
    ("bridge_verify.rs", bv,     "574f7f43d96bdf2ad52a4f2c2b37284cb72a1af406f39cfff73f0175f52d2cd7"),
    ("tx_wire.rs",       tx,     "16a887256a736c9e5ef9b50fcef95a248eece262e4a435123cd623c56d8ff651"),
    ("registry_w24.rs",  reg,    "8af676e04448597e21f0bda33832b06d62e0eb34c7cbc0f7927197d8180c9521"),
]
for name, text, expected in EXPECTED_SHAS:
    actual = hashlib.sha256(text.encode()).hexdigest()
    if actual != expected:
        raise SystemExit(f"ERROR: {name} SHA-256 drifted: got {actual}, expected {expected}")
```
Current digests (from `sha256sum` on the archived tree): `screen.rs` `b765ac66…`, `bridge_verify.rs` `bb4104fd…`. Both differ from the pins.

`formal/verus/fold_abi/verify.sh:70-72` pins `canonicity.rs` `29368fe7…` and `abi.rs` `36fad622…`. Current: `83f4ccb3…` and `ccfd0bfc…`.

`formal/cbmc/verify.sh:39-54` pins `node/consensus/ledger.hpp` `3c170953…` and `node/consensus/signing_domain.hpp` `7496782a…`. Current: `90d47e91…` and `8eba4b65…`. Both are checked with `raise SystemExit` on mismatch.

`RELEASING.md:66-75` (lane table): `formal_audit | no` and `verus | no`. "Attaching them never changes a release's COMPLETE / INCOMPLETE verdict."

`ci/test_map.txt`: `formal/ none`; `node/src/chainstate/ unit:chainstate unit:node`; `prover/fold/ circuit`; `prover/validity/ cmd:prover-fast`.

A search of `ci/`, `node/test/CMakeLists.txt`, `node/consensus/Makefile`, the top-level `CMakeLists.txt` and `.github/` for `formal/verus`, `diff_tests`, `formal/cbmc`, `full_block_diff` and `diff_consensus` finds only `ci/README.md:25` (a how-to line for Verus) and the optional attachment in `ci/release_record.py`.

The pins on the unchanged suites (`base_fee`, `domain_and_order`, `xmss_wots`, `history_mmr` and others) still match, so the drift is confined to the files listed above. Those are the files that bear most directly on node/circuit agreement.

## Reproduction

Static. A short script compared every 64-hex SHA-256 pin in `formal/verus/*/verify.sh` and `formal/cbmc/verify.sh` with `sha256sum` of the named file in the archived tree. The mismatches above were confirmed by hand with `sha256sum`. To confirm dynamically (needs Verus and CBMC, which this container does not have): `VERUS=… bash formal/verus/fold_screen/verify.sh`, `VERUS=… bash formal/verus/fold_abi/verify.sh` and `CBMC=… bash formal/cbmc/verify.sh`. Each should stop at step 1 with "SHA-256 drifted". To confirm non-gating: `python3 ci/change_plan.py <base> --explain` for a commit that touches only `prover/fold/specie-fold/src/screen.rs` or `node/consensus/ledger.hpp` lists none of these lanes.

## Recommendations

- Re-run the affected suites against the current sources, update or extend the models where the production code changed, refresh the pins, and update the recorded results.
- Add a cheap required check, with no Verus or CBMC dependency, that fails when any pin in `formal/verus/*/verify.sh` or `formal/cbmc/verify.sh` no longer matches its source. Route `prover/fold/specie-fold/src/{screen,abi,canonicity}.rs`, `prover/validity/src/{hash,bridge_verify}.rs` and `node/consensus/ledger.hpp` to it in `ci/test_map.txt`. Then a stale proof fails loudly instead of being cited.
- Either register `full_block_diff` and `diff_consensus` (deterministic battery) as ctests in the gated tiers, or stop citing them as the cross-language equivalence evidence (`formal/cbmc/README.md:4-7`).
- In `RELEASING.md`, state which agreement claims rest only on optional lanes.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
