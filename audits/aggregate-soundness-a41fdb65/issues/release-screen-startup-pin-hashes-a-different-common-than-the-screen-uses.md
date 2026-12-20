# The release-screen startup pin check hashes a circuit-built common, while the screen verifies under the embedded release-common.bin bytes

**Severity**: Info
**Impact**: Nothing checks at run time that the common data the release accept screen actually verifies proofs under (the `release-common.bin` bytes compiled into the fold library) is the pinned common. That identity holds only through a configure-time check on the source tree, so a fold library whose embedded bytes differ from its own circuit-built common (a `SPECIE_FOLD_PREBUILT` library, or a rebake that refreshes one copy but not the other) passes the startup check and screens releases under unpinned FRI and public-input parameters.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/pipeline.rs:1115-1151` (`build_canonical_batch_burn_common`, `canonical_batch_burn_common`); `prover/fold/specie-fold/src/abi.rs:731-733` (screen entry), `:756-790` (`specie_fold_release_profile_pin`); `node/src/consensus/fold/release_verifier_fold.cpp:73-83` (`CheckReleaseProfilePin`); `node/src/node/init.cpp:427-440`; `cmake/GeneratedHeaders.cmake:80-101`; `cmake/gen_release_profile_pin.py`; `cmake/Rust.cmake` (`SPECIE_FOLD_PREBUILT`)
**Found by agent:** sub-property-auditor, batch = security-properties.md#verifier-input-handling/external-aggregate-verifier-binding/release-screen-and-release-verifier
**Violates security property:** `security-properties.md#verifier-input-handling/external-aggregate-verifier-binding/release-screen-and-release-verifier` (also `.../check-use-identity-across-copies/key-instance-identity`)
**In scope of audit?** Yes. The release screen is one of the untrusted-proof verifiers that the property paragraph names, and it must run "under pinned keys, pinned parameters".

## Description

In production FRI mode, the release accept screen takes its `CommonCircuitData` from the bytes embedded in the library:

- `specie_accept_batch_release_stateless` calls `crate::pipeline::canonical_batch_burn_common()` (`abi.rs:732`).
- When `active_fri_mode() == 0`, that function deserializes `include_bytes!("../../../../docs/spec/verifier-profile/release-common.bin")` (`pipeline.rs:1130-1145`).
- The screen then passes that common to `verify_batch_burn_wrap` and `deserialize_wrap_proof`. Those calls fix the FRI configuration, the degree, the gate set and `num_public_inputs`, i.e. everything except the supplied verifier-only data, which is bound by its commitment.

The node's startup pin check verifies a different instance:

- `init.cpp:433-439` calls `CheckReleaseProfilePin`, which calls `specie_fold_release_profile_pin`.
- That export builds the common again from the circuit (`build_canonical_batch_burn_common()`, `abi.rs:771`) and hashes the result. Its doc comment says so: "never from release-common.bin via include_bytes!".
- It compares that SHA-256 with `RELEASE_COMMON_SHA256` in `release_profile_pin.gen.h`.

The identity "screen common = pinned common" therefore rests on two separate checks:

1. At configure time, `gen_release_profile_pin.py` (run from `GeneratedHeaders.cmake:80-101`) checks that SHA-256 of the tree's `release-common.bin` equals the `verifier-profile.json` pin, and CMake fails on drift.
2. At startup, the circuit-built common of the linked library hashes to that same pin.

For a library built by `specie_fold_build` from the same tree, (1) and (2) together imply that the embedded bytes equal the circuit-built common, so the argument closes under SHA-256 collision resistance. Neither check looks at the embedded bytes of the library that is actually linked:

- With `SPECIE_FOLD_PREBUILT` (`Rust.cmake`, "Prebuilt fold verifier; skip the Cargo build"), the linked library's embedded `release-common.bin` is whatever it was built with. Step (1) checks the tree's file, not the library's. Step (2) checks the library's circuit-built common, not the bytes it screens with.
- The in-circuit fold verifies release batches under `dummy_batch_burn_wrap().0.common`, which is also circuit-built (prior run `depth4-advisory-releaseverify-grossamount-frontier`, B.7). So the startup check covers the in-circuit common and the profile pin, but not the native screen's common.

A different FRI configuration in the embedded common changes what the screen accepts: fewer queries or lower grinding mean weaker soundness. A different `num_public_inputs` shifts PI offsets. The screen is the node's connect-time accept check for every release section (`bridge_state.cpp:653-701`).

## Attack Scenario and Steps

There is no live path in a tree build. Latent scenario:
1. An operator links a prebuilt fold library (`SPECIE_FOLD_PREBUILT`). It might be built from a tree in the middle of the pending rebake, or carry a stale or substituted `release-common.bin` while its circuit code is current.
2. Startup passes: the circuit-built common hashes to the pin, and `D_release` matches.
3. The screen verifies release proofs under the embedded common. If that common has weaker FRI parameters, a release proof forged against those parameters is `Foldable` at connect.
4. The block still needs an aggregate. The fold verifies the release in-circuit under the circuit-built common, so a fully enforcing node does not activate the block on the screen's verdict alone. The release screen fails open on its own terms, though, and its verdict is what release admission, relay and `verifyreleasebatch` report.

**Attack Requirements and Assumptions:**
- Needs a linked fold library whose embedded `release-common.bin` differs from its circuit-built common. A tree build cannot produce that past the configure-time check. A prebuilt library or a partial rebake can.
- Not attacker-triggerable remotely. It is a fragility in the pin mechanism.

## Impact on Users

None today for tree builds. The finding is evidence that the "pinned parameters" guarantee for the release screen depends on build provenance, not on a check of the instance in use.

## Technical Details / Code Analysis

Screen common (`prover/fold/specie-fold/src/pipeline.rs:1130-1145`):
```rust
pub fn canonical_batch_burn_common() -> CommonCircuitData<KoalaBear, D, NHO> {
    if crate::config::active_fri_mode() == 0 {
        static PROD_COMMON: OnceLock<..> = OnceLock::new();
        return PROD_COMMON.get_or_init(|| {
                const BYTES: &[u8] = include_bytes!("../../../../docs/spec/verifier-profile/release-common.bin");
                CommonCircuitData::from_bytes(BYTES.to_vec(), &SpecieGateSerializer).expect(..)
            }).clone();
    }
    ...
```

Startup pin source (`prover/fold/specie-fold/src/abi.rs:756-775`):
```rust
/// Computes the active release verifier profile pin from circuit-built batch-burn verifier data
/// (never from release-common.bin via include_bytes! and without proving a dummy burn wrap):
pub unsafe extern "C" fn specie_fold_release_profile_pin(..) -> i32 {
    ...
        let common = crate::pipeline::build_canonical_batch_burn_common();
        let bytes = common.to_bytes(&SpecieGateSerializer).map_err(|_| 2)?;
        let digest: [u8; 32] = Sha256::digest(&bytes).into();
```

Node use (`node/src/node/init.cpp:433-439`): `CheckReleaseProfilePin` is the only run-time check of release common data, and it runs only when `(want_verify || prove) && prove_fri == 0`.

## Reproduction

None executed (no toolchain). To confirm: build the fold library with a `release-common.bin` that has a different FRI configuration (for example, re-export it under the dev triple) while leaving `verifier-profile.json` and the circuit unchanged. Skip the configure-time check by linking the result through `SPECIE_FOLD_PREBUILT`. Start `specied` on testnet. Expect the startup pin check to pass and `specie_accept_batch_release_stateless` to verify under the substituted parameters. A unit test asserting `canonical_batch_burn_common().to_bytes() == build_canonical_batch_burn_common().to_bytes()` in production mode would catch the divergence inside the library.

## Recommendations

- In `specie_fold_release_profile_pin`, hash the bytes of `canonical_batch_burn_common()` (the instance the screen uses) as well as the circuit-built common, and fail if either differs from the pin. Alternatively, assert inside the `PROD_COMMON` initializer that the embedded common equals `build_canonical_batch_burn_common()`.
- Record in `verifier-profile/README.md` that the screen's common is the embedded file and that the startup check covers it.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
