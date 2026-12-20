# The exported release accept screen verifies under whatever FRI mode the process is in, which defaults to the development parameters, and it does not refuse dev mode for a value-bearing network id

**Severity**: Info
**Impact**: Any process that calls `specie_accept_batch_release_stateless` (or the Rust `screen::accept_batch_release_stateless` with `canonical_batch_burn_common()`) without first fixing the production FRI mode screens release proofs against the dev-FRI release common data and dev-FRI `D_release`. Inner FRI there is 28 queries at blowup 4 with 8 grinding bits, about 36 bits in the Johnson regime and about 64 bits even under the capacity conjecture, against the documented target of about 137 bits. This holds even when the `network_id` argument names mainnet. The in-tree production processes (`specied`, `specie-proverd`) set the mode explicitly first, so there is no live path today. The guarantee rests on every caller remembering to do so.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/config.rs:173-228` (`FOLD_FRI_OVERRIDE`, `set_fri_mode`, `active_fri_mode`, `fri_params`); `prover/fold/specie-fold/src/pipeline.rs:1127-1151` (`canonical_batch_burn_common`), `:565-576` (`batch_release_preproc_commitment`); `prover/fold/specie-fold/src/abi.rs:670-738` (`specie_accept_batch_release_stateless`), `:741-755`; `node/src/consensus/fold/specie_fold.h:9,77-81`; `node/src/node/init.cpp:424-440`
**Found by agent:** sub-property-auditor, batch = security-properties.md#verifier-designation-and-build-integrity/verifying-key-and-parameter-pinning/verifier-configuration-fixation
**Violates security property:** `security-properties.md#verifier-designation-and-build-integrity/verifying-key-and-parameter-pinning/verifier-configuration-fixation` (child `.../runtime-fri-mode-fixation`)
**In scope of audit?** Yes. The release screen is one of the untrusted-proof verifiers the property paragraph names. The sub-property requires that its configuration "cannot vary with input, environment, thread order or cached state".

## Description

The fold library holds one process-global FRI mode:

```rust
// prover/fold/specie-fold/src/config.rs:194-228
pub fn active_fri_mode() -> u32 {
    match FOLD_FRI_OVERRIDE.load(SeqCst) {
        2 => 0,
        1 => 1,
        _ => if std::env::var("SPECIE_FOLD_PROD").as_deref() == Ok("1") { 0 } else { 1 },
    }
}
pub fn fri_params() -> (usize, usize, usize) {
    ... // if unset: env_mode = SPECIE_FOLD_PROD=="1" ? 0 : 1; set_fri_mode(env_mode) (freezes)
    if mode == 0 { (PROD_LOG_BLOWUP, PROD_NUM_QUERIES, PROD_POW_BITS) }   // (4, 62, 16)
    else         { (LOG_BLOWUP, NUM_QUERIES, POW_BITS) }                  // (2, 28, 8)
}
```

If no caller has run `set_fri_mode` and `SPECIE_FOLD_PROD` is not exactly `"1"`, the mode is **dev**. The first call to `fri_params()` then freezes dev for the life of the process.

The release screen takes its whole configuration from that mode:
- `specie_accept_batch_release_stateless` (`abi.rs:670-738`) calls `crate::pipeline::canonical_batch_burn_common()`.
- In mode 0 that returns the pinned `release-common.bin` (`pipeline.rs:1130-1144`). In any other mode it returns `DEV_COMMON`, i.e. `build_canonical_batch_burn_common()` run under `make_config2()` with the dev FRI triple (`pipeline.rs:1146-1150`).
- `verify_batch_burn_wrap` compares the proof's preprocessed-commitment suffix with `batch_release_preproc_commitment()`. That is a `OnceLock` derived with `make_config2()`, so also with the frozen mode (`pipeline.rs:565-576`).
- The `network_id` argument (1 = mainnet) is used only for the signing domain. Neither the entry point nor `screen.rs` checks that the mode is production when the network is value-bearing.

Under dev mode, every proof the screen accepts is a wrap whose in-circuit verification of the inner batch-burn STARK used 28 queries at log-blowup 2 with 8 grinding bits. The outer recursion config is the constant `standard_recursion_config_kb`, but the inner layer is far below the documented target.

Why it is safe today, step by step:
1. `specied`: `init.cpp:424-440` calls `SelectAndAssertReleaseFriMode(prove_fri)` whenever a release verifier will be installed (`want_release_verify`). `prove_fri` is forced to 0 on value-bearing networks (`:365-371`). `CheckReleaseProfilePin` then checks the derived common digest and `D_release` against the compiled-in pin.
2. `specie-proverd`: `FoldCore::new` calls `set_fri_mode(fri_mode)` first (`fold_core.rs:242-246`). The node refuses a daemon whose VK differs from the pin.
3. The aggregate and history-receipt verifiers do not read the mode at all. They use the common data inside the pinned VK bytes.

So the property holds only because each process remembers to call the setter before anything touches `fri_params()`. The library's own exported verifier is fail-open: an unset mode means dev, not production or refusal. Contrast the network argument of the same ABI, where the code comments "not a designated network ⇒ refuse, never default" (`abi.rs:293`). The C header documents mode 1 as dev (`specie_fold.h:9`), but does not say that dev is the default.

## Attack Scenario and Steps

No live path in the target. Latent scenarios:
1. A new in-tree consumer (a light-serve or relay pre-check, a test harness promoted to a tool, a future second verifier process) or an external consumer of `libspecie_fold` calls `specie_accept_batch_release_stateless(network_id = 1, …)` without calling `specie_fold_set_fri_mode(0)` first, in an environment without `SPECIE_FOLD_PROD=1`.
2. The screen builds the dev release common and dev `D_release` and returns `Foldable` for release proofs produced under dev FRI. Such proofs need at most about 2^64 work to forge for a false burn statement.
3. A refactor of `init.cpp` that moves `SelectAndAssertReleaseFriMode` under a narrower condition, or after a first use of `fri_params()`, has the same effect. A first use would make the setter fail, so the node would refuse to start. A missing call would not be noticed.

**Attack Requirements and Assumptions:**
- Requires a caller that does not set the mode. No such caller exists in the target today.
- The adversary is then any release submitter who can produce a dev-FRI proof. That is cheap compared with the documented target.

## Impact on Users

None today. If triggered, a release batch whose burn statement is false would pass the release screen. The in-circuit fold verification of release batches is fixed by the pinned fold VK and is unaffected, so an accepted aggregate would still reject it. A screen that answers `Foldable` at the tip or relay, however, is the node's acceptance check for the release section.

## Technical Details / Code Analysis

Release screen entry (`prover/fold/specie-fold/src/abi.rs:731-733`):
```rust
let c = specie_prover::poseidon2_w24::Consts24::frozen();
let common = crate::pipeline::canonical_batch_burn_common();
crate::screen::accept_batch_release_stateless(&c, &common, network, height, &releases, &witness, &rc_vk, &rc_burn, &rc_anchor).code() as i32
```

Mode-dependent common (`prover/fold/specie-fold/src/pipeline.rs:1130-1150`):
```rust
pub fn canonical_batch_burn_common() -> CommonCircuitData<KoalaBear, D, NHO> {
    if crate::config::active_fri_mode() == 0 {
        static PROD_COMMON: OnceLock<..> = OnceLock::new();
        return PROD_COMMON.get_or_init(|| { include_bytes!("../../../../docs/spec/verifier-profile/release-common.bin") ... }).clone();
    }
    static DEV_COMMON: OnceLock<..> = OnceLock::new();
    DEV_COMMON.get_or_init(build_canonical_batch_burn_common).clone()
}
```

Dev triple (`prover/fold/specie-fold/src/config.rs:165-167`): `LOG_BLOWUP = 2`, `NUM_QUERIES = 28`, `POW_BITS = 8`. Under the calculator's Johnson-regime model this is about 28·1 + 8 ≈ 36 bits. Under the capacity conjecture it is 28·2 + 8 = 64 bits. Either way it is far below 137 bits.

## Reproduction

None executed (no cargo). To confirm: in a test binary with `SPECIE_FOLD_PROD` unset and no setter call, (a) assert `active_fri_mode() == 1` after `specie_accept_batch_release_stateless` returns; (b) build a batch-burn wrap with `make_config2()` in that process and register its VK commitment; (c) assert the screen returns `Foldable` for `network_id = 1`. A production-mode process would instead reject the dev-FRI proof at `verify_supplied_wrap`, because the common data differs.

## Recommendations

- Make the library fail closed: have `fri_params()`/`active_fri_mode()` treat "unset" as production, or panic. Drop the environment fallback from verifier paths.
- In `specie_accept_batch_release_stateless` (and any other exported verifier that reads the mode), return an error when `network_id` is mainnet or testnet and `active_fri_mode() != 0`, mirroring the "refuse, never default" handling of the network id.
- Document in `specie_fold.h` that the mode must be set before any call, and what happens otherwise.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
