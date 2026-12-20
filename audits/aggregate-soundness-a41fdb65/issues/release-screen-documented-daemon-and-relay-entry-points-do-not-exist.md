# The documented daemon release pre-check (OP_SCREEN_RELEASE) and relay pre-screen (`specie_screen_release_stateless`) do not exist

**Severity**: Info
**Impact**: Two release-screen entry points that the code and security documentation name do not exist. The daemon's `OP_SCREEN_RELEASE` (op 8) is listed as a served op but has no handler, and `specie_screen_release_stateless` is cited as a separate relay pre-screen that does not check the verifying key against the registry, but no such export exists. A caller or reviewer who relies on either gets a generic error or nothing at all. The security record also describes a weaker relay screen whose verdicts would differ from the accept gate.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/server.rs:8-9, 44-45, 170-340` (module doc, `OP_SCREEN_RELEASE`, `serve` match with no arm for op 8); `docs/security/bridge-in-trust-record.md:83-85`; `prover/fold/specie-fold/src/abi.rs` (exports: only `specie_accept_batch_release_stateless`); `prover/fold/specie-fold/src/vk.rs:91-113` (`verify_against_witnessed_wrap`, "Relay-only check")
**Found by agent:** sub-property-auditor, batch = security-properties.md#verifier-input-handling/external-aggregate-verifier-binding/release-screen-and-release-verifier
**Violates security property:** `security-properties.md#verifier-input-handling/external-aggregate-verifier-binding/release-screen-and-release-verifier` ("the native release screen (C-ABI and daemon pre-check) ... with consistent verdicts across entry points")
**In scope of audit?** Yes. This is a verification gap and a documentation/code mismatch on a named untrusted-proof verifier. No acceptance path is affected today.

## Description

The sub-property and the target's own documents name more release-screen entry points than the code has.

1. **Daemon pre-check.** The `specie-proverd` module doc (`server.rs:8-9`) says: "The ops are PROVE, VK, SHUTDOWN, VERIFY, STATUS, SCREEN_RELEASE, PROVE_BUNDLE and PROTO_VERSION". `OP_SCREEN_RELEASE: u8 = 8` is documented as "advisory screen of a bridge-in release before proving" (`server.rs:44-45`). Neither `serve` nor `serve_verify` has an arm for op 8. It falls into `_ => write_response(&mut s, 2, &[])`, the generic bad-request reply. `FOLD_PROTOCOL_VERSION = 3` is described as "bumped whenever ... served opcode set changes", yet the doc still lists op 8 as served. No node client sends op 8: `prover_client.cpp` uses 0x01, 0x03, 0x04, 0x05, 0x06, 0x09 and 0x0a.
2. **Relay pre-screen.** `docs/security/bridge-in-trust-record.md:83-85` says: "This accept gate is distinct from `specie_screen_release_stateless` (`prover/fold/specie-fold/src/abi.rs`), which checks witness self-consistency as a relay pre-screen without authenticating the verifying key against the registry." No such export exists in `abi.rs` or anywhere else in the tree. The closest function is the Rust-internal `vk::verify_against_witnessed_wrap` ("Relay-only check that a proof validates against its own carried VK; never an accept check"). Its only callers are `vk.rs` tests, and `screen.rs` imports it without calling it.

What actually exists, and is consistent:
- The only C-ABI release screen is `specie_accept_batch_release_stateless`. The node calls it through one wrapper, `FoldReleaseVerifier`, at connect (`bridge_state.cpp:683`), at admission phase B (`release_admission.cpp:428`) and in the RPC dry run (`node_context.cpp:2722`). All three use the same check set under the same process FRI mode.
- The prover's own pre-fold check is `accept_batch_release_self_cert` (`fold_core.rs:787`, `prove.rs:863`). It runs the same inner gate and differs only in taking the VK commitment and burn contract from the parameter words, which `chain_id_12` binds to the registered chain id. It is a prover-side refusal, not an acceptance.

So the gap is documentation and dead protocol surface, not a divergent verdict today.

## Attack Scenario and Steps

No attack today. Latent risks:
1. A future node or relayer change that implements "daemon pre-check" by sending op 8 gets `rc = 2` with empty data. If that change reads the screen verdict from `rc` the way `ReleaseScreenVerdict::from_code` does, 2 decodes as `Unregistered`, a reject, so it fails closed by accident. If it reads the data field, it reads nothing.
2. A reviewer or integrator who follows the trust record expects a relay screen that skips VK-commitment checks. If someone adds it as a C export to match the document, it becomes a public verifier with a weaker check set, which `failure-modes.md` lists ("Legacy or relay-only release verification functions ... public in the production library and reachable from an acceptance path").

**Attack Requirements and Assumptions:**
- None today. This is recorded as a verification gap.

## Impact on Users

None today. The sub-property's "consistent verdicts across entry points" holds vacuously for the daemon, because that entry point does not exist. The documents overstate the protocol surface and describe a weaker screen that is not there.

## Technical Details / Code Analysis

`prover/fold/specie-fold/src/server.rs:44-45`:
```rust
/// Request op: advisory screen of a bridge-in release before proving.
pub const OP_SCREEN_RELEASE: u8 = 8;
```
`server.rs` `serve` (lines ~181-338) matches `OP_PROVE`, `OP_PROVE_BUNDLE`, `OP_PROTO_VERSION`, `OP_VK`, `OP_VERIFY`, `OP_STATUS` and `OP_SHUTDOWN`, then:
```rust
            _ => {
                write_response(&mut s, 2, &[])?;
            }
```
`docs/security/bridge-in-trust-record.md:83-85`:
> This accept gate is distinct from `specie_screen_release_stateless` (`prover/fold/specie-fold/src/abi.rs`), which checks witness self-consistency as a relay pre-screen without authenticating the verifying key against the registry.

`grep -rn specie_screen_release_stateless` over the tree finds only that document line.

## Reproduction

Static. To confirm at run time: connect to a running `specie-proverd` socket, send the frame `[len=1][0x08]`, and observe the response `rc = 2`, `data_len = 0`.

## Recommendations

- Either implement `OP_SCREEN_RELEASE` by calling `screen::accept_batch_release_stateless` with node-supplied registration words and return the verdict code in the data field (the same convention as `verify_frame`), or remove the constant and the module-doc mention and mark op 8 reserved like ops 2 and 7.
- Correct `bridge-in-trust-record.md` §3 so that it names only the existing accept gate, and state that no relay-only screen is exported.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
