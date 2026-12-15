# Bridge-in release trust record

This document records the foreign statement checked at bridge-in release, the trust inputs supplied
by the node, the verifier boundary, and the pinned test vectors. It describes what the
implementation enforces and makes no claim that any specific registered chain's trust setup is
acceptable.

## Why a trust record is needed

Every local ledger transition in Specie is self-checking: a validating node re-executes the block
and confirms the state transition directly. A bridge-in release is the one exception. Whether a
burn occurred on an external payment system cannot be established by replaying Specie state alone.
Something external to Specie must be trusted; this record names what that trust input is and what
consensus does and does not check around it.

## 1. The foreign statement

At block connect and release-batch admission, the node invokes `ReleaseVerifier::VerifyBatch`
(`node/src/consensus/fold/release_verifier.hpp`) with:

- The inclusion height `height`.
- The batch release payload `releases_bytes` (`4 + 156 * b_cnt` bytes for `1 <= b_cnt <= 32`
  releases, each carrying `chain_id`, gross amount `gross`, `dest`, `nf`, and slot index `idx`).
- The batch witness `proof`, release wrapper verifying key `vk`, and five canonical registration
  parameter Words `param_words` (`240` bytes).
- Three 48-byte Words read from the node's own bridge registry for that `chain_id`:
  `reg_vk_commit`, `reg_burn_contract`, and `reg_anchor`.

A successful verification establishes that there exists a batch proof `pi`, valid under a
verifying key whose commitment equals the registered `reg_vk_commit` and under the frozen verifier
profile selected by `envelope_version`, asserting the ordered `b_cnt` releases (`gross`, `dest`,
`nf`) and binding `chain_id`, `reg_burn_contract`, and `reg_anchor`, with every release within the
per-release gross cap and net output floor at `height`.

The node does not establish that `reg_vk_commit`, `reg_burn_contract`, and `reg_anchor` correspond
to any particular real-world payment system. That correspondence is the external trust input.

## 2. Trust inputs

Registration (`node/src/consensus/bridge_register_gate.hpp`, `rule:bridgeregister`) establishes the
root of trust for every later release from a registered `chain_id`:

- `envelope_version` selects one genesis-frozen verifier profile (circuit shape, public-input
  layout, parser, transcript, and FRI parameters) that supplied proof or verifying-key bytes cannot
  alter.
- `release_vk_commit` commits to the registered system's release wrapper verifying key, and
  `chain_id` is the Word fold of all five registration parameter Words. At release time, native
  verification and the chain aggregate verify `pi` against the supplied verifying key and require
  its commitment to equal the registered `release_vk_commit` (`rule:bridgein`).
- A registered system therefore runs its own permissionless verifier and cannot swap that verifier
  without producing a different `chain_id`.

Because registration is permissionless, consensus does not adjudicate which `chain_id` represents
which external payment system. Two registrations may target the same foreign chain with different
verifiers; consensus treats them as independent reserves with independent identities, each bounded
by its own locked balance.

The residual trust is therefore a naming and verifier-audit trust, not a consensus-inflation trust.
Anyone locking value into a `chain_id` or honoring wrapped assets under it is choosing which
`chain_id` and registered verifier key to trust.

## 3. Verifier boundary and failure posture

The node isolates release verification behind `ReleaseVerifier`:

| Implementation | Behavior |
|---|---|
| `NullReleaseVerifier` (default) | Always returns `RELEASE_VERIFIER_UNAVAILABLE` (`-100`). |
| `FoldReleaseVerifier` | Links `libspecie_fold` (`SPECIE_HAVE_FOLD`) and calls `specie_accept_batch_release_stateless`. |
| `MockReleaseVerifier` (tests) | Returns a scripted code and records the registered Words passed by the caller. |

The return code polarity separates submitter faults from local verifier failures:

- `0`: valid (`Foldable`).
- `> 0`: submitter-fault verdict (`1` malformed, `3` parameter mismatch, `4` proof or VK rejected,
  `5` public-input binding failure, `6` amount out of 32-bit range, `7` net below `FLOOR`,
  `9` gross exceeds `MAX_RELEASE_AMOUNT`).
- `< 0`: local or ABI error (`-1` null/short buffer, `-2` non-canonical Word, `-3` caught internal
  panic, `-100` verifier unavailable).

On value-bearing networks, local verifier unavailability or internal errors fail closed rather than
accepting an unverified release, and a Rust-free build keeping `NullReleaseVerifier` refuses to
accept releases at connect. This accept gate is distinct from `specie_screen_release_stateless`
(`prover/fold/specie-fold/src/abi.rs`), which checks witness self-consistency as a relay pre-screen
without authenticating the verifying key against the registry.

## 4. Pinned acceptance vectors

`node/test/consensus/release_accept_kat_test.cpp` links `libspecie_fold` and drives
`specie_accept_batch_release_stateless` over `node/test/fixtures/release_accept.json` under
production FRI parameters, checking nine pinned verdicts (two valid and seven distinct rejection
classes):

| Vector | Code |
|---|---|
| `foldable` (single release) | `0` |
| `foldable_multi_b3` (3-release batch) | `0` |
| `malformed` | `1` |
| `param_mismatch` | `3` |
| `proof_or_vk_rejected` | `4` |
| `pi_unbound` | `5` |
| `amount_range` | `6` |
| `below_floor` | `7` |
| `amount_limit_exceeded` | `9` |

Each vector supplies the inclusion height, serialized release batch, witness proof and verifying
key, five parameter Words, and the three registered root-of-trust Words.

## 5. Scope boundaries

- This record documents that the release verifier checks the registered commitment and fails closed
  when unavailable. It does not certify that any particular external chain's translator circuit
  soundly verifies burns or enforces injective `burn -> nf` mapping.
- Reserve non-negativity and per-chain isolation (`rule:bridgein`, `rule:transition`) limit any
  foreign verifier failure to that `chain_id`'s own locked reserve; it cannot mint unbacked Specie
  or debit another registered reserve.
