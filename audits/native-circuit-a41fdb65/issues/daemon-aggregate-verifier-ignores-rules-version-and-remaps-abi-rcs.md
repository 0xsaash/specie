# Daemon-backed aggregate verifier ignores rulesVersion and maps ABI codes differently from the in-process verifier

**Severity**: Info
**Impact**: No exploit today. The aggregate verdict a node reaches depends on its local `-prove` flag. A `-prove` node checks every aggregate under the daemon's one baked VK and ignores the block's `rulesVersion`. A verify-only node chooses the VK by `rulesVersion`. The two paths also put ABI codes 1 and 2 in different verdict classes. These paths agree only because header validation accepts exactly one `rulesVersion` and the daemon VK is pinned to that version.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/server.rs` (`serve_verify`, `serve` OP_VERIFY, `verify_frame`); `node/src/consensus/fold/prover_client.cpp` (`ProverClient::Verify`, `CheckVerifyVk`); `node/src/consensus/fold/aggregate_verifier_fold.cpp` (`FoldVerifier::Verify`); `node/src/node/init.cpp` (verifier selection); `node/src/node/node_context.cpp` (`ClassifyAggCoverage`, `AggproofVerdict`)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#node-prover-trust-boundary-and-build-agreement`
**Violates security property:** `security-properties.md#node-prover-trust-boundary-and-build-agreement` (in the overlap of its children "Linked code and ABI agreement / ABI failure semantics preserve verdicts" and "Parameter and verifier-mode agreement / Daemon parameter handshake")
**In scope of audit?** Yes

## Description

`init.cpp` picks one of two aggregate verifiers for the same consensus check (`rule:aggproof` coverage):

- **Verify-only node (no `-prove`)**: `MakeFoldVerifier(RingDepth())`. This runs in-process. It chooses the VK with `FoldVkFor(rules_version, ring_depth)`, using the `rulesVersion` of the block being covered, and calls `specie_verify_aggregate` in the linked `libspecie_fold`.
- **`-prove` node**: `MakeVerifierClient(daemon_client)`. This sends every verify to the spawned `specie-proverd` over its `.verify` socket. The daemon reads `rules_version` from the request and discards it (`let _rules_version = r.u32()?;`). It always verifies under its single baked VK. The node binds that VK only to `FoldVkFor(RULES_VERSION, ring_depth)`, where `RULES_VERSION` is the compiled constant (`CheckVerifyVk`, `PreflightVkDigest`). It never checks it against the block's `rulesVersion`.

The two paths also classify failures differently:

| ABI rc from `specie_verify_aggregate` | In-process `FoldVerifier` returns | `ClassifyAggCoverage` | Daemon path: `verify_frame` then `ProverClient::Verify` returns | `ClassifyAggCoverage` |
|---|---|---|---|---|
| 1 (null/empty argument, e.g. empty aggregate) | 1 | **Invalid** (candidate erased, peer penalised on relay) | op status 1, so -1 | **TransientUnavailable** |
| 2 (VK decode failure) | 2 = `VK_UNAVAILABLE` | **ConfigUnavailable** | op status 2, so -1 | **TransientUnavailable** |
| `rulesVersion` with no pinned VK | `VK_UNAVAILABLE` (2) | ConfigUnavailable | verifies under the baked VK; 0 if the proof checks | **Covered** |

In `AggproofVerdict`, `rc < 0 || rc == VK_UNAVAILABLE` stops the ancestor walk. Any other positive rc moves on to older candidates. So the class mapping decides whether a lower, valid aggregate is ever looked at.

## Attack Scenario and Steps

There is no working attack today. Each divergence is held shut by a check in another component:

1. **rulesVersion ignored.** `CheckHeaderVersions` (`node/src/chainstate/validation.cpp:35`) rejects any header whose `rulesVersion != RULES_VERSION` (1). `FoldVkFor(1, depth)` returns the same VK the daemon was preflighted against. As a result, every block that reaches `VerifyAggregateForAncestor` carries `rulesVersion == 1`, and the two paths use the same VK. At the first rules-version activation (a second `FoldVkFor` entry and a header rule accepting 2), the paths split. A `-prove` node would cover a v2 block under the v1 VK, or the reverse. A verify-only node would use the v2 VK. That splits on coverage, which is the node-side half of `rule:aggproof`.
2. **rc 1 / rc 2 remap.** The store accepts only aggregates that verified with rc 0 (`VerifyStoreAndNoteAggRound`). The pinned VK always decodes. So rc 1 and rc 2 currently show up only for a relayed empty aggregate, which is never stored, or for a linked library that cannot decode the pinned VK. In both cases coverage is withheld either way. Only peer scoring differs.

**Attack Requirements and Assumptions:**
- Today: none achievable. The finding is about how fragile the agreement is.
- Future: a rules-version upgrade during which `-prove` and verify-only nodes coexist, with the daemon still baked at the old VK.

## Impact on Users

None at present. If a future rules-version change does not also update the daemon request handling, nodes running `-prove` and nodes not running it would disagree on which blocks are aggregate-covered. Some nodes would withhold a branch that others accept. The agreement argument currently rests on an unstated invariant: exactly one active `rulesVersion`.

## Technical Details / Code Analysis

`prover/fold/specie-fold/src/server.rs:122-160` (verify socket):
```rust
fn serve_verify(mut s: UnixStream, vk: Arc<Vec<u8>>) -> std::io::Result<()> {
    ...
            OP_VERIFY => {
                let mut r = Rd::new(&req);
                let parsed = (|| {
                    let _rules_version = r.u32()?;          // line 137: discarded
                    ...
                let rc = unsafe { specie_verify_aggregate(vk.as_ptr(), vk.len(), ...) };  // baked VK
                let (op, verdict) = verify_frame(rc);
```
The main socket's OP_VERIFY does the same (line 282).

`prover/fold/specie-fold/src/server.rs:55-60`:
```rust
pub fn verify_frame(rc: i32) -> (i32, Vec<u8>) {
    match rc {
        0 | 3 | 4 | 5 => (0, rc.to_le_bytes().to_vec()),
        _ => (rc, Vec::new()),          // rc 1 and 2 become an operation error
    }
}
```

`node/src/consensus/fold/prover_client.cpp:795-802`:
```cpp
  if (op_rc != 0)
    return VERIFIER_UNAVAILABLE;
  ...
  if (v < 0 || v > 5)
    return VERIFIER_UNAVAILABLE;
  return v;
```

`node/src/consensus/fold/prover_client.cpp:805-807` (the daemon VK is bound to the compiled constant, not the block):
```cpp
bool ProverClient::CheckVerifyVk(int fd) {
  const auto pinned =
      specie::consensus::fold::FoldVkFor(static_cast<uint32_t>(specie::consensus::RULES_VERSION), m_ring_depth);
```

`node/src/consensus/fold/aggregate_verifier_fold.cpp:25-46` (in-process path):
```cpp
    const std::span<const uint8_t> vk = FoldVkFor(rules_version, m_ring_depth);
    if (vk.empty())
      return VK_UNAVAILABLE;
    return specie_verify_aggregate(vk.data(), ...);   // ABI rc 1..5 returned unchanged
```

`node/src/consensus/fold/fold_vk.hpp:52-60`: `FoldVkFor` returns a VK only for `rules_version == 1`.

`node/src/node/node_context.cpp` `ClassifyAggCoverage`: `rc < 0` gives TransientUnavailable, `rc == VK_UNAVAILABLE` gives ConfigUnavailable, any other positive gives Invalid. In `AggproofVerdict` (around line 4272), `rc < 0 || rc == VK_UNAVAILABLE` ends the ancestor walk.

`node/src/chainstate/validation.cpp:35-39`: the adjacent check that keeps the first divergence dormant:
```cpp
  if (static_cast<int64_t>(header.rulesVersion) != consensus::RULES_VERSION) {
    return state.Invalid(RC::CONSENSUS, "bad-rulesversion", ...
```

## Reproduction

None. Static reading only; there is no toolchain in this container. Ways to confirm:
- Fault injection: in a test build, add a second `FoldVkFor` entry (`rules_version == 2`) and relax `CheckHeaderVersions` to accept 2. Run one regtest node with `-prove` (daemon verifier) and one with `-aggproof` (in-process). Feed both a v2 block with an aggregate proved under the v1 VK. Expect the `-prove` node to report Covered and the other ConfigUnavailable or Invalid.
- Unit test: call `ProverClient::Verify` and `FoldVerifier::Verify` with an empty `agg`. Expect -1 and 1, and so different `ClassifyAggCoverage` classes.

## Recommendations

- Have the daemon refuse an OP_VERIFY whose `rules_version` does not match the ruleset its baked VK is designated for. Return a code the node maps to `VK_UNAVAILABLE`. Alternatively, have `VerifierClient::Verify` return `VK_UNAVAILABLE` itself when `FoldVkFor(rules_version, depth)` is empty or differs from the preflighted daemon VK.
- Forward the ABI codes 1 and 2 through `verify_frame` unchanged, so both verifier paths produce the same `ClassifyAggCoverage` class. Add a test that runs the same input vector through `FoldVerifier` and `VerifierClient` and asserts equal classes.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
