# A respawned prover daemon is not re-handshaken: the protocol-version and STATUS VK-digest preflights run once at startup, and network id, FRI mode and ring depth are never compared

**Severity**: Info
**Impact**: No acceptance of a wrong aggregate is shown, because coverage still requires the VK-checked verify socket. But after `RestartOwnedDaemon` a `-prove` node uses whatever `specie-proverd` is at the daemon path. That binary is also its aggregate verifier. Its prove socket gets no protocol or VK-digest check, and its verify socket gets only a VK-bytes check. If the binary was rebuilt or replaced while the node ran, the node's aggregate verdicts silently move to verifier code and protocol framing that the startup handshake never saw.
**Validation Status**: Plausible
**Location**: `node/src/consensus/fold/prover_client.cpp:324-388` (`RestartOwnedDaemon`), `:257-305` (`SpawnDaemonProcess`, `daemon_path()` re-read), `:585-635` (`RequestResilient`: only `.verify` reconnects call `CheckVerifyVk`), `:687-709` (`ProveBundle` triggers restart), `:727-735, 820-848` (`PreflightProtoVersion`, `PreflightVkDigest`, called only from init); `node/src/node/init.cpp:466-500`; `prover/fold/specie-fold/src/server.rs:308-330` (STATUS carries `ring_depth` and `fri_mode`, which the node never reads), `bin/specie-proverd.rs` (argv `network_id` is never echoed)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#node-prover-trust-boundary-and-build-agreement/parameter-and-verifier-mode-agreement/daemon-parameter-handshake`
**Violates security property:** `security-properties.md#node-prover-trust-boundary-and-build-agreement/parameter-and-verifier-mode-agreement/daemon-parameter-handshake` ("the prover daemon is bound to the node's network id, ring depth, FRI mode, protocol version and pinned VK digest before its output is used"). This is a verification gap.
**In scope of audit?** Yes. Under `-prove`, the daemon is the node's aggregate verifier (`init.cpp:499`), and the node's `rule:aggproof` coverage verdict depends on it.

## Description

At startup `init.cpp:466-504` does the following, in order:
1. Spawns the daemon with argv `<sock> <SigningNetworkId> <prove_fri> <RingDepth>`.
2. In the `ProverClient` constructor, connects the `.verify` socket and runs `CheckVerifyVk`. This fetches `OP_VK` bytes and compares their SHA-256 with `FoldVkFor(RULES_VERSION, ring_depth)`.
3. If `prove_fri == 0`, runs `PreflightVkDigest`. This reads `STATUS` on the prove socket and compares `vk_digest()`, which the daemon recomputes from its baked circuit.
4. Runs `PreflightProtoVersion`, which requires `FOLD_PROTOCOL_VERSION == kFoldProtocolVersion`.
5. Refuses connect-mode.

After startup, `ProveBundle` calls `RestartOwnedDaemon` on a timeout or a dead daemon (`prover_client.cpp:700-704`). That function re-reads `daemon_path()` and `execl`s the binary at that path. `SPECIE_PROVERD`, when set, is re-read through `getenv` on every spawn. The function then just reconnects `m_sock`. Nothing re-runs steps 3 or 4:
- **Prove socket.** No `PreflightProtoVersion` and no `PreflightVkDigest`. The next `OP_PROVE_BUNDLE` goes straight to the new process.
- **Verify socket.** The next `Verify` fails on the dead fd. `RequestResilient` reconnects and runs `CheckVerifyVk(new_fd)` (`:618`). That compares only the served VK bytes. It does not check the protocol version or the verifier code that produces the verdict.

Separately, the handshake never binds three of the five parameters the sub-property lists, not even at startup:
- **network id**: passed in argv and never echoed. `STATUS` has no network field.
- **FRI mode** and **ring depth**: `STATUS` reports both (`server.rs:325-326`), but the node reads only bytes 104..136, the VK digest. The VK digest covers both only when `prove_fri == 0`. With `prove_fri == 1` (regtest) no digest preflight runs.

Each of these is bound *downstream*, so agreement holds today:
- Ring depth and FRI mode are bound by the VK digest checks on value-bearing networks, where `prove_fri` is forced to 0.
- Network id is bound because `verify_aggregate_impl` checks the aggregate's network PI against `network_of_genesis(node genesis id)` (`abi.rs:164-177`). The circuit welds network to genesis, so a daemon with the wrong network produces aggregates that fail verification.
- Self-produced aggregates count toward coverage only after `AggproofVerdict` runs them through the verify socket (`CommitAggregate` stores them unverified; `NoteProducerCoveredIfActive` moves only the mining-scheduler cursor).

So the remaining gap is **code identity across a respawn**. The node's startup preflights are its only evidence that the daemon speaks protocol 3 and bakes the pinned circuit, and they are not repeated for the replacement process. If the path now holds a different build with the same VK, the node's `-prove` aggregate verdicts come from a verifier binary that no check at any time has compared with anything but VK bytes. An in-place `cmake --build` rewrites `prover/fold/target/<profile>/release/specie-proverd`, so this is the normal state of a developer node. Such a build could change native PI-binding checks in `verify_aggregate_impl`, the `verify_frame` rc mapping, or the request parse. This is the respawn-time variant of the build-identity gap in `linked-fold-verifier-build-not-bound-to-designated-profile-build`. The difference is that here even the protocol-version check the node *does* have is skipped.

## Attack Scenario and Steps

This is a verification gap with no external attacker:
1. A value-bearing node runs `-prove` and has passed all startup preflights against daemon build X.
2. The operator rebuilds the tree, or a package update replaces `specie-proverd` with build Y. Y has the same fold VK but a changed native verify path, for example a different `verify_frame` mapping or an added or removed PI check.
3. A long prove times out, and `ProveBundle` calls `RestartOwnedDaemon`, which spawns Y.
4. The verify socket reconnects. `CheckVerifyVk` passes because the VK bytes are unchanged. From then on, this node's aggregate verdicts come from Y, while its verify-only peers and its own linked library run X. If X and Y differ on some aggregate, the node splits from its peers on coverage. No log line or preflight reports the switch.

**Attack Requirements and Assumptions:**
- An operator or update replaces the daemon binary while the node runs. An attacker cannot do this without local write access to the path.
- A difference in verifier behaviour between the two builds that the VK does not capture.

## Impact on Users

None shown. The fragility is that a `-prove` node's aggregate verdict can change binaries mid-run with weaker checks than at startup.

## Technical Details / Code Analysis

`node/src/consensus/fold/prover_client.cpp:695-705`:
```cpp
  if (!RequestResilient(m_sock, m_sock_path, p, rc, &out_agg, false, &timed_out)) {
    if (timed_out || IsOwnedDaemonDead())
      RestartOwnedDaemon(recovery_deadline);
    return PRODUCER_UNAVAILABLE;
  }
```
`RestartOwnedDaemon` (`:324-388`) calls `SpawnDaemonProcess()`, which calls `daemon_path()` and `execl(path, ...)`. It then sets `m_sock = fd` on the first successful connect. Neither `PreflightProtoVersion` nor `PreflightVkDigest` is called anywhere except `init.cpp:478, 489`.

`RequestResilient` (`:614-620`):
```cpp
  const int new_fd = connect_unix(path.c_str(), is_verify ? kVerifyTimeoutSecs : kProveTimeoutSecs, !is_verify);
  if (new_fd < 0)
    return false;
  if (is_verify && !CheckVerifyVk(new_fd)) {
```
Only the verify path gets a check, and that check covers only VK bytes.

`PreflightVkDigest` (`:820-848`, offset constant at `:835`) reads only `data[104..136]` of the 145-byte STATUS. The `ring_depth` field at 136 and the `fri_mode` field at 140 are ignored.

## Reproduction

None run (no toolchain). To confirm:
- Start a regtest node with `-prove`. Replace `specie-proverd` at the daemon path with a build whose `FOLD_PROTOCOL_VERSION` is 4, then `kill -9` the daemon. The node respawns it and keeps proving and verifying, with no "speaks FOLD protocol version" InitError-class message. Restarting the node instead refuses to start.
- Same setup, with a build whose `verify_frame` maps rc 5 to op status 0 and verdict 0. After the respawn, a mutated-PI aggregate is reported Covered by the `-prove` node and rejected by a verify-only node.

## Recommendations

- Factor the startup handshake into `ProverClient::Handshake()`: protocol version, the STATUS VK digest, and STATUS `ring_depth` and `fri_mode` compared with the values passed in argv. Extend STATUS with `network_id` and a build id (the existing `SPECIE_FOLD_SAMPLE_CACHE_BUILD_ID` would do). Call the handshake after every `SpawnDaemonProcess` and on every reconnect of either socket, and set `m_ok = false` on any mismatch.
- Have the node record the daemon binary's identity (inode and mtime, or a hash) at startup and refuse to respawn a changed binary.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
