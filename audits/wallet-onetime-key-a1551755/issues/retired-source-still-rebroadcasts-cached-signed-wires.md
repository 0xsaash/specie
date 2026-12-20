# A retired handoff source still rebroadcasts its cached signed wires, although the design disallows Replay on a retired installation

**Severity**: Info
**Impact**: After a planned handoff, the retired source daemon still answers `rebroadcast` and pushes every cached signed wire in `<datadir>/pending/` to its node. This contradicts the paper's rule that Replay is refused on a retired installation so that post-handoff broadcasts stay on the activated receiver. No new signature is made and no second message is signed under any leaf, so one-time-key safety is not affected.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_replay.cpp:228-239, 273-299` (`replay_payments`), `wallet/walletd/src/wallet_rpc_history.cpp:262-313` (`rebroadcast` RPC), `wallet/walletd/src/installation_storage.cpp:130-152` (`active_network_record`, the only retirement check, enforced at unlock), `wallet/walletd/src/handoff_retirement.cpp:61-84` (`retire_handoff`, which locks the wallet but leaves `pending/` in place)
**Found by agent:** sub-property-auditor, batch = security-properties.md lines 26-28, 37 (label A, "Replay and re-sign never sign an unbound digest")
**Violates security property:** `security-properties.md#bind-once-signer-enforces-one-leaf-one-message/replay-is-safe-because-the-bound-digest-fixes-the-signature/replay-and-re-sign-never-sign-an-unbound-digest` (the clause "is refused on a retired installation"; this is a verification-gap and spec-divergence finding, not a leaf-reuse finding)
**In scope of audit?** Yes

## Description

The Banded XMSS paper (`docs/papers/specie-banded-xmss.tex:356-362`, `#bx-replay`) defines exact replay as:

> On input (ℓ, d): assert mode ≠ retired and that (ℓ, d) matches M[ℓ] … Disallowing Replay on a retired installation keeps post-handoff broadcasts on the activated destination.

The TLA+ model encodes the same guard (`formal/banded-xmss/BandedXMSS.tla:129-131`, `Replay(i, ell) == /\ alive[i] /\ mode[i] # "retired" …`).

In walletd, retirement is enforced only when a signer is built. `active_network_record` throws `HANDOFF_SOURCE_RETIRED` at unlock (`installation_storage.cpp:145-146`), so a retired source can never construct `w.signer`, and `BindOnceSigner::resign` cannot run there. That part of the claim holds.

The `rebroadcast` RPC, however, does not need an unlocked wallet. It sends cached signed wires straight from disk:

- `rebroadcast` (`wallet_rpc_history.cpp:290-313`) checks only that a chain client exists, that the node reports the wallet's chain, and that the wallet has synced to the node tip. It has no `require_unlocked` and no installation-state check.
- `replay_payments` (`wallet_replay.cpp:235`) refuses a locked wallet only when a recovery ticket or a handoff-receiver ticket is present. A retired *ordinary* source keeps its ordinary `device.ticket`, so it gets past this check.
- `load_pending_wires(w)` (`wallet_replay.cpp:239`) returns every `pending/*.wire`. For each wire that is applicable in the domain, not yet included, signature-valid and unexpired, the loop calls `w.chain->broadcast(wire)` (`wallet_replay.cpp:294-303`). With no signer, the `autosave_vault` call before the broadcast is skipped (`if (w.signer && !recovering)`).

`retire_handoff` (`handoff_retirement.cpp:61-84`) writes the `Retired` record and locks the wallet. It does not remove or fence `pending/`. The same wires are also exported to the receiver in the handoff package (`handoff_replay.cpp:collect_handoff_wires`).

## Attack Scenario and Steps

1. Installation A has a bound, broadcast, unconfirmed payment P. Its signed wire is cached at `<A datadir>/pending/<txid>.wire` (`PreparedSpend::broadcast`, `wallet_spend.cpp:202-211`).
2. The operator runs `stagehandoff` → `retirehandoff` on A and `activatehandoff` on B. A is locked and can no longer unlock (`HANDOFF_SOURCE_RETIRED`).
3. A's daemon keeps running, or is restarted, against the same datadir. Any caller with A's RPC cookie (the operator, a script, the desktop UI's "resend" button) calls `rebroadcast`. A broadcasts P's exact bytes.

**Attack Requirements and Assumptions:**
- Access to the retired source's walletd RPC (operator cookie). This is the operator or software acting on their behalf, not an outside attacker.
- No new signature is produced. The broadcast bytes are the same bytes B also holds and may broadcast. The digest is the bound digest, and the signature is the byte-identical one already released before retirement.

## Impact on Users

None for one-time-key safety. No leaf signs a second message, and no secret material leaves the process. In operational terms, the design wanted the retired source to fall silent so that only the activated receiver decides when to rebroadcast. Here the old installation can still push P. P's inputs stay reserved at B until expiry plus the release margin, or until a conflicting spend is buried D deep, so B cannot have spent them under a fresh leaf while P is still valid. Once B has released them, P is invalid (expired or conflicted) and the node rejects it.

This is a divergence between the code and the stated design rationale, and a gap in the sub-property as written. The rationale assumes that "Replay" includes rebroadcasting cached bytes. The code treats Replay as regenerating a signature (`resign`) and leaves cached-wire broadcast ungated.

## Technical Details / Code Analysis

`wallet/walletd/src/wallet_replay.cpp:228-239`:
```cpp
std::vector<ReplayResult> replay_payments(WalletContext& w, uint64_t tip, std::optional<std::string> requested_txid) {
  ...
  if (!w.signer && (has_recovery_ticket(w.keys_dir) || has_handoff_receiver_ticket(w.keys_dir)))
    throw JSONRPCError(RPC_WALLET_UNLOCK_NEEDED, "Open the wallet to verify its signing role and the recorded batch");
  // A loose signed wire cannot establish its journal paths or the fixed destination.
  const bool recovering = w.signer && w.signer->recovery_destination();
  auto targets = recovering ? decltype(load_pending_wires(w)){} : load_pending_wires(w);
```

`wallet/walletd/src/wallet_replay.cpp:294-303`:
```cpp
    if (w.signer && !recovering)
      autosave_vault(w, false, true);
    bool threw = false;
    std::string msg;
    try {
      w.chain->broadcast(wire);
```

`wallet/walletd/src/installation_storage.cpp:145-146` (reached only from unlock/registration):
```cpp
  if (record.data[1] == Retired)
    throw std::runtime_error("HANDOFF_SOURCE_RETIRED: the source has permanently transferred signing authority");
```

The `rebroadcast` handler (`wallet_rpc_history.cpp:290-313`) calls `replay_payments` without `require_unlocked(w)` and without reading the installation record.

## Reproduction

None (no build tools in this environment). To confirm: in a walletd functional test, run `stagehandoff` / `retirehandoff` on source A with one cached pending wire. Restart A's daemon on the same datadir without unlocking, call `rebroadcast`, and check that the test node receives `sendrawtransaction` with the cached bytes and the result status is `resent` or `pending`. Expected per the paper: refusal with `HANDOFF_SOURCE_RETIRED`.

## Recommendations

In `replay_payments` (or the `rebroadcast` handler), read the signing installation record for this seed and network, and refuse when its state is `Retired`. That needs the seed, so an alternative is a datadir-local, seed-independent retirement marker written by `retire_handoff`. Another option is to move or delete `pending/*.wire` on the source after `retirehandoff`, since the receiver already gets them through `collect_handoff_wires`. Or state explicitly in the paper and wallet spec that only signature regeneration is refused on a retired installation, and that cached-wire rebroadcast stays allowed.

## Validation Information
