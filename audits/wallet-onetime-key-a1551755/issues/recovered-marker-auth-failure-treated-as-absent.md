# A `recovered.marker` that fails authentication is ignored as if absent; a valid `origin.fresh` then makes a restored wallet Tier 0

**Severity**: Info
**Impact**: Hint-quality fragility. A restored wallet loses its pre-restore quarantine, settle hold and pre-restore spend guard if two conditions hold together: its restore marker is damaged or fails the network or MAC check, and an authentic `origin.fresh` bound to the current high-water hash is present. That combination is not reachable through any code path found today. Safety depends on an adjacent invariant: every write of the marker removes `origin.fresh`.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_recovery_markers.cpp:330-371` (`load_recovered`), `:311-328` (`resolve_no_restore_marker`), `:61-74` (`persist_recovered`)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 227 (Integrity and provenance of on-disk signing state)
**Violates security property:** `security-properties.md#integrity-and-provenance-of-on-disk-signing-state/authentication-failure-is-treated-as-tampering-not-absence`
**In scope of audit?** Yes

## Description
The child property says that an authenticated marker which fails verification must block the dependent operation, not be read as missing where absence is the permissive state. `load_recovered` (unlocked branch) does this:

1. If `recovered.marker` exists and `read_network_marker` accepts it, set `recovered_height`. This makes the wallet a Tier-1/Tier-2 restore.
2. Otherwise log "ignoring an unauthenticated or mis-domained recovered.marker" and **continue exactly as if the file were absent**:
   - if `restore.pending` exists, set `provenance_unknown` (restrictive);
   - else call `resolve_no_restore_marker`. If `origin.fresh` authenticates and its payload equals the current `highwater.last_scanned_hash`, return with `recovered_height = -1` and `provenance_unknown = false`. That is Tier 0, a wallet that was never restored, and the most permissive state.

With `recovered_height < 0`, these gates turn off:
- `coin_pre_recovery` and `coin_settling` (`wallet_coins.cpp:44-49`), and with them `coin_quarantined`;
- `guard_inputs_no_pending_spend` (`wallet_coins.cpp:255-257`);
- the settle wait in `single_device_topology`.

These gates protect coins whose keys may have signed before the restore from a second signature.

The path is safe today only because of these facts:
- `persist_recovered` and `restore_from_mnemonic` remove `origin.fresh` whenever they write a restore marker (`wallet_recovery_markers.cpp:70-73`, `wallet_restore.cpp:256-257, 326-329`).
- `persist_origin_fresh` refuses to write while `recovered_height >= 0` (`:292`).
- `origin.fresh` is bound to the high-water hash, which a restore rewrites.

The removals ignore their `error_code` and do not sync the directory. Nothing at load time treats a present-but-invalid marker as tampering.

`has_restore_history_gap` partly compensates: it checks `has_state_file(recovered_path)`, so payment-ID idempotency and handoff staging still see a gap. The coin quarantine and settle logic, however, read only `recovered_height`.

## Attack Scenario and Steps
No attacker-reachable path was found. Each of these would put the wallet in the state:
- The removal of `origin.fresh` in `persist_recovered` fails silently (the `ec` is ignored). Later, `recovered.marker` is damaged, for example by disk corruption or by a partial restore of a few files from a backup. `origin.fresh` would also still have to match the current high-water hash, which a restore normally changes.
- A future change writes `origin.fresh` for a restored wallet or stops removing it.

**Attack Requirements and Assumptions:**
- Two independent faults on private files, or a future regression. This is not a current exploit.

## Impact on Users
None demonstrated. If the state were reached, a restored wallet would treat pre-restore coins as unrestricted. The Tier-2 fence and chain floors would still apply, but the settle hold and the pre-restore spend guard would not.

## Technical Details / Code Analysis
`wallet/walletd/src/wallet_recovery_markers.cpp:336-361`:
```cpp
  const bool have_marker = specie::wallet::read_file(w.recovered_path, raw) && !raw.empty();
  if (w.km) {
    if (have_marker) {
      auto payload = read_network_marker(w, raw, RCVR_MAGIC);
      if (payload) { ... w.recovered_height = std::stoll(s); return; ... }
      wlog(LogLevel::Info, "unlock",
           "ignoring an unauthenticated or mis-domained recovered.marker (bad MAC or wrong magic)");
    }
    if (std::error_code ec; std::filesystem::exists(restore_pending_path(w), ec)) {
      w.provenance_unknown = true; ... return;
    }
    resolve_no_restore_marker(w);   // may return with provenance_unknown == false
    return;
  }
```
`:315-321`:
```cpp
  if (specie::wallet::read_file(w.origin_fresh_path, raw) && !raw.empty()) {
    auto p = read_network_marker(w, raw, FRSH_MAGIC);
    ...
    if (bound_ok)
      return;                       // Tier 0, provenance known
  }
  w.provenance_unknown = true;
```
By contrast, the sibling `load_vault_synced` throws on a present-but-misshapen `vault.synced` (`:384-385`), and a planted creation sentinel sets `provenance_unknown` (`wallet_unlock.cpp:156-180`).

## Reproduction
None. To confirm, write a unit test: create a wallet that has a valid `origin.fresh` bound to its high-water hash, write a `recovered.marker` with a corrupted MAC, then call `load_recovered` and assert `recovered_height == -1 && !provenance_unknown`. The current code should produce exactly that.

## Recommendations
In `load_recovered`, when `have_marker` is true and verification fails, set `provenance_unknown = true` and return. Do not fall through to `resolve_no_restore_marker`. Optionally have `persist_recovered` check the result of removing `origin.fresh` and sync the directory.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
