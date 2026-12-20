# No monitoring or key-disclosure alarm while a suspect pre-restore coin's spend is confirming (verification gap)

**Severity**: Info
**Impact**: After a Tier-2 restore, the user can arm a spend of a suspect coin. The wallet then does not watch for the competing spend that would show a withheld signature being used, and raises no alarm. Only the user, by hand, can notice that the key was disclosed while other coins at the address can still be moved.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_coins.cpp:27-42,240-253` (`RECOVERY_WARNING`, `guard_withheld_risk`), `wallet/walletd/src/wallet_rpc_payment.cpp:281-308` (`send` returns after broadcast), `wallet/walletd/src/wallet_scan.cpp:224-268` (`sync_logged`: no comparison of observed spends against the wallet's own bindings)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 97 (Restore, rollback and recovery from lost state)
**Violates security property:** `security-properties.md#restore-rollback-and-recovery-from-lost-state/restored-coins-with-possible-prior-signatures-are-quarantined/suspect-coin-spends-are-monitored`
**In scope of audit?** Yes

## Description
Wallet spec §Withheld signatures: "A wallet SHOULD ... monitor mempools for a competing spend during the confirmation window, and raise a key-disclosure alarm if one appears."

The implementation only tells the user to do this. `RECOVERY_WARNING` says "watch for a competing spend of the same input (its appearance CONFIRMS disclosure)". A search for disclosure alarms finds only that string. `guard_inputs_no_pending_spend` checks the mempool once, before signing.

After broadcast, nothing compares later mempool or block spends of the same input, or other spends at the same `(owner, leaf)`, against the wallet's own binding. The tracker records `observed_leaves_` without checking whether an observed spend at a bound leaf carries a different transaction ID from the binding's digest. That comparison would detect a forgery or competing signature directly.

This is a verification gap. It does not cause leaf reuse, but without it the user is not warned at the one moment a disclosed key can still be acted on (by sweeping the rest of the address's coins through a fresh leaf or evacuating).

## Attack Scenario and Steps
1. After a Tier-2 restore, the user arms `allow_recovery_risk` and consolidates a suspect coin at leaf L′.
2. An adversary holding a withheld signature from the old device at L′ broadcasts a competing forged spend.
3. The wallet logs nothing and raises no alarm. The user does not sweep the other coins at that address before the forger moves them too.

**Attack Requirements and Assumptions:** an adversary with a withheld signature (the scenario the spec's §Withheld signatures describes).

## Impact on Users
Delayed or missed detection of key disclosure. Severity Info: the requirement is a SHOULD and is detection-only.

## Technical Details / Code Analysis
`wallet/walletd/src/wallet_coins.cpp:33-34` (warning text only). `sync_logged` (`wallet_scan.cpp:224-268`) reconciles `pending_spends` against spent coins and raises floors, but never compares `coin.spent_txid` with the bound digest for that coin's inputs.

## Reproduction
None.

## Recommendations
In `sync_logged` and the mempool reads, flag any observed spend of a coin, or any observed signature at a bound `(owner, leaf)`, whose txid differs from the bound digest. Raise a persistent key-disclosure alarm and offer an immediate sweep or evacuation of the owner.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
