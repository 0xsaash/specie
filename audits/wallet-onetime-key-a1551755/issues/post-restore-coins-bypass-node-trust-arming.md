# After a Tier-2 restore, coins received later are signed without the node-trust arming, although their leaf choice depends on the same unverified scan

**Severity**: Low
**Impact**: A node that hid part of the wallet's history during a seed-only (Tier-2) restore can make the restored wallet sign leaf 0 of a change address that already signed on the real chain. The spend is of a post-restore coin, so it goes through without `allow_recovery_risk` and without any warning. The node operator then holds two signatures under one WOTS+ leaf and can forge spends of that address's coins.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_coins.cpp:44-46,84-92,240-253` (`coin_pre_recovery`, `spends_withheld_risk`, `guard_withheld_risk`), `wallet/walletd/src/wallet_scan.cpp:120-143` (Tier-2 stride limited to `idx <= highest_index`), `wallet/core/src/key_manager.cpp:293-302` (`adopt_recovered` sets `change_active_ = highest touched + 1`), `wallet/core/src/recovery.cpp:96-124` (gap limit 1)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 97 (Restore, rollback and recovery from lost state)
**Violates security property:** `security-properties.md#restore-rollback-and-recovery-from-lost-state/restored-coins-with-possible-prior-signatures-are-quarantined` (also `#chain-data-and-node-trust-cannot-cause-leaf-reuse`)
**In scope of audit?** Yes

## Description
`restore-trust-model.md` accepts that a seed-only restore takes its fence, floor, tip and quarantine from one node with no cross-check. A lying node "makes all four read empty at once", and "the restored wallet could then sign with a leaf the real chain shows as already used". The wallet's stated mitigation is to refuse pre-restore coins unless the user passes `allow_recovery_risk=true` after verifying the node independently (`guard_withheld_risk`). The warning text says: "Coins received after the restore are unaffected."

That statement is true only for an honest node. The node-trust risk is about which leaf an address signs with, not which coin is spent. The arming gate, however, is keyed on coin height (`coin_pre_recovery`: `coin.height <= recovered_height`).

Some addresses get their leaf fence only from the restore scan:
- the address after the last node-visible touched index, which `adopt_recovered` makes the next change address (`change_active_ = index + 1`);
- any address the node hid (the scan stops at the first untouched index, gap limit 1).

These addresses get no fence and no Tier-2 stride. The stride covers only `idx <= rr.highest_index`, and the next change index is beyond it. Their cursor starts at leaf 0. A coin that arrives there after the restore is spent with no arming and no warning.

## Attack Scenario and Steps
1. On the real chain the victim's old device used change addresses 0..5 (dense allocation). Change address 5 received coins and signed spends at leaves 0..k.
2. The victim restores the seed with `importmnemonic sole_device=true` while the wallet talks to an attacker-controlled node. Examples: a remote node, or an unprivileged local process that has bound the node's loopback RPC port while the real node is down. That node serves a consistent chain that omits every transaction touching change index 5 (no proof of work is checked; see "Receiving" in `restore-trust-model.md`).
3. The scan finds change indices 0..4 and stops at 5. It applies fence + 1024 to 0..4 and sets `change_active_ = 5`, with no fence for 5.
4. The victim sends a payment (from a post-restore deposit, or from pre-restore coins after arming). The change goes to change address 5.
5. Later the victim spends that change coin. `coin_pre_recovery` is false (the height is above `recovered_height`), so `guard_withheld_risk`, `guard_inputs_no_pending_spend` and the quarantine do not apply. `next_leaf_for(1, 5)` returns 0. The wallet signs leaf 0 of change address 5 over a new digest.
6. The attacker, who also received that broadcast, now has two distinct messages under `(change 5, leaf 0)`. It forges a spend of the coins at change address 5 on the real chain, relaying in place of (or racing) the victim's transaction.

**Attack Requirements and Assumptions:**
- The adversary controls the node the wallet uses during the restore scan and afterwards. This is in the audit's threat model. The local variant needs only an unprivileged process on the same host binding the node's RPC port.
- The victim performs a Tier-2 restore (a documented flow) and keeps using the wallet.
- The design documents the node-trust limitation. This finding is that the documented mitigation does not cover the leaves it is meant to protect, and the user is told the opposite.

## Impact on Users
Key disclosure and theft of the coins at the affected address, with no prompt that would have led the user to verify the node first. With an honest node the code is safe: an address the honest chain shows as untouched has never signed.

## Technical Details / Code Analysis
`wallet/walletd/src/wallet_coins.cpp:44-46,84-92`:
```cpp
bool coin_pre_recovery(const WalletContext& w, uint64_t coin_height) {
  return w.recovered_height >= 0 && int64_t(coin_height) <= w.recovered_height;
}
...
bool spends_withheld_risk(const WalletContext& w, const Tx& tx) {
  for (const auto& in : tx.inputs)
    if (coin_warns_withheld(w, in.coin))   // coin_pre_recovery && !vault_cleared
      return true;
```
`wallet/walletd/src/wallet_scan.cpp:122-136` strides only `idx <= rr.highest_index` for each branch.

`wallet/core/src/key_manager.cpp:299-301`:
```cpp
      change_roots_[key.index] = owner;
      change_active_ = std::max(change_active_, key.index + 1);
```
The next change output therefore lands on the first index the node reported as untouched. `next_leaf_for` takes the maximum of a tree cursor of 0, no bindings, a high-water of 0 and an observed floor of 0, and returns 0.

The warning string (`wallet_coins.cpp:36-37`) says "Coins received after the restore are unaffected."

## Reproduction
None. Suggested test: use a `ChainClient` mock that hides every transaction touching change index `h+1` from a real history in which `h+1` signed leaf 0. Run `rescan restore=true`, make one send, mine `D` blocks, then spend the change coin. Assert that the wallet signs `(1, h+1, 0)` without `RECOVERY_RISK_NOT_ARMED`.

## Recommendations
- After a Tier-2 restore, key the arming requirement on the signing address rather than the coin. For example: require `allow_recovery_risk` for any spend whose leaf at an address comes only from the restore scan (no surviving local or vault binding), or keep the gate up until an operator acknowledges independent node verification once per restore.
- Also apply the safety stride to the next allocated index on each branch (the first index the scan reports untouched). Treat it as touched for fencing purposes, since dense allocation makes it the next address to be used.
- Correct the "unaffected" statement in `RECOVERY_WARNING` and `restore-trust-model.md`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
