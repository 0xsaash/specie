# Receive rotation accepts a one-block, node-reported receipt, so a lost receipt hides the next address from seed restore, and re-allocating that address later signs its leaf 0 again

**Severity**: Low
**Impact**: An address that signed on a previous device can be signed again from leaf 0 after a seed restore. This discloses that WOTS+ key and lets whoever holds the earlier signature forge spends of the address's coins. Until the address is re-allocated, its funds are also invisible to the restored wallet.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_rpc_receive.cpp:24-50` (`receive_address`, `require_receipt`), `wallet/core/src/key_manager.cpp:122-140` (`active_receive_address`), `wallet/core/src/coin_tracker.cpp:33-35,121-128,314-319` (`watch_owner`, observation of spends, `has_chain_receipt`), `wallet/core/src/recovery.cpp:98-112` (gap-limit loop), `wallet/core/src/key_manager.cpp:62-75` (`load_tree`), `wallet/core/src/binding.cpp:152-188` (`next_leaf_for`), `wallet/walletd/src/wallet_signer_setup.cpp:361-370` (floor provider), `wallet/walletd/src/wallet_unlock.cpp:139-146` (the only rewind on a newly watched owner)
**Found by agent:** sub-property-auditor, batch = security-properties.md "Restore, rollback and recovery from lost state" / label D ("Owner discovery covers every touched address")
**Violates security property:** `security-properties.md#restore-rollback-and-recovery-from-lost-state/owner-discovery-covers-every-touched-address` (also `#restore-rollback-and-recovery-from-lost-state/restore-cursor-fence`)
**In scope of audit?** Yes. The property paragraph covers restore from mnemonic, an adversary that controls every node the wallet talks to and can cause reorgs, and "no operation, including recovery, strands funds".

## Description
Seed-only discovery relies on dense allocation. `recover()` stops at the first untouched index (`GAP_LIMIT = 1`). This is only sound if the wallet never allocates receive index `n+1` while index `n` could end up untouched on the real chain. Wallet spec `wr:gap` says: "it MUST NOT allocate index n+1 until index n is retired".

The wallet is more permissive than that in two ways:

1. **Rotation on any receipt.** `rotateaddress` (and the UI Receive "rotate" button) advances `active_` as soon as `CoinTracker::has_chain_receipt` finds one output to the current address. The output need only be in a block that the node currently reports: depth 1, with the block hash supplied by the node. The address does not have to be retired, and the receipt does not have to be final. If that one receipt is later reorged out, or was never real because the node lied, index `n` is untouched on the real chain while index `n+1` has been handed out and used.
2. **No history rescan for a newly allocated address.** When the restored wallet later allocates an address that the restore never discovered, it only calls `w.tracker->watch_owner(owner)`. The tracker records spends (`observed_leaves_`) only for owners it watched when it ingested the block. Nothing rescans history for the new owner: `rewind_scan` runs only at unlock (`wallet_unlock.cpp:139-146`) or on a deep reorg. The new address therefore has no tree file (it is rebuilt fresh at leaf 0), no high-water entry, no binding, and a chain-observed floor of 0. `next_leaf_for` returns leaf 0.

Taken together: after the gap is created, a seed restore does not find address `n+1`. It does not fence `n+1`, does not apply the Tier-2 stride to it, and does not report its coins. When the restored wallet later rotates onto `n+1`, it signs from leaf 0. Those leaves already signed confirmed spends in the earlier life.

## Attack Scenario and Steps
Variant A, lying node (the adversary controls the wallet's node, as the threat model allows):
1. The victim's wallet uses receive index `n` and has published its address. The malicious node serves a block that pays dust to address `n`. The victim clicks "rotate" (or calls `rotateaddress`). `has_chain_receipt` succeeds and `active_` becomes `n+1`.
2. The node switches the wallet back to the real chain, which has no payment to `n`. The wallet handles this as a reorg. Index `n+1` stays active.
3. Real payers fund `n+1`. The victim spends from `n+1`, so leaves `0..k` of `n+1` sign transactions that confirm on the real chain.
4. Later the device is lost. The victim restores from the mnemonic with `sole_device=true` against an honest node. `recover()` reaches index `n`, finds no output and no signature, and stops. Index `n+1` is not touched, fenced or strided. Its coins are not reported (stranded).
5. After the restore the victim rotates again (index `n` receives a payment, then "rotate"). Rotation allocates `n+1` with a fresh tree at cursor 0 and only `watch_owner`, with no rescan.
6. A new payment to `n+1` reaches depth `D`. The victim spends it. `next_leaf_for(0, n+1)` = max(tree cursor 0, high-water 0, tracker floor 0, no bindings) = 0. The coin is post-restore, so no `allow_recovery_risk` arming is needed. The wallet signs leaf 0 of `n+1`, which already signed a confirmed transaction in step 3.
7. Anyone holding both signatures (any chain observer) can derive the WOTS+ chain values and race a forged spend of `n+1`'s coins.

Variant B, no lying node: in step 1 the only receipt at `n` is a payment that a reorg removes, for example a payer who double-spends their own payment in a competing block, or an adversary who mines the block and then orphans it. Steps 2-7 are the same.

**Attack Requirements and Assumptions:**
- Creating the gap needs either control of the wallet's node at the moment the user rotates, or a reorg that drops the only receipt at the current index after a user-initiated rotation. Both are inside the stated adversary model, but the timing is narrow.
- Later, a seed-only restore must happen (user loss or mistake, which is in scope). The restored wallet must then re-allocate `n+1` and spend a coin there before the next unlock or daemon restart. Either event rescans history from genesis with the new owner watched and closes the window. A daemon that stays unlocked can keep the window open for days.
- Leaf reuse happens even if the node used at restore time is honest.

## Impact on Users
The key at a previously used address is disclosed. That address's remaining and future coins can then be stolen. Until the wallet re-allocates the hidden address, its funds are also not recovered by a seed restore. If the address before it never receives again, the funds stay stranded indefinitely.

## Technical Details / Code Analysis
Rotation needs only a receipt that the node currently reports, at depth 1 or more:
```cpp
// wallet/walletd/src/wallet_rpc_receive.cpp:27-38
  auto require_receipt = [&] {
    ...
    const auto owner = w.km->active_root();
    w.tracker->sync(*w.chain, SYNC_CHUNK_BLOCKS, std::chrono::steady_clock::now() + SYNC_WALL_BUDGET);
    const auto count = w.tracker->last_node_count();
    if (w.tracker->has_chain_receipt(owner, *w.chain))
      return;
```
```cpp
// wallet/core/src/coin_tracker.cpp:314-319
bool CoinTracker::has_chain_receipt(const OwnerRoot& owner, ChainClient& chain) const {
  for (const auto& [commitment, coin] : coins_)
    if (coin.owner == owner && coin.height < last_node_count_ && chain.get_block_hash(coin.height) == coin.block_hash)
      return true;
  return false;
}
```
```cpp
// wallet/core/src/key_manager.cpp:122-135
OwnerRoot KeyManager::active_receive_address(const std::function<void()>& require_receipt, bool request_rotation) {
  while (request_rotation || tree_for(0, active_).cursor() >= SWEEP_LEAF_BEGIN) {
    ...
    require_receipt();
    pregenerate_next();
    ++active_;
```
Nothing checks that the receipt is buried beyond the reorg horizon, and nothing checks that index `n` is retired.

Discovery stops at the first untouched index:
```cpp
// wallet/core/src/recovery.cpp:98-112
      int gap = 0;
      for (uint32_t index = 0; gap < gap_limit || ...; index++) {
        ...
        bool touched = !outs.empty() || chain.ever_signed(owner);
        ...
        if (!touched) {
          gap++;
          continue;
        }
```
When the address is allocated later, it is only added to the watch set:
```cpp
// wallet/walletd/src/wallet_rpc_receive.cpp:44-49
  const auto previous = w.km->active_index();
  const auto owner = w.km->active_receive_address(require_receipt, request_rotation);
  if (w.km->active_index() != previous)
    persist_watchonly(w);
  if (w.tracker)
    w.tracker->watch_owner(owner);
```
```cpp
// wallet/core/src/coin_tracker.cpp:33-35
bool CoinTracker::watch_owner(const OwnerRoot& owner) {
  return owners_.insert(owner).second;
}
```
Spend observations are recorded only for owners watched when the block is ingested:
```cpp
// wallet/core/src/coin_tracker.cpp:121-128
    for (uint32_t vin = 0; vin < tx.inputs.size(); ++vin) {
      const auto& input = tx.inputs[vin];
      if (owners_.count(input.owner)) {
        if (input.leaf_index && *input.leaf_index < LEAF_CAPACITY)
          observed_leaves_[input.owner].insert(*input.leaf_index);
```
The tree for the new address is rebuilt at leaf 0 (`key_manager.cpp:67-72`, `load_tree` creates a fresh tree when the file is absent). The floor provider then returns `max(high_water_for = 0, observed_leaf_floor = 0)` (`wallet_signer_setup.cpp:361-370`). The binding map has nothing for the address. So `next_leaf_for` returns `max(r.lo = 0, -, 0) = 0` (`binding.cpp:169-185`). `require_sign_freshness` passes, because the wallet is scanned to the tip. `guard_withheld_risk` does not apply, because the coin's height is above `recovered_height`.

## Reproduction
None (no build environment). Suggested regtest test with a scripted `ChainClient`:
1. On wallet A: mine a block paying address `0/0`, call `rotateaddress`, then invalidate that block. Fund `0/1`, spend from it twice and confirm (leaves 0 and 1 used).
2. Restore wallet B from the same mnemonic with `sole_device=true` against the honest chain. Assert that `0/1` is not in `touched_roots` and that its balance is not reported.
3. On B, fund `0/0`, call `rotateaddress`, fund `0/1`, mine `D` blocks and send from `0/1` without relocking. Assert that the input signature uses leaf 0. That is the bug. Relocking and unlocking before the send should instead give leaf 2.

## Recommendations
- Make rotation require that index `n` is retired (`wr:gap`), or at least that its receipt is buried at depth ≥ the reorg horizon (for example `CONFIRM_DEPTH_D`, better the reorg-tracking depth). Re-check after a reorg, and roll `active_` back if it has not yet been handed out.
- When a new owner is added to the watch set (rotation, change commit, discovered or adopted roots), rescan history for that owner before it can be signed for. One option is to call `rewind_scan()` on any newly watched owner, as unlock does. Another is to run `ScanRecoveryView` for the single owner and raise its high-water to `highest_leaf_used + 1`. Until that rescan completes, refuse `next_leaf_for` for the address.
- Optionally, make seed restore probe a few indices past the first untouched one and warn, without signing, when a later index shows activity.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
