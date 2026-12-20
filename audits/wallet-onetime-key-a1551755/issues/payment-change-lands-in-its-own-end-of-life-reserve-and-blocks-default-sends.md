# Payment change is routed into the end-of-life reserve that the same payment opens, then blocks default sends, and the only exit is the CLI-only `sweepowner`

**Severity**: Info
**Impact**: After a change address has signed 48,128 times, the wallet's consolidated balance sits at an address that ordinary payments and consolidation refuse to spend ("address is SWEEP-ONLY"). Default sends keep picking that coin and failing. Desktop users have no button or documented procedure to move it. Nothing is lost and no leaf is reused, but funds are unavailable until an operator finds the RPC-help-only `sweepowner`.
**Validation Status**: Plausible
**Location**: `wallet/core/src/key_manager.cpp:197-216` (`active_change_index`, `peek_change`, `commit_change_address`); `wallet/walletd/src/wallet_payment_plan.cpp:135-150` (change owner and unfiltered pool); `wallet/core/src/tx_builder.cpp:50-55` (largest-first selection); `wallet/core/src/binding_sign.cpp:26-31,85-90` (`require_spend_leaf`); `wallet/walletd/src/wallet_spend.cpp:119-131,149-153` (`commit_change`, only `DisasterLeafReserved` mapped for sweeps); `wallet/walletd/src/wallet_rpc_sweeps.cpp:223-278` (`sweepowner`); `wallet/ui/src/rpc/client.ts` (no `sweepowner`); `wallet/docs/operator-guide.md`, `wallet/docs/restore-trust-model.md` (no end-of-life sweep procedure)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 136 / 138 ("Late-arriving coins remain spendable", "Change and receive addresses are wallet-owned and discoverable")
**Violates security property:** `security-properties.md#no-operation-strands-funds-the-user-controls/funds-are-paid-only-to-addresses-the-wallet-controls-and-will-find/change-and-receive-addresses-are-wallet-owned-and-discoverable` (failure mode "Change is sent to an address at or near its reserve"); also `#…/retired-and-exhausted-addresses-keep-a-spend-path/late-arriving-coins-remain-spendable` ("defined operator procedure")
**In scope of audit?** Yes. The main property says no operation strands funds the user controls. This is a temporary strand with an exit that is defined only in RPC help.

## Description
Change concentrates at the active change address `c`. Each payment funded from `c` sends its change back to `c`. `KeyManager::active_change_index` moves to `c+1` only when the tree cursor of `c` is already at or past `SWEEP_LEAF_BEGIN = 48,128`:

```cpp
// wallet/core/src/key_manager.cpp:197-201
uint32_t KeyManager::active_change_index() {
  uint32_t idx = change_active_;
  if (tree_for(1, idx).cursor() >= SWEEP_LEAF_BEGIN)
    idx += 1;
  return idx;
}
```

The check runs before signing. Take the payment that spends from `c` at leaf 48,127:
1. `plan_tx` → `peek_change()`. The cursor is 48,127, so the change owner is `c` (`wallet_payment_plan.cpp:137`).
2. `PreparedSpend::sign` → `commit_change` confirms that the last output equals `peek_change().owner`, which is still `c` (`wallet_spend.cpp:122-125`).
3. `bind_inputs` → `next_leaf_for(1,c) = 48,127` → `require_spend_leaf(48127,false)` passes. The transaction signs, and the cursor of `c` becomes 48,128.
4. The change, normally the whole remaining balance, confirms at `c`, which is now inside its end-of-life reserve.

This meets `wr:exhaust` item 1 to the letter. When `c` was handed out, 1,025 unused leaves remained, which is at least R. But the outcome is fixed: the wallet's largest coin is now sweep-only. Afterwards:
- The payment pool is `tracker->spendable` minus quarantined and pending coins (`wallet_payment_plan.cpp:143-146`). Nothing removes coins whose owner's next leaf is in the reserve. `TxBuilder::build` sorts by amount, largest first (`tx_builder.cpp:50-55`), so every default `send` selects the coin at `c`. `bind_inputs` then throws `AddressSweepOnly` ("address is SWEEP-ONLY: this leaf is reserved for an end-of-life sweep to a fresh address"). Nothing is burned, because the throw happens before `reserve`, but the payment fails. The same applies to `consolidate`, whose round 0 includes the coin.
- `AddressSweepOnly` is not mapped to an RPC error naming the exit. `PreparedSpend::sign` maps only `DisasterLeafReserved` for owner sweeps (`wallet_spend.cpp:149-153`).
- The only exit is `sweepowner <address>` (`wallet_rpc_sweeps.cpp:223-278`), described only in RPC help. The desktop UI client has no `sweepowner` wrapper and no screen calls it. `operator-guide.md` and `restore-trust-model.md` describe no end-of-life sweep procedure. They say only that "a sweep to the wallet's change address can also use leaves 48,128–49,151".

## Attack Scenario and Steps
This is not an adversarial attack. It is a deterministic outcome of normal use that the sub-property's failure mode describes.
1. A merchant or agent wallet pays out frequently. Change accumulates at change index `c`, and most payments spend from `c`.
2. The 48,128th payment from `c` signs leaf 48,127 and returns its change to `c`.
3. The next `send` from the desktop UI or an agent fails with "address is SWEEP-ONLY". Every later `send` without coin control fails the same way, because the coin at `c` is the largest.
4. A desktop user can work around it only with coin control, which excludes the coin but leaves it stuck, or by finding `specie-wallet-cli sweepowner <c>` from RPC help.

**Attack Requirements and Assumptions:**
- No attacker is needed. 48,128 payments from one change address is reachable for high-volume or agent wallets.
- An attacker could bring it forward only through the already-filed floor issues (`address-reserve-checks-use-tree-cursor-not-effective-next-leaf`, `node-fabricated-spend-permanently-raises-leaf-floor`). Those are not re-filed here.

## Impact on Users
Payments stop working until an operator runs a CLI-only RPC. No funds are lost and no one-time key is reused. `sweepowner` moves up to 32 coins per reserve leaf to `c+1`.

## Technical Details / Code Analysis
- `wallet/core/src/key_manager.cpp:204-216`: `peek_change()` returns `change_root_for(active_change_index())`. `commit_change_address()` sets `change_active_ = active_change_index()` and persists it.
- `wallet/walletd/src/wallet_payment_plan.cpp:135-146`: `change_owner = pc.owner`. The pool is not filtered by leaf band.
- `wallet/core/src/binding_sign.cpp:26-31`:
  ```cpp
  static void require_spend_leaf(uint64_t leaf, bool sweeping_out) {
    if (leaf >= DISASTER_LEAF_BEGIN) throw DisasterLeafReserved();
    if (leaf >= SWEEP_LEAF_BEGIN && !sweeping_out) throw AddressSweepOnly();
  }
  ```
  It is called per input address in `bind_inputs` (`:85-90`) with `sweeping_out = false` for payments and consolidation.
- `wallet/walletd/src/wallet_rpc_sweeps.cpp:263-278`: `sweepowner` selects up to `MAX_INPUTS` coins at the owner and signs one `OwnerSweep` to `peek_change()`, which is `c+1` once `c`'s cursor is at or past 48,128.
- The UI: `grep sweepowner wallet/ui/src` finds nothing. `Settings.tsx` exposes only the disaster recovery preview.

## Reproduction
None (no build in this container). A regtest test: set a change tree's cursor to 48,127 with `apply_leaf_fence(1,c,48127)`, fund `c` with one large coin, and call `send` for a small amount. Assert that the change output's owner is `c` and that `c`'s cursor is then 48,128. Then call `send` again without coin control. It currently fails with `AddressSweepOnly`. `sweepowner c` succeeds.

## Recommendations
- In `active_change_index`, rotate when the transaction being planned spends from `c` and would leave `c` with no ordinary leaves. Equivalently, compare `cursor + 1` with `SWEEP_LEAF_BEGIN` when `c` is among the inputs, so change never lands in a reserve the same transaction opens.
- Exclude coins at owners whose effective next leaf is in the reserve from default payment and consolidation selection. Surface them as "sweep required", and map `AddressSweepOnly` to an RPC error that names `sweepowner` and the address.
- Add an end-of-life sweep action to the desktop UI, and document the procedure in `operator-guide.md`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
