# Tier-2 reclaim cool-down is 128 blocks, not the mempool-expiry window the spec requires, and a visible spend quarantines a coin only while it stays visible

**Severity**: Info
**Impact**: After a sole-device reclaim, a recovered coin can be re-signed about 128 blocks (~21 h) after the restore, while a spend that the lost device signed can stay valid and in relay for up to 2016 blocks (the 336 h mempool expiry and the wallet's own `EXPIRY_DELTA_BLOCKS`). The wallet therefore gives an in-flight spend about one sixteenth of the time the spec requires to surface and raise the leaf floor before the coin's address signs again. This is a verification gap and a spec deviation. Leaf reuse also requires the lost device to have used leaves beyond the 1024-leaf safety stride, so no practical exploit is shown.
**Validation Status**: Plausible
**Location**: `wallet/core/include/specie/wallet/consts.h:28-29` (`RECOVERY_SETTLE_BLOCKS = 128`), `wallet/walletd/src/wallet_coins.cpp:44-62` (`coin_pre_recovery`, `coin_settling`, `settle_blocks_left`, `coin_quarantined`), `wallet/walletd/src/wallet_coins.cpp:222-238` (`guard_inputs_not_quarantined`), `wallet/walletd/src/wallet_coins.cpp:255-283` (`guard_inputs_no_pending_spend`), `wallet/core/src/recovery.cpp:136-147` (`RecoveryResult::quarantined`, never persisted), `wallet/walletd/src/wallet_scan.cpp:204-211` (cool-down anchored at the scan tip), `wallet/walletd/src/wallet_restore.cpp:294-310` (reclaim flow)
**Found by agent:** sub-property-auditor, batch = security-properties.md lines 77–79 and 81 (item C, "Tier-2 sole-device reclaim is gated")
**Violates security property:** `security-properties.md#single-active-ordinary-signer-per-seed/tier-2-sole-device-reclaim-is-gated` ("quarantine of coins with unmatched visible spends, and the cool-down before signing")
**In scope of audit?** Yes

## Description

Wallet spec, Rule `wr:restore`, path 3 (explicit sole-device reclaim, Tier 2), says:

> (ii) Before signing any coin, scan reachable mempools and recent blocks for spends of recovered coins and quarantine any coin with an unmatched visible spend until it confirms to depth $D$ or disappears for longer than the cool-down below.
> (iii) [...] Observe a global first-spend cool-down of at least the network's mempool-expiry and practical-reorg window across the entire recovered set (or hold the delay for every coin not verified across all prior relay paths).

The implementation has a single cool-down constant:

```cpp
// wallet/core/include/specie/wallet/consts.h:28-29
// Blocks a reappeared coin stays unspendable after a restore, bounding the deep-reorg horizon.
inline constexpr uint64_t RECOVERY_SETTLE_BLOCKS = 128;
```

Its comment covers only the reorg horizon. The mempool-expiry part of (iii) is not implemented:

- Node mempool expiry: `node/src/mempool/mempool.hpp:120` `DEFAULT_MEMPOOL_EXPIRY_HOURS{336}`, with `BLOCK_INTERVAL_SECONDS = 600` (`node/src/consensus/consensus_constants.h:24`). That is 2016 blocks.
- The wallet signs every transaction with `expiry_height = tip + EXPIRY_DELTA_BLOCKS` (`consts.h:35`, 2016 blocks), so a spend the lost device signed just before it was lost stays consensus-valid for up to 2016 blocks.

The cool-down is 128 blocks, about 1/16 of either window.

Clause (ii) is also only partly implemented. The recovery scan collects coins with a visible mempool spend into `RecoveryResult::quarantined` (`recovery.cpp:146-147`), but nothing persists or enforces that set. The only enforcement is a point-in-time mempool read at signing time:

```cpp
// wallet/walletd/src/wallet_coins.cpp:255-283 (abridged)
void guard_inputs_no_pending_spend(WalletContext& w, const Tx& tx) {
  if (w.recovered_height < 0)
    return;
  ...
  spent = pending_spend_commitments(*w.chain);   // the node's mempool now
  ...
  for (const auto& in : tx.inputs)
    if (coin_pre_recovery(w, in.coin.height) && spent.count(in.coin.commitment))
      throw JSONRPCError(RPC_WALLET_ERROR, "COIN_QUARANTINED: ...");
}
```

A coin whose visible spend drops out of the node's mempool is released at once, provided the 128-block window has passed and the operator arms `allow_recovery_risk`. The spec requires the spend to stay absent for longer than the cool-down. There is no "disappeared since" timestamp anywhere.

The time-based hold itself is coin-level:

```cpp
// wallet/walletd/src/wallet_coins.cpp:44-62
bool coin_pre_recovery(const WalletContext& w, uint64_t coin_height) {
  return w.recovered_height >= 0 && int64_t(coin_height) <= w.recovered_height;
}
static bool coin_settling(const WalletContext& w, uint64_t coin_height, uint64_t tip) {
  return coin_pre_recovery(w, coin_height) && tip < uint64_t(w.recovered_height) + RECOVERY_SETTLE_BLOCKS;
}
...
bool coin_quarantined(const WalletContext& w, const Coin& c, uint64_t tip) {
  return coin_settling(w, c.height, tip) && !coin_vault_cleared(w, c);
}
```

`recovered_height` is set to the synced tip of the reclaim scan (`wallet_scan.cpp:205-210`). After `recovered_height + 128`, `guard_inputs_not_quarantined` passes. The remaining gate is `guard_withheld_risk`, which a single `allow_recovery_risk=true` flag lifts (`wallet_spend.cpp:111-113`).

## Attack Scenario and Steps

The stride normally separates the new leaf from any leaf the lost device used. The scenario needs the lost device to have gone past that margin, so it is a defense-in-depth gap rather than a direct exploit:

1. Device A signs many spends at address X that never confirm (repeated expiry-and-rebuild cycles, each on a fresh leaf), so its cursor at X is more than 1024 leaves above X's highest on-chain or mempool-visible leaf. The last spend T1, of recovered coin C at leaf L, was handed to a relay or to an attacker who holds it and does not broadcast it to the wallet's node.
2. Device A is lost. The user runs `importmnemonic ... sole_device=true` on device B. The reclaim scan sets X's fence to `floor + 1024 < L` and starts the 128-block cool-down.
3. After 128 blocks (~21 h), with T1 still valid for up to ~2016 blocks, the user arms `allow_recovery_risk=true` and spends C. B's cursor at X reaches L, so B signs a different digest under leaf L.
4. The holder of T1 now has two WOTS+ signatures under leaf L of address X and can forge spends of X's remaining coins.

With the specified cool-down (at least 2016 blocks), T1 expires or confirms before B may spend C. If T1 confirms, it raises the floor at X above L, so B never selects L.

A variant of the same gap: T1 is visible in the node's mempool at scan time, so C is reported as quarantined. T1 is then evicted (size limit or node restart) at block 130. From that moment C is spendable, although the spec keeps it quarantined until T1 has been gone for longer than the cool-down.

**Attack Requirements and Assumptions:**
- A Tier-2 reclaim (operator-confirmed `sole_device=true`), which the spec already treats as hazardous.
- The lost device used more than the 1024-leaf stride of unconfirmed leaves at one address. That is unusual, which is why this is filed as Info.
- The attacker holds or relays the old spend outside the wallet node's mempool, or the node drops it.

## Impact on Users

No practical theft path is shown under normal use, because the 1024-leaf stride is the main protection. The cool-down and quarantine are the spec's second layer for when the stride is not enough, and that layer is about 16 times shorter than specified. The `COIN_SETTLING` and `RECOVERY_WARNING` text tells users the cool-down covers in-flight spends, which is only true for spends that confirm or expire within about 21 hours.

## Technical Details / Code Analysis

- `wallet_restore.cpp:294-310`: the reclaim path sets `provenance_unknown = true`, `restore_fence_applied = false`, `vault_synced = false`, runs `scan_wallet(w, true)` and then `finish_wallet_reclaim`. The scan arms the cool-down by setting `recovered_height = tip` (`wallet_scan.cpp:205-210`).
- `wallet_spend.cpp:110-114`: every ordinary signing path (`send`, `bridge`, `sweepowner`, `consolidate`) calls `guard_inputs_not_quarantined` (time-based, not overridable), `guard_withheld_risk` (overridable by `allow_recovery_risk`), and `guard_inputs_no_pending_spend` (the node's current mempool only).
- `recovery.cpp:136-147`: `r.quarantined` is computed. Its only reader is a count in `wallet_rpc_session.cpp:42`.
- `wallet_scan.cpp:120-143` together with `leaf_cursor.h:43-54`: the 1024-leaf stride is applied over the chain floor. The chain floor includes mempool-visible leaves through `ScanRecoveryView::observe_leaf(…, pending=true)`.

## Reproduction

None (static analysis; no build tools in this container). A test that would confirm it, on regtest with a fake chain client:
1. Restore with `sole_device=true` and record `recovered_height = R`.
2. Advance the fake tip to `R + 129`, keeping a pre-restore coin unspent and the mempool empty.
3. Call `send` with `allow_recovery_risk=true` spending that coin. Expected per spec: refused (cool-down ≥ 2016 blocks). Observed per code: signed.
4. Variant: put a spend of the coin in the fake mempool at scan time, remove it at `R + 130`, and send at `R + 131`. Expected per spec: still quarantined. Per code: signed.

## Recommendations

- Set the Tier-2 first-spend cool-down to at least `max(EXPIRY_DELTA_BLOCKS, mempool-expiry-in-blocks) + practical-reorg window`, or keep a separate reclaim cool-down constant tied to `EXPIRY_DELTA_BLOCKS`. Spec (iii) allows a shorter delay only for coins "verified across all prior relay paths".
- Persist the scan's `quarantined` set (and each later mempool sighting) with a last-seen height, and release a coin only once its spend has been absent for longer than the cool-down or has confirmed to depth D.
- Correct the `RECOVERY_SETTLE_BLOCKS` comment and the user-facing text so they do not claim to cover in-flight spends beyond the reorg horizon.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
