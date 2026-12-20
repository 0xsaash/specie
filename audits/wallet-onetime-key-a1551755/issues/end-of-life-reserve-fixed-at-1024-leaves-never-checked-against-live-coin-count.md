# The end-of-life reserve is a fixed 1,024 leaves and is never compared with the number of live coins at the address

**Severity**: Low
**Impact**: An address that reaches its end-of-life band while holding more than about 32,768 sweepable coins cannot sweep all of them before its reserve runs out. The coins left over, which are the smallest ones because sweeps take the largest first, become permanently unspendable by the ordinary signer. Nothing warns the holder, rotates the address early, or consolidates in time.
**Validation Status**: Plausible
**Location**: `wallet/core/include/specie/wallet/leaf_cursor.h:32-33` (`DISASTER_LEAF_BEGIN`, `SWEEP_LEAF_BEGIN`), `wallet/core/src/key_manager.cpp:117-140` (`active_receive_at_reserve`, `active_receive_address`), `wallet/core/src/key_manager.cpp:197-201` (`active_change_index`), `wallet/core/src/binding_sign.cpp:26-31` (`require_spend_leaf`), `wallet/core/src/sweep.cpp:50-90` (`select_sweep`), `wallet/core/src/tx_builder.cpp:51-71` (largest-first payment selection), `wallet/walletd/src/wallet_rpc_sweeps.cpp:255-278` (`sweepowner`), `wallet/walletd/src/wallet_rpc_receive.cpp:141-168` (`getnewaddress` help)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 135 (label D: "Address retirement keeps an end-of-life reserve")
**Violates security property:** `security-properties.md#no-operation-strands-funds-the-user-controls/retired-and-exhausted-addresses-keep-a-spend-path/address-retirement-keeps-an-end-of-life-reserve` ("the reserve is sized for the live coins at the address")
**In scope of audit?** Yes. The main property requires that no operation strands funds the user controls, and the adversary may pay "many coins" to any published address.

## Description
Wallet Rule `wr:exhaust` (`specie-wallet-spec.tex:829-837`, `#ws-wr-exhaust`) requires a wallet to:

1. stop handing out an address for receipts while a reserve of at least `R` unused leaves remains;
2. "Size R ≥ ⌈n / MAX_INPUTS⌉ plus headroom for n live coins at the address (fixed R = 1024 RECOMMENDED)";
3. restrict the reserve to sweeps.

The wallet implements items 1 and 3 with a constant. `SWEEP_LEAF_BEGIN = DISASTER_LEAF_BEGIN − 1024` (`leaf_cursor.h:33`), and retirement happens only when the tree cursor reaches it (`key_manager.cpp:119,123,199`). No code path ever counts the live coins at an address and compares the count with the leaves left. In particular:

- **Retirement depends on spends only.** The receive address rotates when `tree_for(0, active_).cursor() >= SWEEP_LEAF_BEGIN`, that is, after 48,128 signatures. The number of coins received there plays no part. `getnewaddress` tells callers the address "is STATIC and safe to reuse ... the same address may receive any number of payments" (`wallet_rpc_receive.cpp:144-147`).
- **Ordinary payments leave small coins behind.** `TxBuilder::build` selects the largest coins first (`tx_builder.cpp:52-56`) and stops as soon as the target is covered. A busy receive address therefore accumulates its smallest receipts, and nothing consolidates them before the address enters the reserve.
- **Each reserve leaf sweeps at most 32 coins.** `select_sweep` caps the selection at `MAX_INPUTS` (`sweep.cpp:76-79`), and each `sweepowner` call binds one leaf. With 1,024 reserve leaves, at most 32,768 coins can leave the address after retirement. Twin groups lower that number, because each group must fit whole in one sweep and is placed first (already filed, see below).
- **After the reserve, nothing remains.** Once the next leaf reaches 49,152, `require_spend_leaf` throws `DisasterLeafReserved` for every ordinary and sweep path (`binding_sign.cpp:26-31`). `sweepowner` reports coins it did not take only as `stranded_coins` (`wallet_rpc_sweeps.cpp:94`).

So the spec's MUST, `R ≥ ⌈n/32⌉ + headroom`, holds only while `n ≤ 32,768 − 32·headroom`. The wallet takes the RECOMMENDED fixed value and never checks the MUST.

## Attack Scenario and Steps
**Honest operation (no attacker).**
1. A merchant, donation page or mining payout uses the wallet's stable receive address `X`, as the help text invites. It receives many small payments.
2. The wallet pays out with largest-first selection. Over time the address makes 48,128 spends, each taking the largest coins needed, while small receipts pile up.
3. When the 48,128th spend is signed, `X` enters its end-of-life band holding `n` small live coins. If `n > 32,768`, the operator can run `sweepowner` 1,024 times and still leave `n − 32,768` coins (the smallest ones) at `X` for ever.

**Adversarial variant.**
1. The attacker learns `X` (it is on chain).
2. Shortly before or after `X` enters its reserve, the attacker pays more than 32,768 coins of value slightly above the holder's smallest coins to `X` (31 outputs per transaction, about 1,060 transactions).
3. The holder's large coins are still swept first, because `select_sweep` orders singletons by value. The attack mainly strands the attacker's own gifts and the holder's coins that are smaller than the attacker's. It is griefing with a cost of at least 32,768 times the value of the holder coins it strands, so it is not economical against valuable coins. The honest path above is the realistic one.

**Attack Requirements and Assumptions:**
- Honest path: a high-volume address with many small receipts, which `getnewaddress` explicitly allows. No attacker is needed.
- Adversarial path: knowledge of `X` and an outlay larger than the value it strands. Combined with twin groups (filed separately), the per-leaf throughput drops and the cost falls.

## Impact on Users
Coins beyond the reserve's sweep capacity are permanently unspendable by the installation that holds the seed. The only remaining route is a disaster-recovery evacuation from a recovery-only installation, which the documents describe as a loss-of-device procedure and which needs a fresh seed. The wallet gives no warning before the address enters its reserve, and none when the reserve cannot cover the coins there.

## Technical Details / Code Analysis
Band constants (`wallet/core/include/specie/wallet/leaf_cursor.h:31-33`):
```cpp
// Half-open bands per address: payments, end-of-life sweeps, then disaster recovery.
inline constexpr uint64_t DISASTER_LEAF_BEGIN = LEAF_CAPACITY - 16384;
inline constexpr uint64_t SWEEP_LEAF_BEGIN = DISASTER_LEAF_BEGIN - 1024;
```
Retirement trigger, cursor only (`wallet/core/src/key_manager.cpp:117-127`):
```cpp
bool KeyManager::active_receive_at_reserve() {
  const auto* tree = load_tree(0, active_, false);
  return tree && tree->cursor() >= SWEEP_LEAF_BEGIN;
}

OwnerRoot KeyManager::active_receive_address(const std::function<void()>& require_receipt, bool request_rotation) {
  while (request_rotation || tree_for(0, active_).cursor() >= SWEEP_LEAF_BEGIN) {
```
The change branch is the same (`key_manager.cpp:197-201`). Sweep capacity per leaf (`wallet/core/src/sweep.cpp:76-79`):
```cpp
    if (group->size() > size_t(MAX_INPUTS))
      throw BuildError("TWIN_INPUT_LIMIT: equal-commitment coins exceed MAX_INPUTS");
    if (sel.size() + group->size() > size_t(MAX_INPUTS))
      continue;
```
End of the reserve (`wallet/core/src/binding_sign.cpp:26-31`):
```cpp
static void require_spend_leaf(uint64_t leaf, bool sweeping_out) {
  if (leaf >= DISASTER_LEAF_BEGIN)
    throw DisasterLeafReserved();
  if (leaf >= SWEEP_LEAF_BEGIN && !sweeping_out)
    throw AddressSweepOnly();
}
```
A search of `wallet/core` and `wallet/walletd` finds no code that relates `live_count`, `coins()` or the number of coins at an owner to `SWEEP_LEAF_BEGIN`, `leaves_remaining_at`, or the rotation decision.

Related, already filed (different root causes, same child property):
- `third-party-twin-groups-consume-retired-address-end-of-life-reserve` (the background twin sweep and twin-first ordering spend the reserve one planted group per leaf);
- `planted-twin-group-over-max-inputs-blocks-sweep-and-evacuation` (a group larger than 32 blocks every sweep);
- `address-reserve-checks-use-tree-cursor-not-effective-next-leaf` (the retirement check reads the wrong cursor).

This issue is about the sizing rule itself: even with all three fixed, a fixed `R = 1024` with no count check can be exceeded by an address's honest coin count.

## Reproduction
None (no build environment in this container). A unit-level check: create an address, add 33,000 confirmed coins of 30,000 units each to the tracker, fence the tree cursor to `SWEEP_LEAF_BEGIN`, then run `sweepowner` until `OWNER_EXHAUSTED`/`DisasterLeafReserved`. Assert that 232 coins remain unspent and that no step warned beforehand. A regtest variant can use a reduced `LEAF_CAPACITY` test build to keep the counts small.

## Recommendations
- Track the live coin count per address. Retire (rotate) an address, or at least warn, when `⌈n/32⌉ + headroom` approaches the leaves left before `DISASTER_LEAF_BEGIN`, not only when the cursor reaches `SWEEP_LEAF_BEGIN`.
- Before an address enters the reserve, consolidate its small coins with normal-band leaves, or alert the operator to do so.
- Document in the operator guide that a stable receive address should be rotated by coin count as well as by spends, and fix the spec text of `wr:exhaust` item 2 so the MUST and the RECOMMENDED fixed value no longer conflict.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
