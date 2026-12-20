# Input reservations are keyed by commitment, so a later coin with the same commitment as a spent one is unspendable for about 2,144 blocks

**Severity**: Info
**Impact**: After the wallet spends a coin, any later coin at a different slot with the same commitment (for example a customer paying the same invoice twice) is excluded from every spend path, including sweeps, until the earlier spend's expiry height plus 128 blocks has passed. The coin is frozen for about 2,144 blocks, not lost.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_spend.cpp:93-100,139-145` (`guard_inputs_unused`, `on_reserved`), `wallet/walletd/src/wallet_coins.cpp:94-107` (`coin_bound_in_replay`, `coin_committed`), `wallet/walletd/src/wallet_coins.cpp:145-167` (`exclude_pending`, `unattended_pool`), `wallet/walletd/src/wallet_coins.cpp:169-221` (`release_expired_freezes`), `wallet/core/src/binding.cpp:36-46` (`has_input_reservation`), `wallet/walletd/src/wallet_rpc_sweeps.cpp:260-263` (`sweepowner` pool), `wallet/walletd/src/wallet_payment_plan.cpp:106-110,148-149`
**Found by agent:** sub-property-auditor, batch = security-properties.md line 130 (label A: "Planted outputs and sweeps")
**Violates security property:** `security-properties.md#transaction-construction-retry-and-re-broadcast-never-re-sign-a-leaf/signed-transaction-content-is-fixed-reproducible-and-includable/planted-outputs-and-sweeps` ("track coins by slot so equal commitments are recoverable")
**In scope of audit?** Yes, as a spec deviation with a temporary availability effect. No leaf is reused and nothing is permanently stranded.

## Description
The wallet spec (`#ws-equal-commitments-by-slot`) says a wallet that tracks coins by slot "MAY recover all instances and MUST NOT reject distinct-slot inputs solely because their commitments match."

`CoinTracker` does track by slot: `coins_` is a multimap from commitment to one `Coin` per (height, tx position, txid, vout), and each `Coin` carries its slot (`coin_tracker.cpp:85-112`). The reservation layer above it does not. Three sets and checks are keyed by commitment alone:
- `w.used_coins` (`std::set<Hash>`), filled with every input commitment when a binding is reserved (`wallet_spend.cpp:139-145`);
- `w.pending_spends`, filled at broadcast (`wallet_spend.cpp:208-209`);
- `BindOnceSigner::has_input_reservation(commitment, …)`, which matches any binding whose replay inputs contain that commitment (`binding.cpp:36-46`).

`coin_committed(w, c)` returns true if any of these holds for `c.commitment` (`wallet_coins.cpp:99-107`). That excludes the coin from `exclude_pending`/`unattended_pool` (payments, consolidation, bridge locks, the twin auto-sweep), from coin control (`COIN_ALREADY_COMMITTED`), from `sweepowner`'s pool, and `guard_inputs_unused` throws `COIN_FROZEN` for it.

`used_coins` is not cleared when the spend confirms. `sync_logged` clears only `pending_spends` (`wallet_scan.cpp:229-233`). `used_coins` loses `C` only in `release_expired_freezes`, once every binding that spent `C` has `expiry_height ≤ tip − 128` and `live_count(C) > 0` (`wallet_coins.cpp:191-213`). `has_input_reservation` likewise ignores a binding only after `expiry ≤ tip − 128`. With `EXPIRY_DELTA_BLOCKS = 2016`, a coin with a recently spent commitment stays frozen for up to about 2,144 blocks after the spend was signed, even though that spend confirmed long before.

## Attack Scenario and Steps
**Honest trigger.**
1. The wallet issues an invoice. `createinvoice` fixes `(amount, owner, salt)`, so every payment of it creates the same commitment `C`.
2. The customer pays. The coin `C@s1` confirms, and the wallet later spends it in transaction `T`. `used_coins` now contains `C`.
3. The customer pays the same invoice again (a double payment or retry). A new coin `C@s2` confirms at the same address.
4. Until `T.expiry_height + 128`, `C@s2` is shown as in flight and is refused by `send`, coin control, `consolidate` and `sweepowner`. Afterwards `release_expired_freezes` releases `C` and the coin becomes spendable under a fresh leaf.

**Adversarial trigger.** The chain is transparent, so anyone can pay a copy of any of the victim's already-spent coins (same amount, owner and salt). The attacker gives away the coin's full value to freeze it, so this only delays the victim's use of the attacker's own gift.

**Attack Requirements and Assumptions:**
- No attacker is needed for the honest trigger. Its effect is a delay, not a loss.
- The freeze clears only if the earlier binding is still in `w.signer->bindings()`. This run found no binding pruning in the wallet, so it does clear today.

## Impact on Users
A duplicate payment is not spendable for about 2,144 blocks, with no explanation other than "in flight". If the address enters its end-of-life band in the meantime, the coin can only leave through a later sweep. No key is reused. This is a deviation from the `#ws-equal-commitments-by-slot` MUST that the coin tracker otherwise meets.

## Technical Details / Code Analysis
Reservation keyed by commitment (`wallet/walletd/src/wallet_spend.cpp:93-100,139-145`):
```cpp
static void guard_inputs_unused(const WalletContext& w, const Tx& tx) {
  guard_complete_inputs(w, tx);
  for (const auto& in : tx.inputs)
    if (w.used_coins.count(in.coin.commitment) || coin_bound_in_replay(w, in.coin.commitment))
      throw JSONRPCError(RPC_WALLET_ERROR,
                         "COIN_FROZEN: an input is reserved for an earlier spend. ...");
}
...
    reservation.on_reserved = [&] {
      for (const auto& input : tx.inputs)
        w.used_coins.insert(input.coin.commitment);
```
Exclusion from every pool (`wallet/walletd/src/wallet_coins.cpp:99-107`):
```cpp
bool coin_committed(const WalletContext& w, const Coin& c) {
  ...
  return w.pending_spends.count(c.commitment) != 0 || w.used_coins.count(c.commitment) != 0 ||
         coin_bound_in_replay(w, c.commitment);
}
```
Release only after expiry plus margin (`wallet/walletd/src/wallet_coins.cpp:191-200`):
```cpp
  auto consider = [&](const Hash& c) {
    auto it = latest_expiry.find(c);
    if (it == latest_expiry.end() || unprovable.count(c))
      return;
    if (it->second > settled_expiry_height(tip))
      return;
    if (w.tracker->live_count(c) == 0)
      return;
    release.push_back(c);
  };
```
The signer's per-commitment check (`wallet/core/src/binding.cpp:36-46`) matches `replay.inputs` by commitment value, and a binding stays in force until `expiry_height ≤ tip − 128`.

Recovery-installation variant (not verified in this run): `PreparedSpend::recovery` also adds input commitments to `used_coins` (`wallet_spend.cpp:189-193`). If recovery bindings are not returned by `w.signer->bindings()`, `latest_expiry` never contains those commitments, and a later equal-commitment coin at an evacuated seed would stay frozen for good. A follow-up should check where `sign_recovery_leaf` records its bindings.

## Reproduction
None (no build environment). A walletd functional test on regtest: create an invoice, pay it from a second wallet, mine `D` blocks, spend the coin, mine until it confirms, then pay the same invoice again and mine `D` blocks. Assert that `listcoins` shows the second coin as in flight and `send` with coin control returns `COIN_ALREADY_COMMITTED`. Then mine to `T.expiry + 128` and assert that the coin becomes spendable.

## Recommendations
- Key `used_coins`, `pending_spends` and the replay-reservation check by coin instance (commitment plus slot, or the binding's recorded `input_slots`) rather than by commitment alone.
- At minimum, drop a commitment from `used_coins` as soon as every instance that the binding's `input_slots` named is seen spent at confirmation depth, instead of waiting for expiry.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
