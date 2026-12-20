# Planted equal-commitment pairs make the background twin sweep spend a retired address's end-of-life reserve, one leaf per pair, stranding the holder's coins there

**Severity**: Low
**Impact**: Once an address has reached its end-of-life reserve, a third party who pays about 1,024 equal-commitment pairs to it (roughly 43 coins, most of which the victim receives) can drive the wallet's own background sweep to spend all 1,024 reserve leaves, without any operator action. After that, every coin the holder still has at that address, and every coin that arrives later, is permanently unspendable by the ordinary signer.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_rpc_sweeps.cpp:98-120` (`sweep_ready_twins`), `wallet/walletd/src/wallet_rpc_context.cpp:84-118` (`wallet_sync_tick`, which calls it every 10 s), `wallet/walletd/src/wallet_rpc_sweeps.cpp:47-96` (`sweep_selected`, `SpendKind::OwnerSweep`), `wallet/core/src/sweep.cpp:62-88` (`select_sweep` twin-first ordering), `wallet/core/src/binding_sign.cpp:26-31,83-89` (`require_spend_leaf`, end-of-life leaves allowed for an owner sweep), `wallet/core/src/key_manager.cpp:122-136,197-201` (retirement at `SWEEP_LEAF_BEGIN`), `wallet/core/include/specie/wallet/leaf_cursor.h:32-33` (1,024-leaf reserve)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 124/134/137/142 (label B: "Retired and exhausted addresses keep a spend path")
**Violates security property:** `security-properties.md#no-operation-strands-funds-the-user-controls/retired-and-exhausted-addresses-keep-a-spend-path` (and its child `.../address-retirement-keeps-an-end-of-life-reserve`: "the reserve is sized for the live coins at the address"); also `#no-operation-strands-funds-the-user-controls/unsolicited-third-party-outputs-cannot-force-leaf-use-or-strand-funds` ("never use up an address's end-of-life reserve ... before its coins can be swept")
**In scope of audit?** Yes. The adversary "can pay arbitrary outputs (dust, many coins, coins with colliding commitments) to any address the wallet has published", and the property paragraph requires that no operation strands funds the user controls.

## Description
Each address has 65,536 leaves. Leaves `[0, 48128)` are for ordinary payments, `[48128, 49152)` are the end-of-life (EOL) reserve, which only an owner sweep may use, and `[49152, 65536)` are the disaster band, which the ordinary signer can never use (`leaf_cursor.h:32-33`, `require_spend_leaf` in `binding_sign.cpp:26-31`). Wallet Rule `wr:exhaust` (`#ws-wr-exhaust`) says coins left after exhaustion are permanently unspendable. It requires the reserve to be sized "≥ ⌈n / MAX_INPUTS⌉ plus headroom for n live coins at the address". `#ws-sweep-atomicity-batching` says a wallet "SHOULD batch planted coins rather than sweep individually so k planted coins consume ⌈k / 32⌉ leaves rather than k".

The wallet keeps one receive address and one change address in use until their tree cursor reaches 48,128 (`key_manager.h:6-9`, `active_receive_address`, `active_change_index`). So an address normally enters its reserve while it still holds coins. With the change address this is certain. The payment that signs leaf 48,127 at change address `c` routes its own change back to `c`, because `active_change_index` checks the cursor before signing (`key_manager.cpp:197-201`; `plan_tx` → `peek_change`). From then on, the coins at `c` can leave only through an owner sweep, one EOL leaf per sweep transaction of at most 32 inputs.

Two parts of the sweep machinery let a third party spend that reserve:

1. **The background twin sweep signs one planted group per leaf, with no operator decision.** `wallet_sync_tick` runs `sweep_ready_twins` after every caught-up sync, every `SYNC_TICK_INTERVAL_MS = 10000` ms (`main.cpp:495`, `wallet_rpc.hpp:266`). `sweep_ready_twins` (`wallet_rpc_sweeps.cpp:98-120`) collects every commitment with more than one live instance from `unattended_pool`. It takes the first complete group of at most 32 and signs an `OwnerSweep` of **that group alone**: `select_sweep(group, ...)` and then `sweep_selected` → `PreparedSpend::sign(..., SpendKind::OwnerSweep, ...)`. `OwnerSweep` is the one kind that may draw end-of-life leaves (`sign_tx(..., allow_reserve = true)`, `bind_inputs` → `require_spend_leaf(leaf, sweeping_out = true)` for every input address other than the sweep target). The function does not check whether the owner is in its reserve, how many reserve leaves remain, or whether the owner holds other coins. Each tick spends one leaf on one planted pair.
2. **Manual sweeps take twin groups before the holder's coins.** `select_sweep` sorts every group of size > 1 ahead of all singletons, whatever their value (`sweep.cpp:65-69`), then fills up to `MAX_INPUTS`. With 16 or more planted pairs present (or one planted group of 32), each `sweepowner` call fills all 32 inputs with planted coins and sweeps none of the holder's coins. This contradicts the header's own contract, "Take the most valuable subset" (`sweep.h:28-30`).

A third party can create equal-commitment outputs at any published owner. The commitment is `C(a, owner, s)` and the payer chooses `s`. Consensus allows distinct-slot coins with equal commitments (`#ws-equal-commitments-by-slot`). The `DuplicateNewCommitment` reject code exists in `node/consensus/ledger.hpp:232` but nothing enforces it.

## Attack Scenario and Steps
Precondition: an address `X` of the victim's wallet has its effective next leaf in `[48128, 49152)` and holds the holder's coins. Ways to get there:
- **Natural use.** A busy wallet (merchant, exchange, an agent with delegated payments) makes its 48,128th spend from the active change address `c`. The change of that payment lands at `c`, which is now in its reserve. Often this is the wallet's main balance.
- **Lying node** (already filed: `node-fabricated-spend-permanently-raises-leaf-floor`, `address-reserve-checks-use-tree-cursor-not-effective-next-leaf`). This raises a published address's floor into the reserve.

Attack:
1. The attacker learns `X`. Change and receive owners are visible on chain in every transaction's outputs.
2. The attacker sends 64 transactions, each with 32 outputs: 16 pairs, each pair two outputs of `(FLOOR = 21000, X, s_i)` with a fresh `s_i` per pair. That makes 1,024 complete twin pairs at `X`. Each output satisfies the multi-output floor. The cost is 1,024 × 42,000 units ≈ 43 coins plus the attacker's fees.
3. Six blocks later, every pair is "complete and ready" (`spendable` requires every twin at `CONFIRM_DEPTH_D`). On each sync tick, `sweep_ready_twins` sweeps one pair from `X` to the current change address. `plan_sweep_amounts`: value 42,000 > fee ceiling 14,723 + security fee + FLOOR. Each sweep binds the next EOL leaf of `X`. Roughly 1,024 ticks later (about 3 hours at 10 s per tick), `next_leaf_for(X)` returns 49,152. `require_spend_leaf` then throws `DisasterLeafReserved` for every further sweep of `X`.
4. The holder's coins at `X` are now unspendable by this installation. `send` refuses them with "address is SWEEP-ONLY" while in the reserve, and with `DisasterLeafReserved` afterwards. `sweepowner` fails the same way. Every later payment to `X` (a stable address that payers are told is "safe to reuse", `getnewaddress` help text) is stranded too.

If the holder notices and calls `sweepowner` during step 3, the twin-first ordering takes 16 planted pairs per sweep before any of the holder's coins. The holder still gets through after about 64 sweeps unless the attacker used 32-coin groups. With 32-coin groups (about 688 coins, mostly received by the victim) every manual sweep is consumed by a planted group as well. The desktop UI has no owner-sweep action at all (`wallet/ui/src` calls no `sweepowner`; `coinControlSend.ts:93` only recognizes its error codes), and a delegated-payment agent cannot call `sweepowner`. Unattended installations do nothing in step 3.

**Attack Requirements and Assumptions:**
- The attacker needs only to know `X`, which is on chain, and to pay about 43 coins. Most of that value ends up at the victim's new change address, so the attack is griefing, not theft.
- It is realistic only when `X` holds more than the attacker's outlay and the holder does not sweep `X` in the hours after the pairs confirm. Change addresses of busy wallets meet the first condition at retirement. Unattended or UI-only wallets meet the second.
- No key reuse and no signing-gate bypass is needed: every signature is a fresh bind-once leaf.

## Impact on Users
The holder's coins at a retired address are permanently stranded for the ordinary signer. The only remaining route is a disaster-recovery evacuation of the seed from a recovery-only installation, which the documents describe as a loss-of-device procedure. Future payments that payers keep sending to the stable address are lost the same way. The victim receives most of the attacker's outlay, so the net loss is the stranded balance minus about 28 coins.

## Technical Details / Code Analysis
Background tick (`wallet/walletd/src/wallet_rpc_context.cpp:84-108`):
```cpp
bool wallet_sync_tick(WalletContext& w, int64_t interval_ms) {
  ...
    const uint64_t reached = sync_logged(w, SYNC_TICK_BUDGET);
  ...
    if (!capped) {
      try {
        sweep_ready_twins(w, reached);
```
Twin auto-sweep, one group per call, no reserve check (`wallet/walletd/src/wallet_rpc_sweeps.cpp:98-120`):
```cpp
void sweep_ready_twins(WalletContext& w, uint64_t tip) {
  if (!w.km || !w.signer || w.signer->recovery_destination() || !w.serialize_signed || !w.salts ||
      !w.tracker->duplicate_commitments() || backup_pending(w))
    return;
  std::map<Hash, std::vector<Coin>> groups;
  for (const auto& coin : unattended_pool(w, tip))
    if (w.tracker->live_count(coin.commitment) > 1)
      groups[coin.commitment].push_back(coin);
  ...
  for (const auto& [commitment, group] : groups) {
    if (group.size() != w.tracker->live_count(commitment) || group.size() > size_t(MAX_INPUTS))
      continue;
    const auto outputs = sweep_output_count(group.front().amount * group.size());
    const auto selected = select_sweep(group, tip, outputs, base_fee);
    if (selected.size() == group.size()) {
      refresh_signing_replicas(w);
      sweep_selected(w, selected, group.size(), tip, base_fee, false);
      return;
```
`sweep_selected` signs with `SpendKind::OwnerSweep` (`wallet_rpc_sweeps.cpp:81`). `PreparedSpend::sign` passes `kind == SpendKind::OwnerSweep` as `allow_reserve` (`wallet_spend.cpp:146`), and `bind_inputs` then allows sweep-band leaves for the input address (`binding_sign.cpp:83-89`):
```cpp
    const auto leaf = next_leaf_for(change, index);
    require_spend_leaf(leaf, sweep_change_index && !(change == 1 && index == *sweep_change_index));
```
Twin-first ordering (`wallet/core/src/sweep.cpp:65-69`):
```cpp
  std::stable_sort(order.begin(), order.end(), [](const auto* a, const auto* b) {
    if ((a->size() > 1) != (b->size() > 1))
      return a->size() > 1;
    return a->front().amount > b->front().amount;
  });
```
Reserve and band constants (`wallet/core/include/specie/wallet/leaf_cursor.h:32-33`): `DISASTER_LEAF_BEGIN = LEAF_CAPACITY - 16384`, `SWEEP_LEAF_BEGIN = DISASTER_LEAF_BEGIN - 1024`. Change retirement checks the cursor before signing (`wallet/core/src/key_manager.cpp:197-201`):
```cpp
uint32_t KeyManager::active_change_index() {
  uint32_t idx = change_active_;
  if (tree_for(1, idx).cursor() >= SWEEP_LEAF_BEGIN)
    idx += 1;
  return idx;
}
```
Nothing between the planted coins and the EOL leaf compares the number of reserve leaves left with the holder's live coins at the owner, or limits third-party-triggered sweeps.

Earlier runs noted the auto-sweep (`runs/sub-properties/2026-12-20-1445.md`, Notes) and judged it economically bounded for the 48,128-leaf normal band ("tens of thousands of such pairs"). At an address already in its reserve the bound is 1,024 pairs, which is what makes this concrete. Related but distinct: `planted-twin-group-over-max-inputs-blocks-sweep-and-evacuation` (a group larger than 32 makes `select_sweep` throw).

## Reproduction
None yet (no compiler in this container). A walletd functional test would confirm it: on regtest, set the change address's tree cursor to 48,128 with `apply_leaf_fence`, leave one holder coin there, then mine 16 twin pairs to it from a second wallet and advance 6 blocks. Run `wallet_sync_tick` 17 times and assert that the cursor of `(1, c)` reaches 48,144 and that the holder coin is still unspent. Then call `sweepowner` with 16 or more pairs remaining and assert that the swept inputs are all planted coins. A unit test of `select_sweep` with 16 pairs and one large singleton would show the ordering on its own.

## Recommendations
- Do not auto-sweep twin groups at an owner whose next leaf is in the end-of-life band. More generally, do not auto-sign for third-party coins without an operator decision. Where an auto-sweep is kept, batch every ready group at the owner (and the holder's coins) into one sweep, as `#ws-sweep-atomicity-batching` asks.
- In `select_sweep`, order by value (or put the holder's own coins first) instead of twin groups first, so a manual sweep always moves the most valuable coins.
- When an address enters its reserve, alert the operator and offer a one-step sweep in the UI. Keep the reserve leaves for sweeps that include the holder's coins.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
