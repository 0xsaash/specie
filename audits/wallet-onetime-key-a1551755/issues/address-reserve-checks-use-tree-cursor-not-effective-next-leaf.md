# Address rotation, change selection and sweep exhaustion checks read the tree cursor alone, not the effective next leaf

**Severity**: Low
**Impact**: Once an address's effective next leaf has been raised into the end-of-life or disaster band by the high-water record, a chain-observed floor or imported bindings, the wallet still hands that address out as the receive address and keeps routing every payment's change and every end-of-life sweep to it. Funds sent there can then leave only by sweep, or, if the floor is in the disaster band, only by Tier-2 re-restore or disaster evacuation.
**Validation Status**: Plausible
**Location**: `wallet/core/src/key_manager.cpp:112-127` (`leaves_remaining_at`, `active_receive_at_reserve`, `active_receive_address`), `wallet/core/src/key_manager.cpp:197-216` (`active_change_index`, `peek_change`, `commit_change_address`); callers `wallet/walletd/src/wallet_payment_plan.cpp:137`, `wallet/walletd/src/wallet_spend.cpp:119-131`, `wallet/walletd/src/wallet_rpc_sweeps.cpp:65,196,256`, `wallet/walletd/src/wallet_rpc_receive.cpp:44,136`; compare `wallet/core/src/binding.cpp:152-188` (`next_leaf_for`) and `wallet/walletd/src/wallet_signer_setup.cpp:361-370` (floor provider)
**Found by agent:** sub-property-auditor, batch = security-properties.md "Leaf cursor and next-leaf selection" children (label B: "Next-leaf rule is consistent across code paths and documents")
**Violates security property:** `security-properties.md#leaf-cursor-and-next-leaf-selection/next-leaf-rule-is-consistent-across-code-paths-and-documents`; consequence under `#no-operation-strands-funds-the-user-controls`
**In scope of audit?** Yes

## Description
The wallet has one function that computes the next leaf for a new binding, `BindOnceSigner::next_leaf_for`. It takes the maximum of the range low bound, one past the highest bound leaf, the tree (handle) cursor and the floor provider. The floor provider returns the maximum of the authenticated high-water value and the chain-observed floor. This matches the spec's rule (`#ws-next-leaf-selection`, `#ws-anti-rollback-floor`).

Wallet Rule `wr:exhaust` (`#ws-wr-exhaust`, wallet spec `specie-wallet-spec.tex` lines 830-837) also requires the wallet to "stop handing out an address for new receipts while a reserve of at least R unused leaves remains" and to keep the end-of-life reserve for sweeps. Every code path that applies this rule decides "how many unused leaves remain" from the **tree cursor alone**:

- `KeyManager::active_receive_address` rotates the receive address only when `tree_for(0, active_).cursor() >= SWEEP_LEAF_BEGIN`.
- `KeyManager::active_receive_at_reserve` reports `at_reserve` from the tree cursor.
- `KeyManager::active_change_index` (used by `peek_change` and `commit_change_address`) moves to the next change index only when `tree_for(1, idx).cursor() >= SWEEP_LEAF_BEGIN`.
- `sweepowner` refuses with `OWNER_EXHAUSTED` only when `leaves_remaining_at` (the tree cursor) is 0.

The tree cursor moves only when this installation signs (`XmssTree::sign_at`) or applies a fence (`KeyManager::apply_leaf_fence`, called only from `adopt_recovered` and handoff `materialize`). Three lower bounds raise the effective next leaf without moving the tree cursor:
1. the chain-observed floor, which `sync_logged` → `collect_observed_leaves` → `checkpoint_highwater` persists into `keys/highwater` on every sync;
2. bindings merged from a vault (`import_vault`, `load_own_vault` → `adopt_bindings`);
3. a high-water value carried in from elsewhere.

If any of these lifts an address's effective next leaf to `SWEEP_LEAF_BEGIN` (48,128) or above, `next_leaf_for` correctly refuses ordinary signing there. The reserve logic, however, still treats the address as fresh.

This does not cause leaf reuse. The signing gate is correct. The two code paths simply disagree about where the address's cursor is, and the disagreement routes new funds to an address the signer will refuse to spend from normally.

## Attack Scenario and Steps
Precondition: the effective next leaf of the active change address `(1, c)` (or the active receive address `(0, r)`) exceeds its tree cursor and is in the sweep or disaster band. Three in-scope ways to get there:
- **Lying node** (already filed as `node-fabricated-spend-permanently-raises-leaf-floor`, Low). The node serves one fabricated block that attributes a spend at `leaf_index = 65535` to the change address. Change owners are public: every payment's change output shows them on chain. `collect_observed_leaves` raises `high_water[(1,c)]` to 65,536 and persists it.
- **Second installation of the same seed** (a user mistake that is in scope). It spends from the address at high leaves. Those spends are observed within this device's whole-tree range and raise the floor.
- **Vault import of bindings** at high leaves on that address, from another writer.

Then:
1. The user sends a payment. `plan_tx` calls `peek_change()` → `active_change_index()`. The tree cursor of `(1,c)` is still low, so `(1,c)` is chosen as change. `PreparedSpend::sign` → `commit_change` keeps it. The inputs come from other addresses, so signing succeeds and the change output lands at `(1,c)`.
2. The user later tries to spend that change. `bind_inputs` → `next_leaf_for(1,c)` returns ≥ 48,128 → `AddressSweepOnly`, or ≥ 49,152 → `LeafRangeExhausted`.
3. `sweepowner` on `(1,c)` passes the `OWNER_EXHAUSTED` pre-check, because the tree cursor is not exhausted. In the disaster-band case it fails at signing.
4. Steps 1-3 repeat for every later payment, because nothing ever advances the tree cursor of `(1,c)`. End-of-life sweeps of other addresses (`sweep_selected`, `wallet_rpc_sweeps.cpp:65`, and the twin-sweep path at `:196`) also send their whole balance to `(1,c)`.

The same applies to the receive address. `getnewaddress` keeps returning `(0,r)` and reports `at_reserve=false`. Rotation also needs an on-chain receipt, which the attacker can pay.

**Attack Requirements and Assumptions:**
- A floor-raising event, as above. The lying-node variant needs only control of the node the wallet syncs from, which the audit's adversary has.
- No further attacker action: the wallet routes the funds itself.

## Impact on Users
After the precondition, every later payment's change and every end-of-life sweep goes to an address the wallet cannot spend from ordinarily. With a disaster-band floor, those coins can leave only through Tier-2 re-restore or a disaster-recovery evacuation to a fresh seed. The wallet gives no warning at address issuance; the problem only shows up as a refusal when the user tries to spend. This amplifies the stranding impact of the existing lying-node issue from "coins already at the address" to "all future change". No one-time key is reused.

## Technical Details / Code Analysis
Signing gate, full lower-bound set (`wallet/core/src/binding.cpp:168-185`):
```cpp
const uint64_t handle_cursor =
    std::max<uint64_t>(tree_for_(change, index).cursor(), floor_for_ ? floor_for_(change, index, whole_tree) : 0);
...
const uint64_t cand = std::max<uint64_t>({r.lo, highest_bound ? *highest_bound + 1 : 0, handle_cursor});
```
The floor provider (`wallet/walletd/src/wallet_signer_setup.cpp:361-370`) returns `max(highwater.high_water_for(change,index), tracker->observed_leaf_floor(...))`.

Reserve logic, tree cursor only (`wallet/core/src/key_manager.cpp`):
```cpp
112 uint64_t KeyManager::leaves_remaining_at(uint32_t change, uint32_t index) {
113   const uint64_t cur = tree_for(change, index).cursor();
...
117 bool KeyManager::active_receive_at_reserve() {
118   const auto* tree = load_tree(0, active_, false);
119   return tree && tree->cursor() >= SWEEP_LEAF_BEGIN;
...
123   while (request_rotation || tree_for(0, active_).cursor() >= SWEEP_LEAF_BEGIN) {
...
197 uint32_t KeyManager::active_change_index() {
198   uint32_t idx = change_active_;
199   if (tree_for(1, idx).cursor() >= SWEEP_LEAF_BEGIN)
200     idx += 1;
```
Floors raised without touching the tree (`wallet/walletd/src/wallet_scan.cpp:23-41`, `collect_observed_leaves`; `:251-265`, `sync_logged`): `next.raise(change, index, floor)` followed by `checkpoint_highwater`. `apply_leaf_fence` has only two callers, `KeyManager::adopt_recovered` (`key_manager.cpp:290`) and `materialize` (`handoff_activation.cpp:110`).

Change routing: `wallet_payment_plan.cpp:137` (`auto pc = w.km->peek_change();`), `wallet_spend.cpp:122-125` (`commit_change_address`), `wallet_rpc_sweeps.cpp:65` and `:196` (sweep outputs to `peek_change().owner`), and `wallet_rpc_sweeps.cpp:256` (`OWNER_EXHAUSTED` from `leaves_remaining_at`).

## Reproduction
None. Static analysis only; no compiler is available in this container. To confirm, write a walletcore/walletd unit test that:
1. creates a wallet and allocates change index `c`;
2. sets `w.highwater.hw[{1,c}] = 49152` through `checkpoint_highwater`, or injects a tracker observation at leaf 49,151 for `(1,c)` and runs `sync_logged`;
3. calls `plan_tx` for an ordinary payment funded from `(0,0)` and asserts the planned change owner is `(1,c)`, which demonstrates the bug;
4. then funds `(1,c)` and asserts that `PreparedSpend::sign` on it throws `LeafRangeExhausted`, and that `sweepowner` passes the `OWNER_EXHAUSTED` pre-check.
The fix is confirmed when step 3 selects `(1,c+1)`.

## Recommendations
Compute "unused leaves remaining" in one place, using the same lower bounds as `next_leaf_for` (tree cursor, high-water, chain-observed floor, highest bound + 1). Use it in `active_receive_address`, `active_receive_at_reserve`, `active_change_index` and `sweepowner`'s exhaustion check. For example, expose a `BindOnceSigner::effective_cursor(change, index)` that does not throw on exhaustion, and pass it into KeyManager's rotation decisions. Alternatively, after `checkpoint_highwater` raises a floor, call `KeyManager::apply_leaf_fence` so the tree cursor never lags the durable floor.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
