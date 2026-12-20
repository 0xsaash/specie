# Thirty-three planted equal-commitment outputs block end-of-life sweeps and disaster evacuation of an address

**Severity**: Medium
**Impact**: For about 33 × FLOOR units, anyone who knows one of a wallet's published addresses can make every coin at that address impossible to move through `sweepowner` or the disaster-recovery evacuation, and can break `consolidate` for the whole wallet. At a retired address, or after device loss, those coins are permanently stranded.
**Validation Status**: Plausible
**Location**: `wallet/core/src/sweep.cpp:50-91` (`select_sweep`), `wallet/core/src/consolidation.cpp:43-64` (`ConsolidationPlanner::plan`), `wallet/core/src/tx_builder.cpp:58-66` (`TxBuilder::build`), `wallet/walletd/src/wallet_spend.cpp:80-91` (`guard_complete_inputs`), `wallet/walletd/src/wallet_rpc_sweeps.cpp:98-118,255-276` (`sweep_ready_twins`, `sweepowner`), `wallet/walletd/src/wallet_rpc_recovery_preview.cpp:110-143` (recovery quote selection)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 133 (No operation strands funds the user controls)
**Violates security property:** `security-properties.md#no-operation-strands-funds-the-user-controls/unsolicited-third-party-outputs-cannot-force-leaf-use-or-strand-funds` (also `#.../coin-selection-and-owner-atomicity-rules-do-not-orphan-coins` and `#.../retired-and-exhausted-addresses-keep-a-spend-path/late-arriving-coins-remain-spendable`)
**In scope of audit?** Yes

## Description
Consensus allows several coins with the same commitment `C = commit(amount, owner, salt)` at different state-tree slots. The wallet spec (§Planted outputs, "Equal commitments") says a slot-tracking wallet "MAY recover all instances and MUST NOT reject distinct-slot inputs solely because their commitments match". It also says coins "exceeding MAX_INPUTS are swept under a subsequent leaf".

The wallet has an all-or-none rule for such "twins": every live instance of a commitment must be spent in the same transaction (`guard_complete_inputs`). With `MAX_INPUTS = 32`, a group of 33 or more twins cannot fit in one transaction. Every selector then throws instead of skipping the group:

- `select_sweep` sorts twin groups first. It throws `TWIN_INPUT_LIMIT` as soon as it meets a confirmed group larger than `MAX_INPUTS` (`sweep.cpp:74-77`), so it selects nothing for that owner.
- `ConsolidationPlanner::plan` throws `runtime_error("TWIN_INPUT_LIMIT ...")` (`consolidation.cpp:62-63`). It runs over the whole unattended pool, so `consolidate` and `consolidationstatus` fail for the entire wallet.
- `TxBuilder::build` throws if the largest-first loop reaches the group (`tx_builder.cpp:63-64`).

Nothing removes or splits the group. No RPC can spend part of it, and the recovery signer runs `guard_complete_inputs` too (`PreparedSpend::recovery` → `guard_inputs_unused`).

A twin group does not need the victim's coin. The attacker sends 33 outputs with identical `(amount = FLOOR_UNITS, owner = victim address, salt = s)` in two transactions (`MAX_OUTPUTS = 32`). All 33 are the victim's coins, and all share one commitment.

## Attack Scenario and Steps
1. Take any address the victim has published (a receive address or invoice).
2. Broadcast two transactions that together create 33 outputs, each `(FLOOR_UNITS = 21000, victim_owner, s)` with the same salt `s`. Cost: 33 × 21000 units plus fees.
3. Wait `D = 6` blocks. Until then, `select_sweep` skips the group as unconfirmed and `exclude_pending` drops it as incomplete. After `D` blocks the group is confirmed and complete.
4. Effects:
   - `sweepowner <victim address>` fails with `TWIN_INPUT_LIMIT` for every coin at that address, including the victim's own large coins. Once the address reaches `SWEEP_LEAF_BEGIN`, ordinary payments raise `AddressSweepOnly`, so `sweepowner` is the only way out and the coins there are stranded.
   - After device loss, the recovery-only installation calls `previewrecoverysweep` for that source. It runs `exclude_pending` (the group is complete, so it stays) and then `select_sweep`, which throws (`wallet_rpc_recovery_preview.cpp:133-143`). That address cannot be evacuated.
   - `consolidate` / `consolidationstatus` throw for the whole wallet.
   - `sweep_ready_twins` (the background auto-sweep) skips groups larger than `MAX_INPUTS` (`wallet_rpc_sweeps.cpp:110`), so it never clears the group either.

**Attack Requirements and Assumptions:**
- No access is needed beyond knowing one published address and paying about 33 × FLOOR units. The spec explicitly lets third parties pay arbitrary outputs to any address, and the audit's adversary may pay "coins with colliding commitments".
- The attacker loses the planted value; it lands, stranded, at the victim's address. This is griefing, but cheap relative to the value it can strand.

## Impact on Users
The coins at an attacked address can still leave through an ordinary `send` only while the address is below its end-of-life reserve, the payment selects other coins, and the builder never reaches the group. Two situations remove that path:
- **Retired addresses.** Once retired, an address can only be emptied by `sweepowner`, which is blocked.
- **Lost device.** Disaster evacuation sweeps per owner with `select_sweep`, which is blocked.

In both cases every coin at the address, the victim's own included, is stranded permanently, and no wallet operation can recover it. Consolidation is also disabled wallet-wide while the group exists.

## Technical Details / Code Analysis
`wallet/core/src/sweep.cpp:66-78`:
```cpp
  std::stable_sort(order.begin(), order.end(), [](const auto* a, const auto* b) {
    if ((a->size() > 1) != (b->size() > 1))
      return a->size() > 1;              // twin groups first
    return a->front().amount > b->front().amount;
  });
  ...
  for (const auto* group : order) {
    if (std::any_of(group->begin(), group->end(), [&](const Coin& c) { return !c.confirmed(tip, CONFIRM_DEPTH_D); }))
      continue;
    if (group->size() > size_t(MAX_INPUTS))
      throw BuildError("TWIN_INPUT_LIMIT: equal-commitment coins exceed MAX_INPUTS");
```
`sweepowner` (`wallet_rpc_sweeps.cpp:255-276`) calls `select_sweep(at, ...)` with no try/catch. `at` is every live, uncommitted coin at the owner.

`wallet/walletd/src/wallet_spend.cpp:80-91` requires every live instance in the same transaction:
```cpp
  for (const auto& [commitment, count] : counts) {
    if (w.tracker->live_count(commitment) != count)
      throw JSONRPCError(RPC_WALLET_ERROR, "TWIN_GROUP_INCOMPLETE: all live instances must be spent together.");
```
`wallet/core/src/consolidation.cpp:57-63` throws for any group larger than `MAX_INPUTS`. The recovery quote (`wallet_rpc_recovery_preview.cpp:121-143`) keeps complete groups through `exclude_pending` and then calls `select_sweep`, converting the `BuildError` into an RPC error.

`CoinTracker::process_block` records each slot separately (`coin_tracker.cpp:103-109`), so all 33 instances are live and `live_count` returns 33.

## Reproduction
None (no build environment). Suggested regtest test: fund a wallet address, then from a second wallet create 33 outputs with identical `(21000, owner, salt)` across two transactions. Mine `D` blocks. Then:
- check that `sweepowner` returns `TWIN_INPUT_LIMIT` and `consolidate` throws;
- force the address to `SWEEP_LEAF_BEGIN` with a test fence and check that the victim's own coin there can no longer be moved;
- in a recovery-only installation, check that `previewrecoverysweep` for that source fails.

## Recommendations
- Treat a twin group larger than the remaining input capacity as a group to skip (`continue`), not a fatal error, in `select_sweep`, `ConsolidationPlanner` and `TxBuilder`.
- Allow a group larger than `MAX_INPUTS` to be spent in slot-addressed batches under successive leaves, as the spec permits. If the all-or-none rule exists to keep slot attribution unambiguous, restrict it to groups that fit in one transaction, and give larger groups an explicit slot-by-slot sweep path, including in the recovery signer.
- Never let attacker-created coins at an owner make the owner's other coins unselectable: exclude foreign twin groups from sweeps unless the operator selects them.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
