# One unverified, unconfirmed block from the node permanently raises an address's leaf floor into the reserved bands

**Severity**: Low
**Impact**: A lying node, or a local process that impersonates it on the loopback RPC port, serves one fabricated block. That block attributes a spend with a high `leaf_index` to any of the wallet's addresses. The wallet persists that floor in its authenticated high-water record at once and never lowers it, even after the block disappears or the user switches to an honest node. The address loses all ordinary and end-of-life signing, so its coins can leave only through Tier-2 re-restore or disaster evacuation.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/real_chain_client.cpp:340-352` (leaf index taken from an unverified signature), `wallet/core/src/coin_tracker.cpp:121-128` (`process_block`), `wallet/walletd/src/wallet_scan.cpp:23-41,224-268` (`collect_observed_leaves`, `sync_logged` → `checkpoint_highwater`), `wallet/core/src/leaf_cursor.cpp:14-26` (`observed_leaf_floor_in`), `wallet/walletd/src/wallet_signer_setup.cpp:361-370` (floor provider)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 108 (Chain-data and node trust cannot cause leaf reuse)
**Violates security property:** `security-properties.md#chain-data-and-node-trust-cannot-cause-leaf-reuse/chain-observed-leaf-floors` (floor raised from a spend that is neither confirmed nor verified), and `#no-operation-strands-funds-the-user-controls/freezes-and-quarantines-have-an-exit`
**In scope of audit?** Yes

## Description
The spec defines the anti-rollback floor as "one plus the highest signing leaf observed in a **confirmed** spend from this address" (`#ws-anti-rollback-floor`), and Wallet Rule `wr:confirm` sets confirmation at depth `D`. The wallet instead takes leaf indices from every block at depth 0:
- `RealChainClient::get_block` deserializes each input signature only to read `leaf_index` and never verifies it (`real_chain_client.cpp:349-351`).
- The wallet checks neither proof of work nor any consensus rule (`restore-trust-model.md`, "Receiving").
- `CoinTracker::process_block` inserts the index into `observed_leaves_` for any input whose claimed `owner` the wallet watches.

On every sync tick, `collect_observed_leaves` computes `observed_leaf_floor` and calls `HighWater::raise`, and `checkpoint_highwater` persists the result. `observed_leaves_` is not cleared on disconnect, and the high-water record only ever increases. A leaf index of 48,127 or more pushes the address into sweep-only mode. An index of 49,151 or more (any disaster-band value, such as 65,535) leaves no ordinary or end-of-life leaf.

Disaster-band indices are also adopted into the signer's recovery-leaf set (`adopt_bindings({}, observed)`). From there they propagate into vault snapshots and handoff packages.

## Attack Scenario and Steps
1. The attacker controls the node the wallet syncs from. In the local variant, it binds the node's RPC port on loopback while the real node is down; the audit's adversary may do this.
2. It serves a correctly linked next block at the tip. The block contains a transaction whose input has `owner = <victim receive or change address>` and a structurally valid signature blob with `leaf_index = 65535`. Victim addresses are known from published invoices and earlier broadcasts.
3. `sync_logged` ingests the block. `collect_observed_leaves` raises `high_water[(change, index)]` to 65,536 and persists it.
4. The attacker withdraws the fake block, or the user reconnects to an honest node. The floor stays.
5. Any spend from that address fails: `next_leaf_for` gives ≥ 49,152, which raises `DisasterLeafReserved` or `LeafRangeExhausted`. `sweepowner` also fails.

**Attack Requirements and Assumptions:**
- Control of, or impersonation of, the wallet's node for a single block. Both are in scope.
- No mining power and no keys are needed, because neither the signature nor the proof of work is checked.

## Impact on Users
The coins at the targeted addresses become unspendable through the ordinary wallet. The only exits are:
- a Tier-2 `sole_device` re-restore into a fresh data directory, which carries a cool-down and withheld-signature risk; or
- a full disaster evacuation to a new seed.

A transient bad node therefore causes permanent damage. This is not leaf reuse (the floor moves up, which is the fail-safe direction), but it strands funds for normal operation and comes from data that was never confirmed or verified.

## Technical Details / Code Analysis
`wallet/walletd/src/real_chain_client.cpp:349-351`:
```cpp
      specie_xmss::WireSignature sig;
      if (specie_xmss::deserialize(in.sig, sig))
        input.leaf_index = sig.leaf_index;
```
`wallet/core/src/coin_tracker.cpp:125-127`:
```cpp
      if (owners_.count(input.owner)) {
        if (input.leaf_index && *input.leaf_index < LEAF_CAPACITY)
          observed_leaves_[input.owner].insert(*input.leaf_index);
```
`wallet/walletd/src/wallet_scan.cpp:35-37` (called from `sync_logged` at lines 250-264):
```cpp
      const auto floor = tracker.observed_leaf_floor(owner, ranges);
      if (floor && !(w.signer && w.signer->recovery_destination()))
        raised |= next.raise(change, index, floor);
```
followed by `checkpoint_highwater` → `highwater_store`. No code path lowers a high-water entry.

## Reproduction
None. Suggested test: use a `ChainClient` mock whose next block contains an input with a watched owner and `leaf_index = 65535` (any deserializable signature). Run one `sync_logged`, then remove the block (reorg). Assert that `highwater.high_water_for(...)` is 65,536 after a restart and that `send` from that address fails.

## Recommendations
- Raise persisted floors only from spends buried at least `D` blocks deep, as the spec says ("confirmed"). Keep depth-0 observations in memory as a temporary block.
- Before using an observed spend's leaf index for the floor, verify the input signature against the owner root (cheap, compared with the harm), or at least require the signed transaction to be self-consistent.
- Consider clamping chain-observed floors at the ordinary band unless the observation is a verified disaster-band signature.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
