# Registration into a full bridge registry is a local fault natively but a reject everywhere else

**Severity**: Info
**Impact**: When the registry is full (2^30 leaves), the node poisons its engine on a registration. It should reject the block, as it already does for the matching nullifier-tree case and as the circuit does (unsatisfiable). Today the case is unreachable, so it is safe by accident.
**Validation Status**: Plausible
**Location**: `node/consensus/registry_tree.hpp:register_chain` (lines 145-160), `node/src/chainstate/bridge_state.cpp:RegisterChain` (146-151) and `ApplyBlock` (lines ~585-600), `node/src/chainstate/block_commit.cpp` (lines 162-185), `node/src/chainstate/coin_state_commit_sink_graft.cpp` (385-386)
**Found by agent:** sub-property-auditor, batch = security-properties.md "Bridge operation agreement" children (Release / Bridge tree insertion / Bridge root composition) and "Capacity-class agreement" child (Capacity load)
**Violates security property:** `security-properties.md#bridge-operation-agreement/bridge-tree-insertion-agreement` (capacity exhaustion)
**In scope of audit?** Yes (reject-reason agreement where it changes accept/reject handling)

## Description
The two indexed trees handle a full tree differently on the native side:

- **Nullifier tree.** `NullifierTree::insert` returns `UINT64_MAX` when `H >= 2^30`. `apply_releases` maps this to `ReplayedNullifier`, and `BlockCommit::Connect` maps that to `BRIDGE_MISMATCH`, a block reject.
- **Registry.** `RegistryTree::register_chain` also returns `UINT64_MAX` when `H >= 2^30`. But `BridgeState::RegisterChain` turns this into `false`, and `ApplyBlock` records it as `ApplyError::Internal`. Connect maps `Internal` to `RELEASE_VERIFY_UNAVAILABLE`, which the commit sink turns into `ENGINE_POISONED`. The node treats a consensus-determined condition (the parent registry is full) as a local fault.

In-circuit, `BridgeBlock24Air` cannot satisfy a registration into a full tree. `ALLOC_IDX` must equal a 30-bit Merkle index (`MB_IDX` at row 30). It must also be one more than another 30-bit index (row 62). The slot must be empty in `MID_ROOT` and slot `ALLOC_IDX-1` must hold a non-zero leaf. When all 2^30 slots are occupied, no such slot exists. So the circuit says "invalid" and the native node says "local fault, halt".

## Attack Scenario and Steps
There is no reachable attack today:
- `MAX_BRIDGE_PROOFS = 32` bridge operations per block.
- `HIST_MAX_HEIGHT = 2^24 - 2`.
- At most 32 × (2^24 - 2) = 536,870,848 registrations fit below `HIST_MAX_HEIGHT`. That is less than the 2^30 - 1 non-sentinel slots, and each one burns `REGISTRATION_FEE = 210000`.

The case becomes reachable only if:
- the bridge-op ceiling or `HIST_MAX` changes,
- the registry depth shrinks, or
- the node runs past `HIST_MAX_HEIGHT`. The native node does not cap height there; see the existing issue `node-has-no-native-cap-at-hist-max-height-aggregate-does`.

**Attack Requirements and Assumptions:**
- About 33.5M blocks of maximal registrations at 210000 units each. This is unrealistic under current parameters.

## Impact on Users
None today. If it became reachable, a single registration into a full registry would poison every honest node's engine instead of being rejected. That is a liveness halt, while the circuit simply rejects the block.

## Technical Details / Code Analysis
`node/consensus/registry_tree.hpp` (register_chain):
```cpp
    if (chain_id == W{} || contains(chain_id))
      return UINT64_MAX;
    ...
    if (H >= (1ull << DEPTH))
      return UINT64_MAX;
```
`node/src/chainstate/bridge_state.cpp` (ApplyBlock register branch):
```cpp
      if (!RegisterChain(chain_id, t.reg_params.anchor_genesis)) {
        err = ApplyError::Internal;
        break;
      }
```
`node/src/chainstate/block_commit.cpp`:
```cpp
        case BridgeState::ApplyError::VerifierUnavailable:
        case BridgeState::ApplyError::LocalStateMissing:
        case BridgeState::ApplyError::Internal:
          return CommitResult::RELEASE_VERIFY_UNAVAILABLE;
```
`coin_state_commit_sink_graft.cpp:385-386`: `RELEASE_VERIFY_UNAVAILABLE` returns `Result::ENGINE_POISONED`.

Compare the nullifier side. `nullifier_tree.hpp:insert` returns `UINT64_MAX` on full. `bridge_release.hpp:apply_releases` maps that to `ReleaseError::ReplayedNullifier`, which becomes `BRIDGE_MISMATCH` (reject).

The duplicate case cannot reach this path, because `CheckRegistration(..., IsRegistered(cid))` rejects it first as `Duplicate`. The zero-chain_id case needs a Poseidon2 preimage of zero, so it cannot reach it either. Capacity is the only branch that reaches `Internal`.

## Reproduction
None. To confirm, run a node-side unit test on a `BridgeState` whose registry has `H = 2^30` (set `H` directly in a test seam) and apply a body with one v3 registration. Expect `ApplyError::Internal` and `CommitResult::RELEASE_VERIFY_UNAVAILABLE`. The same setup on the nullifier tree gives `ReplayedNullifier`.

## Recommendations
Have `RegisterChain` / `ApplyBlock` tell "tree full" apart from internal errors. Map it to a block-reject reason (for example a new `RegistryFull` mapped to `BRIDGE_MISMATCH`), matching the nullifier tree and the Rust mirror's `RegistryFull`.

## Validation Information
